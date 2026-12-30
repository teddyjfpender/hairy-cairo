/-
Axiom audit for the trusted base (rule DEP-5, docs/spec/05-lean-spec.md §5.4).

Collects the axioms of every theorem and definition in the spec, checker and CLI.
Check the import closure against the source tree before counting. An unimported
file can otherwise be silently omitted. Definitions include the executable glue
where an opaque stand-in or a dependency on Lean.ofReduceBool would also matter.
An axiom audit by itself establishes no program semantics. Run from checker/.

  cd checker && lake env lean -DwarningAsError=true ../tools/axiom_audit.lean

The audit tool lives outside both packages. It imports `Lean` to inspect the
environment, which the packages themselves may not do.
-/
import HairyCairoSpec
import HairyCairoChecker
import HairyCairoChecker.SierraCasm.Terminal
import Main
import Lean

open Lean Elab Command

/-- The only axioms a trusted theorem may depend on. -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Module prefixes whose theorems are audited. -/
def auditedRoots : List Name := [`HairyCairoSpec, `HairyCairoChecker, `Main]

/-- Enumerate source modules independently of imports. Only the two package
build directories are excluded. A symlink cannot introduce a second source tree. -/
def sourceModules : IO (Std.HashSet String) := do
  let mut pending : List (System.FilePath × String) := [("../spec", ""), ("../checker", "")]
  let mut modules : Std.HashSet String := {}
  repeat
    let (dir, ns) :: rest := pending | break
    pending := rest
    unless (← dir.symlinkMetadata).type == .dir do
      throw (IO.userError s!"expected source directory {dir}")
    for file in ← dir.readDir do
      if ns.isEmpty && file.fileName == ".lake" then continue
      let path := file.path
      match (← path.symlinkMetadata).type with
      | .symlink => throw (IO.userError s!"unexpected symlink {path}")
      | .dir => pending := (path, ns ++ file.fileName ++ ".") :: pending
      | .file =>
        if path.extension == some "lean" then
          let some stem := path.fileStem | throw (IO.userError s!"invalid module path {path}")
          let name := ns ++ stem
          if modules.contains name then throw (IO.userError s!"duplicate module {name}")
          modules := modules.insert name
      | .other => throw (IO.userError s!"unexpected file type {path}")
  return modules

/-- Cross-check all imported project modules, including all per-libfunc proofs.
The companion source audit also checks the inventory against the filesystem. -/
def reviewedModules : IO (Std.HashSet String) := do
  let file ← IO.FS.readFile "../tools/trusted-sources.txt"
  let mut names : Std.HashSet String := {}
  for line in file.splitOn "\n" do
    if line.isEmpty || line.startsWith "#" then continue
    let folder :: modules := line.splitOn " " | throw (IO.userError "empty module row")
    let parts := (folder.splitOn "/").drop 1
    for stem in modules do
      let key := String.intercalate "." (parts ++ [stem])
      if names.contains key then throw (IO.userError s!"repeated module {key}")
      names := names.insert key
  return names

/-- A printer `deriving Repr` generated (`instReprFoo.repr`, …). -/
def derivedRepr (n : Name) : Bool :=
  n.components.any fun c => c.toString.startsWith "instRepr"

run_cmd do
  let env ← getEnv
  let audited := fun (n : Name) => auditedRoots.any (·.isPrefixOf n)
  let sources ← liftIO sourceModules
  let expected ← liftIO reviewedModules
  for name in sources do
    unless expected.contains name do throwError "unreviewed source module {name}"
  for name in expected do
    unless sources.contains name do throwError "missing source for reviewed module {name}"
  let mut unseen := sources
  for mod in env.header.moduleNames do
    unless audited mod do continue
    unless sources.contains mod.toString do throwError "missing source for audited module {mod}"
    unseen := unseen.erase mod.toString
  unless unseen.isEmpty do throwError "missing from axiom audit: {unseen.toList}"
  let mut count : Nat := 0
  let mut defs : Nat := 0
  let mut bad : Array String := #[]
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let some moduleName := env.header.moduleNames[idx.toNat]? | continue
    unless audited moduleName do continue
    match info with
    | .thmInfo _ => count := count + 1
    | .defnInfo _ => defs := defs + 1
    | .opaqueInfo _ =>
      -- `deriving Repr` on a nested inductive emits a `partial` (opaque) printer; it only
      -- renders values for humans. Any other opaque constant is a finding.
      unless derivedRepr name do bad := bad.push s!"{name} is opaque"
    | _ => continue
    let axioms ← collectAxioms name
    for ax in axioms do
      unless allowedAxioms.contains ax do
        bad := bad.push s!"{name} depends on {ax}"
  if count == 0 then
    throwError "axiom audit found no theorems; is the environment loaded?"
  unless bad.isEmpty do
    throwError "axiom audit failed:\n{String.intercalate "\n" bad.toList}"
  -- The opt-in trusted contracts cite real constants: the theorem each
  -- contract row rests on, the contract Prop and the kind constructor.
  let policyText ← liftIO (IO.FS.readFile "../tools/trust-policy.json")
  let some policy := (Json.parse policyText).toOption | throwError "unreadable trust policy"
  let some contracts := (policy.getObjValAs? (Array Json) "contracts").toOption
    | throwError "trust policy has no contracts"
  for c in contracts do
    for (field, wantTheorem) in [("theorem", true), ("contract", false), ("lean", false)] do
      let some name := (c.getObjValAs? String field).toOption
        | throwError "trust policy contract without {field}"
      match env.find? name.toName with
      | some (.thmInfo _) => pure ()
      | some _ => if wantTheorem then throwError "trust policy {field} {name} is not a theorem"
      | none => throwError "trust policy {field} {name} is not a constant"
  logInfo m!"trust policy: {contracts.size} contract(s) cite existing constants"
  -- A model premise cites its predicate, the reduction and the runtime
  -- checker. The reduction's conclusion must be `Contracts`, which
  -- quantifies over every `Kind`; tools/check_trusted_base.py checks that
  -- `implies` lists exactly the Kind labels.
  let models := (policy.getObjVal? "models").toOption.bind (·.getObj?.toOption)
  let entries : List (String × Json) := (models.map (·.toList)).getD []
  for (name, m) in entries do
    for (field, wantTheorem) in [("theorem", true), ("checker", true), ("lean", false)] do
      let some c := (m.getObjValAs? String field).toOption
        | throwError "trust policy model {name} without {field}"
      match env.find? c.toName with
      | some (.thmInfo _) => pure ()
      | some _ => if wantTheorem then throwError "trust policy model {field} {c} is not a theorem"
      | none => throwError "trust policy model {field} {c} is not a constant"
    let some thm := (m.getObjValAs? String "theorem").toOption | throwError "unreachable"
    let some (.thmInfo info) := env.find? thm.toName | throwError "unreachable"
    let head ← liftTermElabM <| Meta.forallTelescope info.type fun _ body =>
      pure body.getAppFn.constName?
    unless head == some `HairyCairoSpec.Trust.Contracts do
      throwError "trust policy model {name}: {thm} does not conclude Contracts"
    logInfo m!"trust policy: model {name} cites existing constants; {thm} concludes Contracts"
  logInfo m!"axiom audit: {count} theorem(s) and {defs} definition(s), axioms within {allowedAxioms}"
  logInfo m!"source inventory: {sources.size} modules loaded, including implementation proofs and CLI"

/-! The whole-program gas composition (the `gas_metadata` discharge) is named
explicitly so that its axioms appear in the log next to the totals. -/
#print axioms HairyCairoChecker.Gas.Compose.Composed.discharges
#print axioms HairyCairoChecker.Gas.Tariff.Tariffed.total
#print axioms HairyCairoChecker.Gas.Tariff.Tariffed.within
#print axioms HairyCairoChecker.Gas.Tariff.Tariffed.call
#print axioms HairyCairoChecker.Gas.Tariff.Tariffed.cursors
#print axioms HairyCairoChecker.Gas.Tariff.Tariffed.locals
#print axioms HairyCairoChecker.Gas.Pointers.ptrMove_sound
#print axioms HairyCairoSpec.Gas.Cursors.Sound.advance
#print axioms HairyCairoSpec.Gas.Holes.Sound.balance
#print axioms HairyCairoSpec.Gas.Sound.costed
#print axioms HairyCairoSpec.Gas.Sound.reach
#print axioms HairyCairoChecker.Gas.Tariff.Tariffed.records
#print axioms HairyCairoChecker.Gas.Compose.Composed.sound
#print axioms HairyCairoSpec.Gas.charge_eq
#print axioms HairyCairoSpec.Gas.delta_priced_ok
#print axioms HairyCairoSpec.Gas.delta_refund
#print axioms HairyCairoSpec.Gas.delta_all_ok
#print axioms HairyCairoSpec.Gas.pins_step
#print axioms HairyCairoSpec.Gas.delta_syscall
#print axioms HairyCairoSpec.Gas.syscallGasHost_empty
#print axioms HairyCairoSpec.Gas.syscallGasHost_unreached
#print axioms HairyCairoSpec.Gas.closed_prefix
#print axioms HairyCairoSpec.Gas.closed_all
#print axioms HairyCairoChecker.Gas.Compose.host_of_syscall
#print axioms HairyCairoSpec.Gas.resFlow
#print axioms HairyCairoSpec.Gas.delta_reserve_ok
#print axioms HairyCairoSpec.Gas.delta_reserve_utilize
#print axioms HairyCairoChecker.Gas.Compose.deltaC_of_impl
#print axioms HairyCairoSpec.Gas.squash_refund_le
#print axioms HairyCairoSpec.Gas.dictSquash_gas_le
#print axioms HairyCairoSpec.Gas.squash_paid
#print axioms HairyCairoSpec.Gas.squash_spends
#print axioms HairyCairoSpec.Gas.squash_steps
#print axioms HairyCairoSpec.Gas.new_credit
#print axioms HairyCairoSpec.Gas.arenaHost_unreached
#print axioms HairyCairoSpec.Gas.Arena.valid_example
#print axioms HairyCairoChecker.Gas.Credits.branch_credit
#print axioms HairyCairoChecker.Gas.Credits.call_credit
#print axioms HairyCairoChecker.Gas.Credits.ret_credit
#print axioms HairyCairoChecker.Gas.Credits.widths_reach
#print axioms HairyCairoChecker.Gas.Compose.arena_of_dict
#print axioms HairyCairoChecker.Gas.Compose.Composed.arena_of_access
#print axioms HairyCairoSpec.Trust.arenaFresh_of_valid
#print axioms HairyCairoSpec.Trust.rc_of_valid
#print axioms HairyCairoSpec.Trust.syscallGasHost_of_gas
#print axioms HairyCairoSpec.Trust.allocMinimal_of_contract
#print axioms HairyCairoChecker.Gas.Tariff.Tariffed.squashed
#print axioms HairyCairoSpec.Starknet.linked_sound
#print axioms HairyCairoSpec.Starknet.record_read
#print axioms HairyCairoChecker.V1.Starknet.Certified.sound
#print axioms HairyCairoChecker.V1.Starknet.Certified.within
#print axioms HairyCairoChecker.V1.Starknet.survey
#print axioms HairyCairoChecker.V1.Starknet.answer
#print axioms HairyCairoChecker.V1.Starknet.Certified.soundOnly
#print axioms HairyCairoChecker.V1.Starknet.Certified.soundWithin
#print axioms HairyCairoChecker.V1.Starknet.typed_door
#print axioms HairyCairoChecker.V1.Starknet.certify
#print axioms HairyCairoChecker.V1.Starknet.answered
#print axioms HairyCairoChecker.V1.Starknet.claimed
#print axioms HairyCairoChecker.V1.Starknet.answers
#print axioms HairyCairoChecker.V1.Starknet.chargedWithdraw
#print axioms HairyCairoChecker.V1.Starknet.chooseOrNone
#print axioms HairyCairoChecker.V1.Starknet.ClassControls.wrong_hash
#print axioms HairyCairoChecker.V1.Starknet.ClassControls.lookalike_refused
#print axioms HairyCairoSpec.Trust.OsChain.call_segment
#print axioms HairyCairoSpec.Trust.OsSegmentChain.call_segment
#print axioms HairyCairoSpec.Trust.BitSteps.small
#print axioms HairyCairoSpec.Trust.TaskChecks.task_range
#print axioms HairyCairoSpec.Trust.TaskChecks.task_builtin
#print axioms HairyCairoSpec.Trust.OsBatch.whole
#print axioms HairyCairoSpec.Trust.OsBatch.valid
#print axioms HairyCairoSpec.Trust.OsBatch.gate
#print axioms HairyCairoSpec.Trust.OsBatch.batch
#print axioms HairyCairoSpec.Trust.OsBatch.slice
#print axioms HairyCairoSpec.Trust.OsBatch.completion
#print axioms HairyCairoSpec.Trust.OsBatch.at_pointer
#print axioms HairyCairoSpec.Trust.OsBatch.evaluated
#print axioms HairyCairoSpec.Trust.OsBatch.failed
#print axioms HairyCairoSpec.Trust.OsBatchVisit.Span.checked
#print axioms HairyCairoSpec.Trust.OsBatchVisit.read_cells
#print axioms HairyCairoSpec.Trust.OsBatchVisit.read_header
#print axioms HairyCairoSpec.Trust.OsBatchVisit.witness
#print axioms HairyCairoSpec.Trust.OsBatchVisit.success
#print axioms HairyCairoSpec.Trust.OsBatchVisit.partial_eval
#print axioms HairyCairoSpec.Trust.OsBatchVisit.failure
#print axioms HairyCairoSpec.Trust.OsBatchVisit.executed
#print axioms HairyCairoSpec.Trust.OsBatchVisit.executed_success
#print axioms HairyCairoSpec.Trust.OsBatchVisit.executed_token
#print axioms HairyCairoSpec.Trust.OsBatchVisit.executed_failure
#print axioms HairyCairoSpec.Trust.OsBatchVisit.site_mono
#print axioms HairyCairoSpec.Trust.OsInvocation.dispatch
#print axioms HairyCairoSpec.Trust.OsLegacy.entry
#print axioms HairyCairoSpec.Trust.OsLegacy.dispatch
#print axioms HairyCairoChecker.V1.OsTrace.trace
#print axioms HairyCairoChecker.V1.OsObserved.rangeChain
#print axioms HairyCairoChecker.V1.OsObserved.segmentChain
#print axioms HairyCairoChecker.V1.OsObserved.sparse_completion
#print axioms HairyCairoChecker.V1.OsObserved.modularChain
#print axioms HairyCairoChecker.V1.OsObserved.allSegments
#print axioms HairyCairoChecker.V1.OsObserved.extendsImage
#print axioms HairyCairoChecker.V1.OsObserved.totalSegments
#print axioms HairyCairoChecker.V1.OsObserved.runToHalt
#print axioms HairyCairoChecker.V1.OsObserved.sound
#print axioms HairyCairoChecker.V1.OsWindows.valid
#print axioms HairyCairoChecker.V1.OsWindows.ordered
#print axioms HairyCairoChecker.V1.OsWindows.coverage
#print axioms HairyCairoChecker.V1.OsDispatch.loaded_sound
#print axioms HairyCairoChecker.V1.OsDispatch.image
#print axioms HairyCairoChecker.V1.OsDispatch.cut
#print axioms HairyCairoChecker.V1.OsDispatch.untilOutside
#print axioms HairyCairoChecker.V1.OsDispatch.executed
#print axioms HairyCairoChecker.V1.OsDispatch.slot_present
#print axioms HairyCairoChecker.V1.OsDispatch.slot_required
#print axioms HairyCairoChecker.V1.OsDispatch.modern_bound
#print axioms HairyCairoChecker.V1.OsDispatch.legacy_bound
#print axioms HairyCairoChecker.V1.OsDispatch.valid_at
#print axioms HairyCairoChecker.V1.OsDispatch.checked_bound
#print axioms HairyCairoChecker.V1.OsDispatch.coverage
#print axioms HairyCairoChecker.V1.OsDispatch.timeModern
#print axioms HairyCairoChecker.V1.OsDispatch.timeLegacy
#print axioms HairyCairoChecker.V1.OsDispatch.located
#print axioms HairyCairoChecker.V1.OsDispatch.budget
#print axioms HairyCairoChecker.V1.OsDispatch.call_limit
#print axioms HairyCairoChecker.V1.OsDispatch.Ordered.unique
#print axioms HairyCairoChecker.V1.OsDispatch.exact_slots
#print axioms HairyCairoChecker.V1.OsDispatch.shape
#print axioms HairyCairoChecker.V1.OsDispatch.all_shapes
#print axioms HairyCairoChecker.V1.OsDispatchChain.spacing
#print axioms HairyCairoChecker.V1.OsDispatchChain.bounds
#print axioms HairyCairoChecker.V1.OsDispatchChain.advance
#print axioms HairyCairoChecker.V1.OsDispatchChain.reservation
#print axioms HairyCairoChecker.V1.OsDispatchChain.rangeChain
#print axioms HairyCairoChecker.V1.OsDispatchChain.delivered
#print axioms HairyCairoChecker.V1.OsDispatchChain.gap_sound
#print axioms HairyCairoChecker.V1.OsDispatchChain.segmentChain
#print axioms HairyCairoChecker.V1.OsDispatchChain.chains
#print axioms HairyCairoChecker.V1.OsDispatchCompletion.total
#print axioms HairyCairoChecker.V1.OsDispatchCompletion.checkedCall
#print axioms HairyCairoChecker.V1.OsDispatchAbi.same_port
#print axioms HairyCairoChecker.V1.OsDispatchAbi.same_call
#print axioms HairyCairoChecker.V1.OsDispatchAbi.identified
#print axioms HairyCairoChecker.V1.OsDispatchAbi.checkedCall
#print axioms HairyCairoChecker.V1.OsWindows.unique
#print axioms HairyCairoChecker.V1.OsDispatch.recovered
#print axioms HairyCairoChecker.V1.OsDispatch.reconstruction
#print axioms HairyCairoChecker.V1.OsDispatch.unique_visits
#print axioms HairyCairoChecker.V1.OsDispatch.unique_count
#print axioms HairyCairoChecker.V1.OsDispatch.unique_at
#print axioms HairyCairoChecker.V1.OsDispatch.unique_frame
#print axioms HairyCairoChecker.V1.OsDispatch.schedule_unique
#print axioms HairyCairoChecker.V1.OsLoaderCuts.image
#print axioms HairyCairoChecker.V1.OsLoaderCuts.cut
#print axioms HairyCairoChecker.V1.OsLoaderCuts.execution
#print axioms HairyCairoChecker.V1.OsLoaderPlan.schedule
#print axioms HairyCairoChecker.V1.OsLoaderPlan.segment
#print axioms HairyCairoChecker.V1.OsLoaderPlan.local_range
#print axioms HairyCairoChecker.V1.OsLoaderPlan.task_range
#print axioms HairyCairoChecker.V1.OsLoaderPlan.observed
#print axioms HairyCairoChecker.V1.OsLoaderReplay.checked
#print axioms HairyCairoChecker.V1.OsLoaderReplay.sound
#print axioms HairyCairoChecker.V1.OsLoaderReplay.observed_ranges
#print axioms HairyCairoChecker.V1.OsLoaderTiming.timeline
#print axioms HairyCairoChecker.V1.OsLoaderTiming.measured
#print axioms HairyCairoChecker.V1.OsObserved.checkedCall
#print axioms HairyCairoChecker.V1.OsCircuits.atPointer
#print axioms HairyCairoChecker.V1.OsCircuits.success
#print axioms HairyCairoChecker.V1.OsCircuits.failed
#print axioms HairyCairoChecker.V1.OsCircuitVisit.evaluated
#print axioms HairyCairoChecker.V1.OsCircuitVisit.in_call
#print axioms HairyCairoChecker.V1.OsTrace.window
#print axioms HairyCairoChecker.V1.OsTrace.preserves
#print axioms HairyCairoChecker.V1.OsTrace.periodic
#print axioms HairyCairoChecker.V1.OsTraceExtension.step
#print axioms HairyCairoChecker.V1.OsTraceExtension.replay
#print axioms HairyCairoChecker.V1.OsOutputCompletion.changed
#print axioms HairyCairoChecker.V1.OsOutputCompletion.extendsSparse
#print axioms HairyCairoChecker.V1.OsOutputCompletion.replay
#print axioms HairyCairoChecker.V1.OsOutputCompletion.total
#print axioms HairyCairoChecker.V1.OsNumericRows.ranges
#print axioms HairyCairoChecker.V1.OsNumericRows.extent
#print axioms HairyCairoChecker.V1.OsNumericRows.instance_at
#print axioms HairyCairoChecker.V1.OsNumericRows.unique
#print axioms HairyCairoSpec.Trust.OsNames.ports_agree
#print axioms HairyCairoSpec.Trust.OsNames.tables
#print axioms HairyCairoSpec.Trust.OsNames.unique
#print axioms HairyCairoSpec.Trust.OsNames.selected
#print axioms HairyCairoSpec.Trust.OsSelect.update
#print axioms HairyCairoSpec.Trust.OsSelect.select
#print axioms HairyCairoSpec.Trust.OsSelect.update_prefix
#print axioms HairyCairoSpec.Trust.OsSelect.input
#print axioms HairyCairoSpec.Trust.OsSelect.input_site
#print axioms HairyCairoSpec.Trust.OsTaskRange.task_range
#print axioms HairyCairoSpec.Trust.OsTaskRange.schedule
#print axioms HairyCairoSpec.Trust.OsTaskRange.count_le
#print axioms HairyCairoSpec.Trust.OsTaskRange.task_builtin
#print axioms HairyCairoSpec.Trust.OsComposition.range_chain
#print axioms HairyCairoSpec.Trust.OsComposition.separated
#print axioms HairyCairoSpec.Trust.OsComposition.delivered
#print axioms HairyCairoSpec.Trust.OsComposition.segment_chain
#print axioms HairyCairoSpec.Trust.OsValidateFrame.entry
#print axioms HairyCairoSpec.Trust.OsValidateFrame.returned
#print axioms HairyCairoSpec.Trust.OsValidateFrame.legacy_entry
#print axioms HairyCairoSpec.Trust.OsValidateFrame.legacy_returned
#print axioms HairyCairoSpec.Trust.OsLoader.verify
#print axioms HairyCairoSpec.Trust.OsLoader.additional
#print axioms HairyCairoSpec.Trust.OsLoaderTables.tables
#print axioms HairyCairoSpec.Trust.OsLoaderTables.slot_of_name
#print axioms HairyCairoSpec.Trust.OsLoaderSelect.enter
#print axioms HairyCairoSpec.Trust.OsLoaderSelect.verified
#print axioms HairyCairoSpec.Trust.OsLoaderSelect.next_task
#print axioms HairyCairoSpec.Trust.OsLoaderSelect.carry
#print axioms HairyCairoSpec.Trust.OsLoaderSelect.first_task
#print axioms HairyCairoSpec.Trust.OsLoaderSelect.first_input
#print axioms HairyCairoSpec.Trust.OsLoaderSelect.single_end
#print axioms HairyCairoSpec.Trust.OsLoaderSelect.first_frames
#print axioms HairyCairoSpec.Trust.OsLoaderSelect.next_frames
#print axioms HairyCairoSpec.Trust.OsLoaderSelect.last_frame
#print axioms HairyCairoSpec.Trust.OsLoaderSelect.loop_return
#print axioms HairyCairoSpec.Trust.OsLoaderSelect.relocation
#print axioms HairyCairoSpec.Trust.OsLoaderSchedule.dispatch
#print axioms HairyCairoSpec.Trust.OsLoaderSchedule.link
#print axioms HairyCairoSpec.Trust.OsLoaderSchedule.finish
#print axioms HairyCairoSpec.Trust.OsLoaderSchedule.frames
#print axioms HairyCairoSpec.Trust.OsLoaderSchedule.task_range
#print axioms HairyCairoSpec.Trust.OsLoaderSchedule.range_chain
#print axioms HairyCairoSpec.Trust.OsLoaderSchedule.last_check
#print axioms HairyCairoSpec.Trust.OsLoaderCapacity.advance
#print axioms HairyCairoSpec.Trust.OsLoaderCapacity.prefix_sum
#print axioms HairyCairoSpec.Trust.OsLoaderCapacity.balance
#print axioms HairyCairoSpec.Trust.OsLoaderCapacity.capacity
#print axioms HairyCairoSpec.Trust.OsLoaderRun.unique
#print axioms HairyCairoSpec.Trust.OsLoaderRun.Through.run
#print axioms HairyCairoSpec.Trust.OsLoaderRun.start
#print axioms HairyCairoSpec.Trust.OsLoaderRun.successor
#print axioms HairyCairoSpec.Trust.OsLoaderRun.last
#print axioms HairyCairoSpec.Trust.OsLoaderRun.first_exit
#print axioms HairyCairoSpec.Trust.OsLoaderRun.Through.successor
#print axioms HairyCairoSpec.Trust.OsLoaderRun.Through.last
#print axioms HairyCairoSpec.Trust.OsLoaderTimeline.connected
#print axioms HairyCairoSpec.Trust.OsLoaderTimeline.Timeline.spacing
#print axioms HairyCairoSpec.Trust.OsLoaderTimeline.Timeline.to_entry
#print axioms HairyCairoSpec.Trust.OsLoaderTimeline.Timeline.run
#print axioms HairyCairoSpec.Trust.OsLoaderTimeline.Timeline.budget
#print axioms HairyCairoSpec.Trust.OsLoaderTimeline.Timeline.suffix
#print axioms HairyCairoSpec.Trust.OsLoaderTimeline.Timeline.interval
#print axioms HairyCairoSpec.Trust.OsLoaderTimeline.Timeline.aligned
#print axioms HairyCairoSpec.Trust.OsLoaderTimeline.Timeline.visits
#print axioms HairyCairoSpec.Trust.OsValidate.validate_builtin
#print axioms HairyCairoSpec.Trust.OsValidate.validation
#print axioms HairyCairoSpec.Trust.OsValidate.update
#print axioms HairyCairoSpec.Trust.OsValidate.width_table
#print axioms HairyCairoSpec.Trust.OsValidate.range_at
#print axioms HairyCairoSpec.Trust.OsValidate.other_at
#print axioms HairyCairoSpec.Trust.OsExit.exit_sound
#print axioms HairyCairoSpec.Trust.OsExit.exit_frame
#print axioms HairyCairoSpec.Trust.OsLoaderLink.linked
#print axioms HairyCairoSpec.Trust.OsLoaderLink.handoff
#print axioms HairyCairoSpec.Trust.OsLoaderLink.adjacent
#print axioms HairyCairoSpec.Trust.OsLoaderLink.task_range
#print axioms HairyCairoSpec.Trust.OsLoaderLink.range_chain
#print axioms HairyCairoSpec.Trust.OsLoaderLink.single
#print axioms HairyCairoSpec.Refine.exitsWith_sound
#print axioms HairyCairoChecker.V1.Starknet.Tag.stored
#print axioms HairyCairoChecker.V1.Starknet.Tag.destination
#print axioms HairyCairoChecker.V1.Starknet.PricePath.returns
#print axioms HairyCairoChecker.V1.Starknet.PricePath.illTyped
#print axioms HairyCairoChecker.V1.Starknet.PricePath.localGuard
#print axioms HairyCairoChecker.V1.Starknet.PricePath.explicit
#print axioms HairyCairoChecker.V1.Starknet.rules_of_chain
#print axioms HairyCairoChecker.V1.Starknet.Certified.sound_in_chain
#print axioms HairyCairoSpec.Contract.readContract_sound
#print axioms HairyCairoSpec.Contract.readSource_sound
#print axioms HairyCairoSpec.Contract.Act.run_shows
#print axioms HairyCairoSpec.Contract.Runs.twin
#print axioms HairyCairoChecker.V1.Contract.compare_sound
#print axioms HairyCairoChecker.V1.Contract.follows
#print axioms HairyCairoChecker.V1.Contract.Link.carry
#print axioms HairyCairoChecker.V1.Contract.Link.carry_optimized
#print axioms HairyCairoChecker.V1.Contract.Keeps.shown
#print axioms HairyCairoChecker.V1.Contract.OpenZeppelin.summarized
#print axioms HairyCairoChecker.V1.Contract.OpenZeppelin.transfer_only_balances
#print axioms HairyCairoChecker.Improve.OpenZeppelin.Partition.combine
#print axioms HairyCairoChecker.Improve.OpenZeppelin.Partition.covers
#print axioms HairyCairoChecker.Improve.OpenZeppelin.Relocate.camel
#print axioms HairyCairoChecker.Improve.OpenZeppelin.Coverage.transferFrom_covers
#print axioms HairyCairoChecker.Improve.OpenZeppelin.transferFrom_answers
#print axioms HairyCairoChecker.Improve.OpenZeppelin.transferFromCamel_answers
#print axioms HairyCairoChecker.V1.Starknet.OsControls.range_needed
#print axioms HairyCairoChecker.V1.Starknet.OsControls.segment_needed
#print axioms HairyCairoChecker.V1.Starknet.OsControls.segment_misaligned
#print axioms HairyCairoChecker.V1.Starknet.OsControls.segment_needs_range
#print axioms HairyCairoChecker.V1.Starknet.OsControls.block_rules
#print axioms HairyCairoChecker.V1.Starknet.InChain.sound
#print axioms HairyCairoChecker.V1.Starknet.chain
#print axioms HairyCairoChecker.V1.Starknet.inChain
