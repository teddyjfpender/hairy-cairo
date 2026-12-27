import Lean
import VMAgreement.Blake
import VMAgreement.Boundary
import VMAgreement.Bridge
import VMAgreement.CommittedCases
import VMAgreement.Conditions
import VMAgreement.Example
import VMAgreement.Packed
import VMAgreement.Published
import VMAgreement.Recursion
import VMAgreement.Runs

/-! Every constant of the comparison rests on the three standard axioms, and none of the model
sources declares an axiom. The theorems that chapter 23 cites must exist. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mut theorems : Nat := 0
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let some module := env.header.moduleNames[idx.toNat]? | continue
    unless [`VMAgreement, `HairyCairoSpec, `CairoVM].contains module.getRoot do continue
    if let .axiomInfo _ := info then throwError "{name} is an axiom"
    unless module.getRoot == `VMAgreement do continue
    if let .thmInfo _ := info then theorems := theorems + 1
    for ax in ← collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
  if theorems == 0 then throwError "no theorems"
  let cited := [`VMAgreement.next_iff, `VMAgreement.of_published, `VMAgreement.decode_iff,
    `VMAgreement.strict_of_step, `VMAgreement.keeps_step, `VMAgreement.refuses,
    `VMAgreement.Packed.packed_iff, `VMAgreement.Packed.packed_address, `VMAgreement.Blake.compress_eq,
    `VMAgreement.Boundary.window_of_checked, `VMAgreement.Boundary.entry_frame_foreign,
    `VMAgreement.Differences.foreign_frame, `VMAgreement.step_flat, `VMAgreement.step_iff,
    `VMAgreement.reaches_flat, `VMAgreement.first_arrival, `VMAgreement.plan_flat, `VMAgreement.runner_flat,
    `VMAgreement.runner_layout, `VMAgreement.Bridge.execute_flat, `VMAgreement.Bridge.range_flat,
    `VMAgreement.bases_fits, `VMAgreement.flatten_covers, `VMAgreement.value_eq,
    `VMAgreement.Conditions.zero_start, `VMAgreement.Conditions.wrapped_address, `VMAgreement.Conditions.overlap,
    `VMAgreement.Conditions.foreign_return, `VMAgreement.Conditions.wrong_return,
    `VMAgreement.Conditions.early_arrival, `VMAgreement.Conditions.short_layout,
    `VMAgreement.Rows.packed_check, `VMAgreement.Rows.blake_check, `VMAgreement.Rows.packed_committed,
    `VMAgreement.Rows.blake_committed, `VMAgreement.Rows.table_dom, `VMAgreement.Rows.lifts_signed,
    `VMAgreement.Rows.Cases.good_step, `VMAgreement.Rows.Cases.block_step, `VMAgreement.Rows.Cases.final_step,
    `VMAgreement.Rows.Cases.wrapped_row, `VMAgreement.Rows.Cases.wrapped_not_ext,
    `VMAgreement.Rows.Cases.mul_step, `VMAgreement.Rows.Cases.wrong_product,
    `VMAgreement.Rows.Cases.block_committed, `VMAgreement.Rows.Cases.final_committed,
    `VMAgreement.dedicated_iff, `VMAgreement.step_exact, `VMAgreement.run_exact, `VMAgreement.realizable_iff,
    `VMAgreement.replay, `VMAgreement.takes_hints, `VMAgreement.takes_registered, `VMAgreement.step_runs,
    `VMAgreement.interpreter_runs, `VMAgreement.executes, `VMAgreement.VMRun.inherits,
    `VMAgreement.Needed.clause_needed, `VMAgreement.Needed.positive_needed, `VMAgreement.Needed.small_needed,
    `VMAgreement.Needed.valid_needed, `VMAgreement.Needed.back_needed, `VMAgreement.Needed.caller_needed,
    `VMAgreement.Example.rule_needed, `VMAgreement.Example.apart_needed, `VMAgreement.Example.addition,
    `VMAgreement.Example.addition_executes, `VMAgreement.Recursion.fib_realizable,
    `VMAgreement.Recursion.fib_run, `VMAgreement.Recursion.fib_executes, `HairyCairoSpec.Casm.Segmented.Realizable.above,
    `HairyCairoSpec.Casm.Segmented.Realizes.flat_run]
  for name in cited do
    unless env.find? name matches some (.thmInfo _) do throwError "missing theorem {name}"
  logInfo m!"axiom audit: {theorems} theorems, standard axioms only"
