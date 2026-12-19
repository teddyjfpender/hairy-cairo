import HairyCairoChecker.SierraCasm.AutomaticRun
import HairyCairoChecker.SierraCasm.Simulation
import HairyCairoChecker.Gas.Solve

/-! Validate every live binding and suspended caller in a Quint trace.
Build a Returns witness using the program's own v1 declarations and the
existing executable libfunc witnesses. The checked fragment has one
suspended frame, scalar values and no gas, heap or deferred operations. -/

open Lean (FromJson Json)
open HairyCairoSpec (Felt PRIME)
open HairyCairoSpec.Sierra (Value RunContext)
open HairyCairoSpec.Refine (Env Returns)
open HairyCairoChecker HairyCairoChecker.V1

private abbrev Check := Except String
private abbrev Live := Env Value
private def context : RunContext := ⟨fun _ => none, 0⟩

private def require (b : Bool) (error : String) : Check Unit :=
  if b then pure () else throw error

private def stage (pc : Nat) (what : String) : String := s!"statement {pc}: {what}"

-- A sparse environment describes the complete live set, including zero values.
private structure Snapshot where
  pc : Nat
  arm : Nat
  live : List (Nat × Nat)
  resume : Nat
  dest : Nat
  saved : List (Nat × Nat)
  deriving FromJson

private structure Caller where
  pc : Nat
  dest : Nat
  saved : Live

private def matchesEnv (env : Live) (claim : List (Nat × Nat)) : Bool :=
  env.length == claim.length && decide (claim.map Prod.fst).Nodup &&
    claim.all fun (i,n) =>
      match Env.find? env i with
      | some [x] => n == x.val
      | _ => false

private def validate (pc : Nat) (env : Live) (frame : Option Caller) (s : Snapshot) : Check Unit := do
  require (pc == s.pc) (stage pc "statement")
  require (matchesEnv env s.live) (stage pc "live bindings")
  match frame with
  | none => require (s.resume == 0 && s.dest == 0 && s.saved.isEmpty) (stage pc "unexpected caller")
  | some k =>
    require (s.resume == k.pc) (stage pc "resume statement")
    require (s.dest == k.dest) (stage pc "result destination")
    require (matchesEnv k.saved s.saved) (stage pc "saved caller")

private def operands (env : Live) (args : List Nat) :
    Check { vs // Env.get env args = some vs } := do
  require (decide args.Nodup) "repeated operand"
  let some vs := (Env.get env args).attach | throw "missing operand"
  return vs

private def fresh (env : Live) (xs : List Nat) : Check Unit :=
  require (decide xs.Nodup && xs.all fun x => (Env.find? env x).isNone) "live result collision"

private structure Path (p : V1.Sierra) (md : Meta) (pc : Nat) (env : Live) where
  values : List Value
  unused : List Snapshot
  proof : Returns (strictMeaning p md) context pc env values

-- Relate an ordinary local step to strictMeaning. This adapter rejects
-- deferred operations and inversion, which use different registry rules.
private theorem ordinary {p : V1.Sierra} {md : Meta} {pc : Nat} {op : Impl}
    {args : List Nat} {brs : List SBranch}
    (hs : sourceAt p md pc = some (op,args,brs)) (d : deferredAt p md pc = none)
    (hi : op ≠ .inverse) :
    strictMeaning p md pc = some (.invoke op.sem args (branchTargets pc brs)) := by
  have eq : withInversion p md pc = meaning p md pc := by
    unfold withInversion
    rw [hs]
    split
    · rename_i h; cases h; contradiction
    · rfl
  simp [strictMeaning, arithmeticMeaning, d, eq, meaning_of_sourceAt hs]

private def follow (p : V1.Sierra) (md : Meta) : Nat → (pc : Nat) → (env : Live) →
    Option Caller → List Snapshot → Check (Path p md pc env)
  | 0, _, _, _, _ => throw "depth"
  | _+1, _, _, _, [] => throw "missing statement"
  | fuel+1, pc, env, frame, s :: rest => do
    validate pc env frame s
    match hp : p.stmts[pc]? with
    | none => throw "out of bounds"
    | some (.ret names) =>
      require (s.arm == 0) (stage pc "return arm")
      let out ← operands env names
      require (Env.drop env names).isEmpty "live at return"
      return ⟨out.val, rest, .ret (strictRet hp) out.property⟩
    | some (.invoke ..) =>
      match hs : sourceAt p md pc with
      | some (op,args,brs) =>
        if hi : op = .inverse then throw "inversion" else
        match hd : deferredAt p md pc with
        | some _ => throw "deferred"
        | none =>
          let vs ← operands env args
          let some w := Executable.step context 0 op vs.val | throw "unavailable semantics"
          require (s.arm == w.branch) (stage pc "branch")
          let some ⟨(t,xs),edge⟩ := ((branchTargets pc brs)[w.branch]?).attach
            | throw "missing successor"
          let left := Env.drop env args
          fresh left xs
          if len : w.outputs.length = xs.length then
            let tail ← follow p md fuel t (Env.setAll left xs w.outputs) frame rest
            return ⟨tail.values, tail.unused, .invoke (ordinary hs hd hi) vs.property
              w.typed w.valid edge len tail.proof⟩
          else throw "result arity"
      | none =>
        require (frame.isNone && s.arm == 0) "call shape"
        match hc : directCallAt p md pc with
        | some (f,args,[dst]) =>
          let vs ← operands env args
          let left := Env.drop env args
          fresh left [dst]
          let names := f.params.map Prod.fst
          require (decide names.Nodup && names.length == vs.val.length) "parameter shape"
          let k := some (Caller.mk (pc+1) dst left)
          let body ← follow p md fuel f.entry (Env.ofList names vs.val) k rest
          if len : body.values.length = [dst].length then
            let tail ← follow p md fuel (pc+1) (Env.setAll left [dst] body.values) none body.unused
            have call : strictMeaning p md pc = some (.call f.entry names args [dst]) := by
              simp [strictMeaning, arithmeticMeaning, deferredAt, withInversion, hs, names,
                meaning_of_directCallAt hc]
            return ⟨tail.values, tail.unused, .call call vs.property body.proof len tail.proof⟩
          else throw "call result arity"
        | _ => throw "unsupported call"


private structure Sample where
  inputs : List Nat
  states : List Snapshot
  answer : Nat
  native : Nat
  upstream : Nat
  pcs : List Nat
  deriving FromJson

private structure Control where
  program : Json
  expected : String
  deriving FromJson

private structure Row where
  pc : Nat
  ap : Nat
  fp : Nat
  deriving FromJson

private structure Witness where
  registers : List Row
  memory : Array Nat
  deriving FromJson

private structure Bundle where
  sierra : Json
  casm : Json
  controls : List Control
  alternate : Json
  witnesses : List Witness
  deriving FromJson

private structure Input where
  certificate : Json
  bundles : List Bundle
  paths : List Sample
  external : Bool
  deriving FromJson

private def entry (p : V1.Sierra) : Check SFunc := do
  let [main] := p.funcs.filter (·.entry == 15) | throw "missing unique main"
  return main

-- The driver verifies that every nonempty statement range contains one
-- full machine instruction. Zero-width statements remain in the Sierra path.
private def projected (cert : Cert) (states : List Snapshot) : Check (List Nat) := do
  let mut pcs := []
  for s in states do
    let some row := cert.stmts[s.pc]? | throw "unknown layout"
    let stop := (cert.stmts[s.pc+1]?.map (·.pc)).getD cert.codeSize
    if row.pc < stop then pcs := row.pc :: pcs
  return pcs.reverse

private def trace (p : V1.Sierra) (md : Meta) (cert : Cert) (f : SFunc)
    (args : List Value) (s : Sample) : Check (Path p md f.entry (Env.ofList (f.params.map Prod.fst) args)) := do
  let start := Env.ofList (f.params.map Prod.fst) args
  let result ← follow p md 31 f.entry start none s.states
  require result.unused.isEmpty "trailing state"
  let [[v]] := result.values | throw "return width"
  require (v.val == s.answer) "Quint answer"
  require (v.val == s.native) "native answer"
  require (v.val == s.upstream) "upstream answer"
  require ((← projected cert s.states) == s.pcs) "machine path"
  return result

private def challenge {α : Type} (action : Check α) (reason : String) : Check Unit :=
  match action with
  | .ok _ => throw s!"surviving mutation {reason}"
  | .error e => require (e == reason) s!"wrong rejection '{e}', expected '{reason}'"

private def controls (p : V1.Sierra) (md : Meta) (cert : Cert) (f : SFunc)
    (args : List Value) (s : Sample) : Check Nat := do
  let test := trace p md cert f args
  -- Snapshot offsets are fixed in both 31-step paths. The helper enters at
  -- offsets 4 and 18, reaches the join at 10 and 24, and returns at 13 and 27.
  let edits : List (Nat × String × (Snapshot → Snapshot)) := [
    (0, "unexpected caller", fun r => {r with resume := 19}),
    (4, "branch", fun r => {r with arm := 1-r.arm}),
    (18, "branch", fun r => {r with arm := 1-r.arm}),
    (5, "statement", fun r => {r with pc := if r.pc == 1 then 6 else 1}),
    (1, "live bindings", fun r => {r with live := r.live.take 1 ++ r.live.take 1}),
    (5, "live bindings", fun r => {r with live := (0,0) :: r.live}),
    (10, "live bindings", fun r => {r with live := []}),
    (24, "live bindings", fun r => {r with live := r.live.map fun (_,v) => (7,v)}),
    (4, "saved caller", fun r => {r with saved := []}),
    (18, "saved caller", fun r => {r with saved := r.saved.map fun (i,v) => (i,v+1)}),
    (13, "resume statement", fun r => {r with resume := 23}),
    (27, "result destination", fun r => {r with dest := 3}),
    (14, "live bindings", fun r => {r with live := r.live.filter (·.1 != 1)}),
    (28, "live bindings", fun r => {r with live := r.live.map fun (i,v) => (i,v+1)}),
    (22, "statement", fun r => {r with pc := 25}),
    (25, "live bindings", fun r => {r with live := (0,0) :: r.live}),
    (30, "return arm", fun r => {r with arm := 1})]
  for (i,reason,edit) in edits do
    let some before := s.states[i]? | throw "missing mutation target"
    challenge (test {s with states := s.states.modify i edit}) (stage before.pc reason)
  challenge (test {s with states := s.states.dropLast}) "missing statement"
  challenge (test {s with states := s.states ++ s.states}) "trailing state"
  challenge (test {s with answer := s.answer+1}) "Quint answer"
  challenge (test {s with native := s.native+1, upstream := s.upstream+1}) "native answer"
  challenge (test {s with upstream := s.upstream+1}) "upstream answer"
  challenge (test {s with pcs := s.pcs.dropLast}) "machine path"
  return edits.length+6

private def sample (p : V1.Sierra) (md : Meta) (cert : Cert) (f : SFunc)
    (s : Sample) : Check Nat := do
  require (s.inputs.length == 2 && s.inputs.all (· < PRIME)) "field argument"
  let args := s.inputs.map (fun n => [Felt.ofNat' n])
  match h : Automatic.evaluate p md f args with
  | .error e => throw e
  | .ok expected =>
    let path ← trace p md cert f args s
    -- Automatic typing explores both arms. Its uniqueness theorem applies
    -- to the concrete Returns derivation reconstructed from this trace.
    have _same : path.values = expected :=
      (Automatic.evaluate_sound h context).2.2.2.2 _ path.proof
    let sim ← Simulation.run p f.id s.inputs 31
    require (!sim.panic && sim.values == expected.flatten &&
      sim.trace.toList.map (fun ev => (ev.index,ev.branch)) ==
      s.states.map (fun r => (r.pc,r.arm))) "Sierra interpreter"
    challenge (Simulation.run p f.id s.inputs 30) "statement budget exhausted"
    return (← controls p md cert f args s) + 1

section Machine
open HairyCairoSpec.Casm
open HairyCairoSpec.Refine (paramCells stackRef)

private def confirm (p : Prop) [Decidable p] (reason : String) : Check (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error reason

private def Witness.rows (w : Witness) := w.registers.map (fun a => Registers.mk a.pc a.ap a.fp)
private def Witness.mem (w : Witness) := Automatic.memoryAt (w.memory.map Felt.ofNat')

-- Trace files contain pre-instruction registers. Include the step after
-- the final row into this fixture's relocated exit state.
private def follows (mem : Memory) : List Registers → Prop
  | [] => True
  | a :: rest => Step mem a (rest.headD ⟨48,48,48⟩) ∧ follows mem rest

private def transitions (mem : Memory) : (rows : List Registers) → Check (PLift (follows mem rows))
  | [] => return ⟨True.intro⟩
  | a :: rest => do
    let some ⟨actual, step⟩ := Automatic.hop mem a | throw s!"instruction {a.pc}"
    let ⟨eq⟩ ← confirm (actual = rest.headD ⟨48,48,48⟩) s!"registers after {a.pc}"
    let ⟨tail⟩ ← transitions mem rest
    return ⟨⟨eq ▸ step, tail⟩⟩

private structure Verified (p : V1.Sierra) (c : V1.Casm) (cert : Cert) (md : Meta) (r : Report)
    (f : SFunc) (args vs : List Value) (w : Witness) where
  start : Registers
  stop : Registers
  entry : w.rows[3]? = some start
  ret : w.rows[w.rows.length-2]? = some stop
  trace : follows w.mem w.rows
  run : Automatic.Run p c cert md r f args w.mem 1 start stop
  result : (stackRef vs.flatten.length).eval w.mem stop = some vs.flatten ∧ stop.fp = start.fp

-- The external trace contains the three setup instructions, the open program
-- through its RET, and the caller's RET. Check every register transition,
-- including the two RETs. Only the open program is in the certificate.
private def machine {p : V1.Sierra} {c : V1.Casm} {cert : Cert} {md : Meta} {r : Report}
    (accepted : Automatic.check p c cert md = .ok r)
    {f : SFunc} {args vs : List Value} (out : Automatic.evaluate p md f args = .ok vs)
    (s : Sample) (w : Witness) : Check (Verified p c cert md r f args vs w) := do
  require (w.memory.size == 48 && w.memory[0]? == some 0 && w.memory.all (· < PRIME)) "memory"
  let mem := w.mem
  let rows := w.rows
  let first :: second :: call :: start :: rest := rows | throw "missing frame"
  require (first == ⟨22,31,31⟩ && second == ⟨24,32,31⟩ && call == ⟨26,33,31⟩) "caller entry"
  require (rest.getLast? == some ⟨28,48,31⟩) "caller return"
  let some ⟨e, he⟩ := Automatic.entryOf p cert f | throw "missing main"
  let ⟨entryPC⟩ ← confirm (start.pc = 1+e) "main entry"
  let ⟨frame⟩ ← confirm (start.ap = start.fp ∧ start.fp = 35) "main frame"
  let ⟨params⟩ ← confirm ((paramCells args.flatten.length).eval mem start = some args.flatten) "arguments"
  let body := start :: rest.dropLast
  require (body.map (·.pc) == s.pcs.map (·+1)) "body PCs"
  let ⟨loaded⟩ ← confirm (Automatic.loadTest mem 1 c.bytecode.toList) "program"
  let [x,y] := s.inputs | throw "argument count"
  let push := 5189976364521848832
  require (Automatic.loadTest mem 22 [push,x,push,y,1226245742482522112,-14,2345108766317314046])
    "caller code"
  require (w.memory[29]? == some 48 && w.memory[30]? == some 48) "sentinels"
  require (w.memory[47]? == some s.answer && vs.flatten.map (·.val) == [s.answer]) "answer"
  let ⟨steps⟩ ← transitions mem rows
  -- Reconstruct all open-entry backend premises. Replay stops immediately
  -- before the RET in the entry frame, after both helper RETs.
  let A := annotOf p c cert md r.envs
  let ⟨bound⟩ ← confirm (1 + c.bytecode.size < 2^64) "code size"
  let ⟨noRc⟩ ← confirm (Automatic.noRange A) "range checks"
  let some ⟨stop, path⟩ := Automatic.replay A mem start.fp (body.length-1) start
    | throw "open program replay"
  let ⟨ends⟩ ← confirm (rows[3]? = some start ∧ rows[rows.length-2]? = some stop) "main return"
  have run : Automatic.Run p c cert md r f args mem 1 start stop :=
    ⟨⟨e, he, entryPC⟩, Automatic.loaded loaded, bound, fun _ => rfl, frame.1, params,
      path.ret, path.frame, false, body.length-1, path.steps, path.bound,
      fun _ _ _ _ _ _ hi hc => Automatic.noRange_sound (A := A) noRc hi hc _ _⟩
  require ((stackRef vs.flatten.length).eval mem stop == some vs.flatten) "main stack"
  return ⟨start, stop, ends.1, ends.2, steps, run, Automatic.check_evaluated_sound accepted out run⟩

private def audit {p : V1.Sierra} {c : V1.Casm} {cert : Cert} {md : Meta} {r : Report}
    (accepted : Automatic.check p c cert md = .ok r) (f : SFunc)
    (s : Sample) (w : Witness) : Check Nat := do
  let args := s.inputs.map (fun n => [Felt.ofNat' n])
  match h : Automatic.evaluate p md f args with
  | .error e => throw e
  | .ok _ =>
    let test := machine accepted h s
    let _ ← test w
    let cells := [(1,"program"), (23,"caller code"), (29,"sentinels"), (30,"sentinels"),
      (31,"arguments"), (32,"arguments"), (33,"instruction 26"), (34,"instruction 26"),
      (37,"instruction 14"), (38,"instruction 14"), (43,"instruction 18"), (44,"instruction 18"),
      (39,if s.inputs.head? == some 0 then "instruction 3" else "instruction 7"), (47,"answer")]
    for (i,reason) in cells do
      challenge (test {w with memory := w.memory.modify i (fun n => (n+1)%PRIME)}) reason
    let rows : List (Nat × String × (Row → Row)) := [
      (0, "caller entry", fun a => {a with pc := 1}),
      (3, "main entry", fun a => {a with pc := 1}),
      (3, "main frame", fun a => {a with ap := 34}),
      (6, "registers after 14", fun a => {a with fp := a.fp+1}),
      (7, "registers after 1", fun a => {a with ap := a.ap+1}),
      (7, "body PCs", fun a => {a with pc := if a.pc == 3 then 7 else 3}),
      (w.registers.length-1, "caller return", fun a => {a with fp := 35})]
    for (i,reason,edit) in rows do
      challenge (test {w with registers := w.registers.modify i edit}) reason
    challenge (test {w with memory := w.memory.modify 31 (fun _ => PRIME)}) "memory"
    challenge (test {w with registers := w.registers.eraseIdx 6}) "body PCs"
    return cells.length + rows.length + 2

end Machine

private def check (input : Input) : Check String := do
  let cert ← Cert.parse input.certificate
  require (input.bundles.length == 2 && input.paths.length == 16) "incomplete corpus"
  let mut negative := 0
  let mut rejected := 0
  for b in input.bundles do
    require (b.witnesses.length == if input.external then input.paths.length else 0) "external witness count"
    let p ← V1.Sierra.parse b.sierra
    let c ← V1.Casm.parse b.casm
    let f ← entry p
    let md : Meta := { gas := ← Gas.amountRows p (fun _ => pure 0) }
    match h : Automatic.check p c cert md with
    | .error e => throw e
    | .ok _ =>
      have _nonempty := Automatic.nonvacuous h
      for s in input.paths do
        negative := negative + (← sample p md cert f s)
      for s in input.paths, witness in b.witnesses do
        rejected := rejected + (← audit h f s witness)
    for ctrl in b.controls do
      let other ← V1.Sierra.parse ctrl.program
      let main ← entry other
      challenge (Automatic.evaluate other md main [[0],[0]]) ("OBL-AUTO-TYPE: " ++ ctrl.expected)
      negative := negative + 1
    let some zero := input.paths.find? (·.inputs == [0,0]) | throw "missing zero case"
    challenge (sample p md cert f {zero with inputs := [PRIME,0]}) "field argument"
    -- A validly typed arithmetic substitution changes the behavior. Demand
    -- the first wrong binding and the independent backend mismatch.
    let altered ← V1.Sierra.parse b.alternate
    let main ← entry altered
    let [[other]] ← Automatic.evaluate altered md main [[0],[0]] | throw "alternate return shape"
    require (other.val != zero.answer) "ineffective arithmetic mutation"
    challenge (trace altered md cert main [[0],[0]] zero) (stage 4 "live bindings")
    challenge (Automatic.check altered c cert md)
      "statement 3: certificate branch disagrees with the implementation"
    negative := negative + 3
  let extra := if input.external then
    s!"\nLean checked {2*input.paths.length} open CASM runs and rejected {rejected} external VM mutations."
    else ""
  return s!"Lean checked {2*input.paths.length} typed Sierra paths and rejected {negative} mutations.{extra}"

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected input")
  let bytes ← IO.FS.readFile file
  let result : Check String := do
    let j ← Json.parse bytes
    check (← Lean.fromJson? j)
  IO.println (← IO.ofExcept result)
