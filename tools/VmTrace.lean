import HairyCairoChecker.Source.ProgramProof

/-! # Relate untrusted external CPU traces to the verified program

The trace consists of states immediately before each instruction, including
the final RET. The VM omits the terminal state, which we check explicitly.
-/

namespace VmTrace

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine
open HairyCairoChecker HairyCairoChecker.V1 HairyCairoChecker.Source.ProgramProof

private abbrev Check := Except String

/-- Every single transition on one and the same immutable memory. -/
def follows (mem : Memory) (done : Registers) : List Registers → Prop
  | [] => True
  | a :: rest => Step mem a (rest.headD done) ∧ follows mem done rest

/-- One image, initial state and exact length determine the entire CPU trace. -/
theorem unique {mem : Memory} {done : Registers} {xs ys : List Registers}
    (a : follows mem done xs) (b : follows mem done ys) (n : xs.length = ys.length)
    (first : xs.headD done = ys.headD done) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at n
    | cons y ys =>
      change x = y at first
      subst y
      simp only [follows] at a b
      rw [ih a.2 b.2 (Nat.succ.inj n) (Automatic.uniqueStep a.1 b.1)]

/-- Check the three registers against the actual CPU semantics at every row. -/
def transitions (mem : Memory) (done : Registers) :
    (rows : List Registers) → Check (PLift (follows mem done rows))
  | [] => return ⟨True.intro⟩
  | a :: rest => do
    let some ⟨next, step⟩ := Automatic.hop mem a | throw "instruction"
    let ⟨eq⟩ ← verify (next = rest.headD done) "transition"
    let ⟨tail⟩ ← transitions mem done rest
    return ⟨⟨eq ▸ step, tail⟩⟩

/-- Bind the selected segment of an execution to the certified entry,
arguments, original words and full backend obligations. -/
def execute (p : V1.Sierra) (c : V1.Casm) (cert : Cert) (md : Meta) (r : Report)
    (f : SFunc) (args : List Sierra.Value) (image : Array Felt) (rows : List Registers)
    (entry exitRow steps : Nat) :
    Check (PLift (∃ s t, rows[entry]? = some s ∧ rows[exitRow]? = some t ∧
      Automatic.Run p c cert md r f args (Automatic.memoryAt image) 1 s t)) := do
  let mem := Automatic.memoryAt image
  let some s := rows[entry]? | throw "missing entry"
  let some ⟨e, he⟩ := Automatic.entryOf p cert f | throw "function"
  let ⟨pc⟩ ← verify (s.pc = 1 + e) "entry point"
  let ⟨fp⟩ ← verify (s.ap = s.fp) "frame"
  let ⟨params⟩ ← verify ((paramCells args.flatten.length).eval mem s = some args.flatten) "arguments"
  let ⟨loaded⟩ ← verify (Automatic.loadTest mem 1 c.bytecode.toList) "program"
  let ⟨bound⟩ ← verify (1 + c.bytecode.size < 2^64) "code size"
  let A := annotOf p c cert md r.envs
  let some ⟨t, path⟩ := Automatic.replay A image s.fp image.size steps s | throw "replay"
  let ⟨ends⟩ ← verify (rows[entry]? = some s ∧ rows[exitRow]? = some t) "return row"
  have run : Automatic.Run p c cert md r f args mem 1 s t :=
    ⟨⟨e, he, pc⟩, Automatic.loaded loaded, bound, fun _ => rfl, fp, params, path.ret, path.frame,
      false, steps, path.steps, fun m u path' => (path.safe m u path').1,
      fun m u i comp path' => (path.safe m u path').2 i comp⟩
  return ⟨s, t, ends.1, ends.2, run⟩

private def row (ns : List Nat) : Check Registers :=
  match ns with
  | [pc,ap,fp] => .ok ⟨pc,ap,fp⟩
  | _ => .error "register arity"

/-- Raw memory including the relocation sentinel, and all CPU states. -/
structure Observation where
  /-- Cells are compared before reducing modulo PRIME. -/
  cells : Array Nat
  /-- One pre-state per instruction. -/
  rows : List Registers

/-- Refuse extraneous fields and any register tuple of the wrong arity. -/
def parse (data : Lean.Json) : Check Observation := do
  certFields data "external VM trace" ["registers","memory"]
  let rows ← (← data.getObjValAs? (List (List Nat)) "registers").mapM row
  return ⟨← data.getObjValAs? (Array Nat) "memory", rows⟩

/-- Changing any observed register or memory cell must be visible to the verifier. -/
def audit {P : Array Nat → List Registers → Prop}
    (check : ∀ cells rows, Check (PLift (P cells rows))) (o : Observation) :
    Check { _n : Nat // P o.cells o.rows } := do
  let cells := o.cells
  let rows := o.rows
  let ⟨ok⟩ ← check cells rows
  let mut refused := 0
  for s in rows, i in [:rows.length] do
    for bad in [{s with pc := s.pc + 1}, {s with ap := s.ap + 1}, {s with fp := s.fp + 1}] do
      if (check cells (rows.set i bad)).isOk then throw s!"accepted changed register at {i}"
      refused := refused + 1
  for i in [:cells.size] do
    if (check (cells.set! i (cells[i]! + 1)) rows).isOk then throw s!"accepted changed cell at {i}"
    refused := refused + 1
  for bad in [cells.pop, cells.set! (cells.size - 1) (cells.back! + PRIME)] do
    if (check bad rows).isOk then throw "accepted truncated or noncanonical memory"
    refused := refused + 1
  return ⟨refused, ok⟩

end VmTrace
