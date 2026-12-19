import FieldControls

/-! # Connect untrusted external field traces to the verified metered artifact

The external VM executes the original caller or a seven-word test caller
appended after the intact program. Both paths include the final return.
-/

namespace FieldVm

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine
open HairyCairoChecker HairyCairoChecker.V1 HairyCairoChecker.Source
open CompiledField FieldControls FieldTranslation

private abbrev Check := Except String

private def verify (p : Prop) [Decidable p] (error : String) : Check (PLift p) :=
  if h : p then return ⟨h⟩ else throw error

private def follows (mem : Memory) (done : Registers) : List Registers → Prop
  | [] => True
  | a :: rest => Step mem a (rest.headD done) ∧ follows mem done rest

private def transitions (mem : Memory) (done : Registers) :
    (rows : List Registers) → Check (PLift (follows mem done rows))
  | [] => return ⟨True.intro⟩
  | a :: rest => do
    let some ⟨next, step⟩ := Automatic.hop mem a | throw "instruction"
    let ⟨eq⟩ ← verify (next = rest.headD done) "transition"
    let ⟨tail⟩ ← transitions mem done rest
    return ⟨⟨eq ▸ step, tail⟩⟩

private def extent : Case → Nat
  | .mix .. => 44
  | .caller => 37

private def first : Case → Registers
  | .mix .. => ⟨22,31,31⟩
  | .caller => ⟨15,24,24⟩

private def entry : Case → Nat
  | .mix .. => 3
  | .caller => 0

private def exitRow : Case → Nat
  | .mix .. => 12
  | .caller => 13

private def wrapper (mem : Memory) : Case → Bool
  | .mix x y => Automatic.loadTest mem 22
      [5189976364521848832, x.val, 5189976364521848832, y.val, 1226245742482522112, -25, 2345108766317314046]
  | .caller => true

variable {version : Upstream} {bytes : ByteArray} {p : V1.Sierra} {c : V1.Casm} {cert : Cert} {md : Meta}

private def valid (b : Bound version bytes p c cert md) (w : Case)
    (cells : Array Nat) (rows : List Registers) : Prop :=
  let mem := Automatic.memoryAt (cells.map Felt.ofNat')
  let n := extent w
  cells.size = n ∧ cells.all (· < PRIME) ∧ cells[0]? = some 0 ∧
    rows.length = 14 ∧ rows.head? = some (first w) ∧ wrapper mem w ∧
    follows mem ⟨n,n,n⟩ rows ∧
    ∃ s t vs, rows[entry w]? = some s ∧ rows[exitRow w]? = some t ∧
      Automatic.Run p c cert md b.proof.r (b.proof.layout.function w) w.args mem 1 s t ∧
      model.possible bytes w vs ∧ (stackRef 3).eval mem t = some vs.flatten

private def replay (b : Bound version bytes p c cert md) (w : Case)
    (cells : Array Nat) (rows : List Registers) : Check (PLift (valid b w cells rows)) := do
  let n := extent w
  let ⟨shape⟩ ← verify (cells.size = n ∧ cells.all (· < PRIME) ∧ cells[0]? = some 0 ∧
    rows.length = 14 ∧ rows.head? = some (first w)) "trace extent or entry"
  let image := cells.map Felt.ofNat'
  let mem := Automatic.memoryAt image
  let ⟨extra⟩ ← verify (wrapper mem w) "test caller"
  let ⟨trace⟩ ← transitions mem ⟨n,n,n⟩ rows
  let f := b.proof.layout.function w
  let some s := rows[entry w]? | throw "missing entry"
  let some ⟨e, he⟩ := Automatic.entryOf p cert f | throw "function"
  let ⟨pc⟩ ← verify (s.pc = 1 + e) "entry point"
  let ⟨fp⟩ ← verify (s.ap = s.fp) "frame"
  let ⟨args⟩ ← verify ((paramCells w.args.flatten.length).eval mem s = some w.args.flatten) "arguments"
  let ⟨loaded⟩ ← verify (Automatic.loadTest mem 1 c.bytecode.toList) "program"
  let ⟨bound⟩ ← verify (1 + c.bytecode.size < 2^64) "code size"
  let A := annotOf p c cert md b.proof.r.envs
  let some ⟨t, path⟩ := Automatic.replay A image s.fp image.size w.steps s | throw "replay"
  let ⟨ends⟩ ← verify (rows[entry w]? = some s ∧ rows[exitRow w]? = some t) "return row"
  have run : Automatic.Run p c cert md b.proof.r f w.args mem 1 s t :=
    ⟨⟨e, he, pc⟩, Automatic.loaded loaded, bound, fun _ => rfl, fp, args, path.ret, path.frame,
      false, w.steps, path.steps, fun m u r => (path.safe m u r).1,
      fun m u i comp r => (path.safe m u r).2 i comp⟩
  return ⟨shape.1, shape.2.1, shape.2.2.1, shape.2.2.2.1, shape.2.2.2.2, extra, trace,
    s, t, answer w, ends.1, ends.2, run, meaning_eq w, (b.proof.all_runs w run).1⟩

private def row (ns : List Nat) : Check Registers :=
  match ns with
  | [pc,ap,fp] => .ok ⟨pc,ap,fp⟩
  | _ => .error "register arity"

-- Changing any observed register or memory cell must be visible to the verifier.
private def audit (b : Bound version bytes p c cert md) (w : Case) (data : Lean.Json) : Check Nat := do
  certFields data "external VM trace" ["registers","memory"]
  let rows ← (← data.getObjValAs? (List (List Nat)) "registers").mapM row
  let cells ← data.getObjValAs? (Array Nat) "memory"
  let check := replay b w
  let _ ← check cells rows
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
  return refused

/-- All ten cases must agree with the pinned program under the external VM's own frames. -/
def check (b : Bound version bytes p c cert md) (traces : Lean.Json) : Check Nat := do
  let runs ← traces.getArr?
  unless runs.size == 10 && runs.size == samples.length do throw "wrong external execution count"
  let mut refused := 0
  for w in samples, data in runs do
    refused := refused + (← audit b w data)
  unless refused == 873 do throw "external mutation count"
  return refused

end FieldVm
