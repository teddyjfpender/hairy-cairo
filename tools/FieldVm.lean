import FieldControls
import VmTrace

/-! # Connect untrusted external field traces to the verified metered artifact

The external VM executes the original caller or a seven-word test caller
appended after the intact program. Both paths include the final return.
-/

namespace FieldVm

open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine
open HairyCairoChecker HairyCairoChecker.V1 HairyCairoChecker.Source
open CompiledField FieldControls FieldTranslation ProgramProof VmTrace

private abbrev Check := Except String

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
  let ⟨ran⟩ ← execute p c cert md b.proof.r (b.proof.layout.function w) w.args
    image rows (entry w) (exitRow w) w.steps
  return ⟨by
    obtain ⟨s, t, start, stop, run⟩ := ran
    exact ⟨shape.1, shape.2.1, shape.2.2.1, shape.2.2.2.1, shape.2.2.2.2, extra, trace,
      s, t, answer w, start, stop, run, meaning_eq w, (b.proof.all_runs w run).1⟩⟩

/-- All ten cases must agree with the pinned program under the external VM's own frames. -/
def check (b : Bound version bytes p c cert md) (traces : Lean.Json) : Check Nat := do
  let runs ← traces.getArr?
  unless runs.size == 10 && runs.size == samples.length do throw "wrong external execution count"
  let mut refused := 0
  for w in samples, data in runs do
    refused := refused + (← audit (replay b w) (← VmTrace.parse data)).val
  unless refused == 873 do throw "external mutation count"
  return refused

end FieldVm
