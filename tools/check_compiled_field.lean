import ProgramRunner
import FieldVm
import Lean

/-! Replay the two-entry proof against the pinned artifacts and fresh metered certificate. -/

open HairyCairoChecker HairyCairoChecker.V1
open Lean (Json)

open HairyCairoChecker.Source
open ProgramProof
open FieldControls HairyCairoSpec.Source

private def paired {version : Upstream} {bytes : ByteArray} {p : V1.Sierra} {c : V1.Casm} {cert : Cert}
    {md : Meta} (ref : Bound version bytes p c cert md)
    {l s k : Json} {lh sh : String} {tr : LirSierra.Translation}
    (h : LirSierra.check l s k lh sh = .ok tr) (d : V1.Casm) (t : Cert) (m : Meta) :
    Except String {b : Bound version bytes tr.target d t m //
      (∀ H, Preserves CompiledField.model (lowered tr d t m b.proof.r H) bytes b.proof.layout) ∧
      Preserves (machine p c cert md ref.proof.r) (machine tr.target d t m b.proof.r)
        ref.proof.layout b.proof.layout} := do
  let b ← bindNative version bytes d t m h
  return ⟨b, b.lowered h, ref.compatible b⟩

private def controls {version : Upstream} {bytes : ByteArray} {p : V1.Sierra} {c : V1.Casm}
    {cert : Cert} {md : Meta} (b : Bound version bytes p c cert md)
    (obs : Json) (vm : Option Json) (recheck : Recheck) : IO ProgramRunner.Counts := do
  let (runs, refused) ← FieldControls.check b obs recheck
  let checked ← vm.mapM fun data => IO.ofExcept (FieldVm.check b data)
  return ⟨runs, refused, checked⟩

private def check : ProgramRunner.Check := fun ref native vm => do
  let bound ← IO.ofExcept (FieldControls.bind ref.version ref.bytes ref.program ref.code ref.cert ref.md)
  let first ← controls bound ref.observation vm fun raw d t =>
    (FieldControls.bind ref.version raw ref.program d t ref.md).map fun _ => ()
  let some n := native | return (first, none)
  let ⟨b, _, _⟩ ← IO.ofExcept (paired bound n.replay n.code n.cert n.md)
  let second ← controls b ref.observation vm fun raw d t =>
    (bindNative ref.version raw d t n.md n.replay).map fun _ => ()
  return (first, some second)

-- Recheck transitive axiom dependencies on every fresh elaboration of the harness.
run_cmd do
  for decl in [``CompiledField.literal_iff, ``CompiledField.literal_none, ``CompiledField.literal_division,
      ``CompiledField.quotient_iff, ``CompiledField.eval_eq, ``CompiledField.meaning_eq,
      ``CompiledField.Layout.execute, ``CompiledField.verify, ``CompiledField.Verified.execution,
      ``CompiledField.Verified.total, ``CompiledField.Verified.all_runs, ``FieldControls.bind,
      ``FieldControls.Bound.sierra, ``FieldControls.Bound.preserves, ``FieldControls.Bound.compatible,
      ``metered, ``FieldVm.check, ``bindNative, ``Bound.lowered, ``paired] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on {ax}"

/-- The test runner independently selects the release and the on-disk inputs. -/
def main (args : List String) : IO Unit :=
  ProgramRunner.run args "hc-test/source-field/v1" check
