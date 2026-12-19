import HairyCairoChecker.Source.Constants
import ProgramRunner
import FiniteVm

/-! # Check the full domain of the closed constant pair on both producers -/

open HairyCairoSpec HairyCairoChecker HairyCairoChecker.V1
open HairyCairoChecker.Source.Constants

private def require (ok : Bool) (msg : String) : IO Unit := do
  unless ok do throw (IO.userError msg)

private abbrev Recheck := ByteArray → V1.Casm → Cert → Except String Unit

private def controls {v : Upstream} {bytes : ByteArray} {p : V1.Sierra}
    {c : V1.Casm} {cert : Cert} {md : Meta}
    (b : Bound v bytes p c cert md) (obs : Lean.Json) (vm : Option Lean.Json) (again : Recheck) :
    IO ProgramRunner.Counts := do
  let status ← IO.ofExcept (obs.getObjValAs? String "status")
  let values ← IO.ofExcept (obs.getObjValAs? (List String) "values")
  let resources ← IO.ofExcept (obs.getObjVal? "resources")
  let steps ← IO.ofExcept (resources.getObjValAs? Nat "steps")
  let length ← IO.ofExcept (resources.getObjValAs? Nat "bytecode_len")
  require (status == "success" && steps == 3 && length == c.bytecode.size &&
    values == (result ()).flatten.map (fun x => toString x.val)) "pinned closed observation"
  let reject := fun (out : Except String Unit) (reason : String) => do
    let .error e := out | throw (IO.userError s!"accepted changed {reason}")
    require (e == reason) s!"expected {reason}, got {e}"
  let other := if v == .cairo219 then Upstream.cairo222 else Upstream.cairo219
  let mut count := 0
  for raw in [bytes.push 0, bytes.extract 0 (bytes.size - 1), text other] do
    reject (again raw c cert) "source bytes"
    count := count + 1
  for entries in [[], [some 1], [some 0, some 0]] do
    reject (again bytes c {cert with entries}) "entry point"
    count := count + 1
  for i in [:c.bytecode.size] do
    let bad := {c with bytecode := c.bytecode.set! i (c.bytecode[i]! + 1)}
    reject (again bytes bad cert) "machine code or hints"
    count := count + 1
  for bad in [{c with bytecode := c.bytecode.set! 1 (PRIME - 11 : Int)},
              {c with bytecode := (c.bytecode.set! 1 2309737967).set! 3 (-11)},
              {c with hints := [(0, ["extra"])]}] do
    reject (again bytes bad cert) "machine code or hints"
    count := count + 1
  let run := fun memory n => Automatic.checkRun p c cert md b.layout.main memory n []
  let img := image c
  let vs ← IO.ofExcept (run img 2)
  require (vs == result ()) "concrete tuple mismatches source"
  for i in [1 + c.bytecode.size:img.size] do
    require (!(run (img.set! i (img[i]! + 1)) 2).isOk) s!"altered frame at {i}"
    count := count + 1
  for n in [1, 3] do
    require (!(run img n).isOk) s!"wrong RET at step {n}"
    count := count + 1
  let external ← vm.mapM fun data =>
    IO.ofExcept (FiniteVm.check b.evidence [()] (by simp) data)
  return ⟨1, count, external⟩

private def check : ProgramRunner.Check := fun ref native vm => do
  let bound ← IO.ofExcept (bind ref.version ref.bytes ref.program ref.code ref.cert ref.md)
  let first ← controls bound ref.observation vm fun raw code cert =>
    (bind ref.version raw ref.program code cert ref.md).map fun _ => ()
  let some n := native | return (first, none)
  let ⟨b, _, _⟩ ← IO.ofExcept (paired bound n.replay n.code n.cert n.md)
  let second ← controls b ref.observation vm fun raw code cert =>
    (bindNative ref.version raw code cert n.md n.replay).map fun _ => ()
  return (first, some second)

/-- Compare each verified producer against the exact source independently. -/
def main (args : List String) : IO Unit :=
  ProgramRunner.run args "hc-test/source-constants/v1" check
