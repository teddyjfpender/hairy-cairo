import HairyCairoChecker.Source.FiniteLayouts
import ProgramRunner
import FiniteVm

/-! # Complete finite translations and named rejection controls -/

open HairyCairoSpec HairyCairoChecker HairyCairoChecker.V1
open HairyCairoChecker.Source HairyCairoSpec.Source
open FiniteTranslation

variable {I : Type} {d : Template I} {v : Upstream} {bytes : ByteArray} {p : V1.Sierra}
  {c : V1.Casm} {cert : Cert} {md : Meta}

private abbrev Recheck (α : Type) := Template α → ByteArray → V1.Casm → Cert → Except String Unit

private def require (ok : Bool) (msg : String) : IO Unit := do
  unless ok do throw (IO.userError msg)

private def refused (out : Except String Unit) (reason : String) : IO Unit := do
  match out with
  | .ok _ => throw (IO.userError s!"accepted changed {reason}")
  | .error e => require (e == reason) s!"expected {reason}, got {e}"

-- The wrong model differs only at the caller, only at open invocations, or
-- only by a field modulus. Both compilers still agree with each other.
private def change (t : Template I) (closed : Bool) (delta : Nat) : Template I :=
  {t with source := fun version =>
    let s := t.source version
    {s with result := fun i =>
      if i.isNone == closed then (s.result i).modify 0 (· + delta) else s.result i}}

private def artifacts (b : Bound d v bytes p c cert md) (again : Recheck I) : IO Nat := do
  let _ ← IO.ofExcept (again d bytes c cert)
  let mut count := 0
  for raw in [bytes.push 0, bytes.extract 0 (bytes.size - 1), bytes.set! 0 32] do
    refused (again d raw c cert) "source bytes"
    count := count + 1
  let other := if v == .cairo219 then Upstream.cairo222 else Upstream.cairo219
  let switched := if c.upstream.isSome then none else some v
  for (code, receipt) in [({c with upstream := switched}, cert), ({c with upstream := some other}, cert),
      (c, {cert with upstream := other})] do
    refused (again d bytes code receipt) "artifact profile"
    count := count + 1
  for wrong in [[some d.callerPc, some 0], [some 0], [some 0, none]] do
    refused (again d bytes c {cert with entries := wrong}) "entry points"
    count := count + 1
  for i in [:c.bytecode.size] do
    let bad := {c with bytecode := c.bytecode.set! i (c.bytecode[i]! + 1)}
    refused (again d bytes bad cert) "machine code or hints"
    count := count + 1
  let some i := c.bytecode.findIdx? (· < 0) | throw (IO.userError "missing relative call")
  let equivalent := {c with bytecode := c.bytecode.set! i (c.bytecode[i]! + PRIME)}
  for bad in [equivalent, {c with hints := [(0, ["extra"])]}] do
    refused (again d bytes bad cert) "machine code or hints"
    count := count + 1
  for closed in [true, false] do
    refused (again (change d closed 1) bytes c cert) "source value"
    refused (again (change d closed PRIME) bytes c cert) "noncanonical source cell"
    count := count + 2
  let f := b.layout.callee
  let g := b.layout.caller
  require (!d.abi p {f with params := []} g && !d.abi p f {g with rets := []}) "signature"
  count := count + 2
  let fake := Lean.Json.mkObj [("UserType", Lean.Json.mkObj [("id", Lean.toJson [1])])]
  for (n, row) in p.types do
    let replacements := match row.generic with
      | "Enum" | "Struct" => [fake :: row.args.drop 1]
      | "BoundedInt" => [row.args.take 1 ++ row.args.take 1, row.args.drop 1 ++ row.args.drop 1]
      | _ => []
    for bad in replacements do
      let types := p.types.map fun (id, t) => (id, if n == id then {t with args := bad} else t)
      require (!d.abi {p with types} f g) s!"changed nominal type or bounds at {n}"
      count := count + 1
  return count

private def controls (b : Bound d v bytes p c cert md) (obs : Lean.Json) (vm : Option Lean.Json) (again : Recheck I) :
    IO ProgramRunner.Counts := do
  let status ← IO.ofExcept (obs.getObjValAs? String "status")
  let values ← IO.ofExcept (obs.getObjValAs? (List String) "values")
  let resources ← IO.ofExcept (obs.getObjVal? "resources")
  let count ← IO.ofExcept (resources.getObjValAs? Nat "steps")
  let length ← IO.ofExcept (resources.getObjValAs? Nat "bytecode_len")
  let source := d.source v
  require (status == "success" && count == d.steps none + 1 && length == c.bytecode.size &&
    values == (source.result none).map toString) "pinned closed observation"
  let mut rejected ← artifacts b again
  let mut checked := 0
  let a := policy d v p c cert
  for i in source.calls do
    let img := a.image c i
    let run := fun memory steps => Automatic.checkRun p c cert md (b.layout.function i)
      memory steps (a.args i)
    let vs ← IO.ofExcept (run img (d.steps i))
    require (vs == a.result i) "concrete result differs from source"
    checked := checked + 1
    for j in [1 + c.bytecode.size:img.size] do
      let bad := img.set! j (img[j]! + 1)
      require (!(run bad (d.steps i)).isOk) s!"altered witness cell {j} in invocation {checked}"
      rejected := rejected + 1
    for k in [d.steps i - 1, d.steps i + 1] do
      require (!(run img k).isOk) s!"wrong step count {k}"
      rejected := rejected + 1
  let external ← vm.mapM fun data =>
    IO.ofExcept (FiniteVm.check b.evidence source.calls source.complete data)
  return ⟨checked, rejected, external⟩

private def check (t : Template I) : ProgramRunner.Check := fun ref native vm => do
  let bound ← IO.ofExcept
    (FiniteTranslation.bind t ref.version ref.bytes ref.program ref.code ref.cert ref.md)
  let first ← controls bound ref.observation vm fun template raw code cert =>
    (FiniteTranslation.bind template ref.version raw ref.program code cert ref.md).map fun _ => ()
  let some n := native | return (first, none)
  let ⟨b, _, _⟩ ← IO.ofExcept (paired bound n.replay n.code n.cert n.md)
  let second ← controls b ref.observation vm fun template raw code cert =>
    (bindNative template ref.version raw code cert n.md n.replay).map fun _ => ()
  return (first, some second)

/-- Exact templates selected by the verifier, never from a submitted receipt. -/
def main (args : List String) : IO Unit := do
  match args with
  | "boolean_ops" :: rest => ProgramRunner.run rest "hc-test/source-boolean/v1" (check boolean)
  | "bounded_nonzero" :: rest => ProgramRunner.run rest "hc-test/source-bounded/v1" (check bounded)
  | _ => throw (IO.userError "unknown finite source template")
