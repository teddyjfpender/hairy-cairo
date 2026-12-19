import HairyCairoChecker.Source.Guarantees
import ProgramRunner

/-! # Three-entry preservation and negative tests on both metered translations -/

open HairyCairoSpec HairyCairoChecker HairyCairoChecker.V1
open HairyCairoSpec.Source.GuaranteeSource HairyCairoChecker.Source
open GuaranteeProof

variable {v : Upstream} {bytes : ByteArray} {p : V1.Sierra} {c : V1.Casm} {cert : Cert} {md : Meta}

private abbrev Recheck := ByteArray → V1.Casm → Cert → Except String Unit

private def require (ok : Bool) (msg : String) : IO Unit := do
  unless ok do throw (IO.userError msg)

private def refused (out : Except String Unit) (reason : String) : IO Unit := do
  match out with
  | .ok _ => throw (IO.userError s!"accepted changed {reason}")
  | .error e => require (e == reason) s!"expected {reason}, got {e}"

private def artifacts (b : Bound v bytes p c cert md) (again : Recheck) : IO Nat := do
  let _ ← IO.ofExcept (again bytes c cert)
  let mut count := 0
  for raw in [bytes.push 0, bytes.extract 0 (bytes.size - 1), bytes.set! 0 32, text (v == .cairo219)] do
    refused (again raw c cert) "source bytes"
    count := count + 1
  let other := if v == .cairo219 then Upstream.cairo222 else Upstream.cairo219
  let switched := if c.upstream.isSome then none else some v
  for (code, receipt) in [({c with upstream := switched}, cert), ({c with upstream := some other}, cert),
      (c, {cert with upstream := other})] do
    refused (again bytes code receipt) "artifact profile"
    count := count + 1
  for wrong in [[some 7, some 0, some 37], [some 0, some 37, some 7], [some 0, some 7],
      [some 0, none, some 37], [some 0, some 7, some 37, some 63]] do
    refused (again bytes c {cert with entries := wrong}) "entry points"
    count := count + 1
  for i in [:c.bytecode.size] do
    let bad := {c with bytecode := c.bytecode.set! i (c.bytecode[i]! + 1)}
    refused (again bytes bad cert) "machine code or hints"
    count := count + 1
  let some i := c.bytecode.findIdx? (· < 0) | throw (IO.userError "missing relative call")
  let sameField := {c with bytecode := c.bytecode.set! i (c.bytecode[i]! + PRIME)}
  refused (again bytes sameField cert) "machine code or hints"
  count := count + 1
  let [(7, [a,d,e])] := c.hints | throw (IO.userError "missing split hints")
  for bad in [[], [(8,[a,d,e])], [(7,[e,d,a])], [(7,[a,d])], [(7,[a,d,e,e])],
      [(7,[a ++ "!",d,e])], [(7,[a,d ++ "!",e])], [(7,[a,d,e ++ "!"])]] do
    refused (again bytes {c with hints := bad} cert) "machine code or hints"
    count := count + 1
  let z := b.layout.zero
  let f := b.layout.split
  let g := b.layout.main
  for bad in [abi p {z with params := []} f g, abi p z {f with params := f.params.reverse} g,
      abi p z {f with rets := []} g, abi p z f {g with rets := g.rets.reverse},
      abi p z f {g with params := []}] do
    require (!bad) "accepted a different nominal signature"
    count := count + 1
  return count

private def samples : List Call :=
  (List.finRange 11).map Call.zero ++
  ([0, 1, 0xffffffff, 0x100000000, 0x10000000000000000, 0x1000000000000000000000000,
    sample, ⟨2^128-1, by decide⟩] : List Word).map Call.split ++ [.caller]

private def controls (b : Bound v bytes p c cert md) (obs : Lean.Json) (again : Recheck) :
    IO ProgramRunner.Counts := do
  let status ← IO.ofExcept (obs.getObjValAs? String "status")
  let values ← IO.ofExcept (obs.getObjValAs? (List String) "values")
  let resources ← IO.ofExcept (obs.getObjVal? "resources")
  let count ← IO.ofExcept (resources.getObjValAs? Nat "steps")
  let length ← IO.ofExcept (resources.getObjValAs? Nat "bytecode_len")
  let builtins ← IO.ofExcept (resources.getObjVal? "builtins")
  let cells ← IO.ofExcept (builtins.getObjValAs? Nat "range_check_builtin")
  require (status == "success" && count == steps .caller + 1 && length == c.bytecode.size &&
    cells == Call.caller.rangeCells.length &&
    values == Call.caller.values.map (fun n => toString (Felt.ofInt n).val)) "pinned observation"
  let mut rejected ← artifacts b again
  let mut checked := 0
  for i in samples do
    let img := image c i
    let run := fun memory n => Automatic.checkRun p c cert md (b.layout.function i) memory n (args i)
    let vs ← IO.ofExcept (run img (steps i))
    require (vs == result i) "execution returned a different source result"
    let expected := i.rangeCells
    let actual := (img.extract (img.size - expected.length) img.size).toList.map Fin.val
    require (actual == expected) "incorrect physical range cells"
    checked := checked + 1
    for j in [1 + c.bytecode.size:img.size] do
      let bad := img.set! j (img[j]! + 1)
      require (!(run bad (steps i)).isOk) s!"altered witness cell {j} in invocation {checked}"
      rejected := rejected + 1
    for k in [steps i - 1, steps i + 1] do
      require (!(run img k).isOk) s!"wrong step count {k}"
      rejected := rejected + 1
    if !expected.isEmpty then
      require (!(run img.pop (steps i)).isOk) "missing final range cell"
      rejected := rejected + 1
  return ⟨checked, rejected, none⟩

private def check : ProgramRunner.Check := fun ref native vm => do
  require vm.isNone "no external trace handler for this template"
  let bound ← IO.ofExcept
    (GuaranteeProof.bind ref.version ref.bytes ref.program ref.code ref.cert ref.md)
  let first ← controls bound ref.observation fun raw code cert =>
    (GuaranteeProof.bind ref.version raw ref.program code cert ref.md).map fun _ => ()
  let some n := native | return (first, none)
  let ⟨b, _, _⟩ ← IO.ofExcept (paired bound n.replay n.code n.cert n.md)
  let second ← controls b ref.observation fun raw code cert =>
    (bindNative ref.version raw code cert n.md n.replay).map fun _ => ()
  return (first, some second)

/-- The exact files and the expected profile are selected by the verifier. -/
def main (args : List String) : IO Unit :=
  ProgramRunner.run args "hc-test/source-guarantees/v1" check
