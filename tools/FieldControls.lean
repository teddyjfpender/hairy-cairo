import HairyCairoChecker.Source.FieldTranslation

/-! # Artifact changes and concrete replays for the pinned felt_arith pair -/

namespace FieldControls

open HairyCairoSpec HairyCairoSpec.Refine HairyCairoSpec.Source HairyCairoChecker HairyCairoChecker.V1
open HairyCairoChecker.Source
open CompiledField FieldTranslation ProgramProof

private def require (ok : Bool) (reason : String) : IO Unit := do
  unless ok do throw (IO.userError reason)

variable {version : Upstream} {bytes : ByteArray} {p : V1.Sierra} {c : V1.Casm} {cert : Cert} {md : Meta}

/-- Recheck either route under changes to the source, CASM or certificate. -/
abbrev Recheck := ByteArray → V1.Casm → Cert → Except String Unit

private def changes (b : Bound version bytes p c cert md) (recheck : Recheck) : IO Nat := do
  let _ ← IO.ofExcept (recheck bytes c cert)
  let v := b.proof
  let reject := fun c cert => (CompiledField.layout p c cert md v.r).isOk.not
  let mut refused := 0
  for i in [:c.bytecode.size] do
    let bad := {c with bytecode := c.bytecode.set! i (c.bytecode[i]! + 1)}
    require (reject bad cert) s!"altered machine word at {i}"
    refused := refused + 1
  -- This is the same field value as -18, but the signed artifact must match.
  let rel := {c with bytecode := c.bytecode.set! 19 (Int.ofNat (PRIME - 18))}
  require (reject rel cert && reject {c with hints := [(3, ["extra"])]} cert)
    "changed encoding or injected hints"
  refused := refused + 2
  let [lo, hi] := (List.range cert.stmts.size).filter (fun i => cert.stmts[i]!.impl == "return")
    | throw (IO.userError "expected two return sites")
  let move := fun i => {cert with stmts := cert.stmts.set! i {cert.stmts[i]! with pc := 1}}
  for bad in [{cert with entries := [some 14, some 0]}, {cert with entries := [some 0]},
      {cert with codeSize := 20}, move lo, move hi] do
    require (reject c bad) "wrong entry, code length or RET"
    refused := refused + 1
  let mix := v.layout.mix
  let caller := v.layout.caller
  let [r] := mix.rets | throw (IO.userError "expected one return type")
  let some [ok, fail] := fields p r "Enum" resultId | throw (IO.userError "result")
  let some [marker, _] := fields p fail "Struct" tupleId | throw (IO.userError "panic")
  -- Keep all members and sizes while changing only a nominal ID.
  let fake := Lean.Json.mkObj [("UserType", Lean.Json.mkObj [("id", Lean.toJson [1])])]
  for n in [r, ok, fail, marker] do
    let types := p.types.map fun (i, d) =>
      (i, if n == i then {d with args := fake :: d.args.drop 1} else d)
    require (!abi {p with types} mix caller) s!"changed nominal type at {n}"
    refused := refused + 1
  require (!abi p mix {caller with rets := [ok]} && !abi p {mix with params := []} caller)
    "changed entry signature"
  let other := if version == .cairo219 then Upstream.cairo222 else Upstream.cairo219
  let switched := if c.upstream.isSome then none else some version
  for (program, receipt) in [({c with upstream := switched}, cert), ({c with upstream := some other}, cert),
      (c, {cert with upstream := other})] do
    let .error "artifact profile" := recheck bytes program receipt
      | throw (IO.userError "profile control failed")
    refused := refused + 1
  for bad in [bytes.push 0, bytes.extract 0 (bytes.size - 1), bytes.set! 0 32] do
    let .error "source bytes" := recheck bad c cert
      | throw (IO.userError "accepted changed source")
    refused := refused + 1
  return refused + 2

/-- Open cases in replay order, followed by the unmodified closed caller. -/
def samples : List Case :=
  let top := Felt.ofInt (-1)
  [.mix 0 0, .mix 1 0, .mix 0 1, .mix 1 1, .mix top 0, .mix 0 top, .mix top top,
   .mix (Felt.ofNat' (PRIME/2)) (Felt.ofNat' (PRIME/3)), .mix 1234567 89, .caller]

/-- Run the independent executable checker on concrete images and mutate
every non-code cell, both counts and the final image extent. -/
def check (b : Bound version bytes p c cert md) (observation : Lean.Json) (recheck : Recheck) :
    IO (Nat × Nat) := do
  let expected ← IO.ofExcept (observation.getObjValAs? (List String) "values")
  let status ← IO.ofExcept (observation.getObjValAs? String "status")
  let resources ← IO.ofExcept (observation.getObjVal? "resources")
  let count ← IO.ofExcept (resources.getObjValAs? Nat "steps")
  let length ← IO.ofExcept (resources.getObjValAs? Nat "bytecode_len")
  require (status == "success" && count == Case.caller.steps + 1 && length == c.bytecode.size &&
    expected == [toString (quotient 1234567 89).val]) "pinned closed observation"
  let mut refused ← changes b recheck
  let mut checked := 0
  for w in samples do
    let f := b.proof.layout.function w
    let run := fun img steps => V1.Automatic.checkRun p c cert md f img steps w.args
    let img := image c w
    let vs ← IO.ofExcept (run img w.steps)
    require (vs == answer w && img.size == w.final.ap) s!"incorrect frame at {w.offset}"
    let [[tag, pad, q]] := vs | throw (IO.userError "return shape")
    let (a, d) := w.pair
    require (tag == 0 && pad == 0 &&
      q.val * 7 % PRIME == (a.val * d.val + a.val + PRIME - d.val) % PRIME) "quotient law"
    checked := checked + 1
    for i in [1 + c.bytecode.size:img.size] do
      let altered := img.set! i (img[i]! + 1)
      require (!(run altered w.steps).isOk) s!"accepted changed cell {i} at entry {w.offset}"
      refused := refused + 1
    for (data, k) in [(img, w.steps - 1), (img, w.steps + 1), (img.extract 0 (img.size - 1), w.steps)] do
      require (!(run data k).isOk) "accepted wrong count or truncated frame"
      refused := refused + 1
  require (checked == 10 && refused == 202) s!"coverage changed to {checked}/{refused}"
  return (checked, refused)

end FieldControls
