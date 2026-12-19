import HairyCairoChecker.Source.Conversions
import ProgramRunner

/-! # Symbolic narrow and its closed direct caller on both metered translations -/

open HairyCairoSpec HairyCairoChecker HairyCairoChecker.V1
open HairyCairoSpec.Source.Conversions HairyCairoChecker.Source
open HairyCairoChecker.Source.Conversions

variable {v : Upstream} {bytes : ByteArray} {p : V1.Sierra} {c : V1.Casm} {cert : Cert} {md : Meta}

private abbrev Recheck := ByteArray → V1.Casm → Cert → Except String Unit

private def require (ok : Bool) (msg : String) : IO Unit := do
  unless ok do throw (IO.userError msg)

private def refuses (out : Except String Unit) (reason : String) : IO Unit := do
  match out with
  | .ok _ => throw (IO.userError s!"accepted changed {reason}")
  | .error e => require (e == reason) s!"expected {reason}, got {e}"

private def artifacts (b : Bound v bytes p c cert md) (again : Recheck) : IO Nat := do
  discard <| IO.ofExcept (again bytes c cert)
  let mut count := 0
  let some src := String.fromUTF8? bytes | throw (IO.userError "source encoding")
  for raw in [bytes.push 0,bytes.extract 0 (bytes.size-1),bytes.set! 0 32,
      (src.replace "unwrap_or(3)" "unwrap_or(2)").toUTF8,
      (src.replace "0xfedcba98" "0xfedcba99").toUTF8] do
    refuses (again raw c cert) "source bytes"
    count := count + 1
  let other := if v == .cairo219 then Upstream.cairo222 else Upstream.cairo219
  let switched := if c.upstream.isSome then none else some v
  for (code,receipt) in [({c with upstream := switched},cert),({c with upstream := some other},cert),
      (c,{cert with upstream := other})] do
    refuses (again bytes code receipt) "artifact profile"
    count := count + 1
  for wrong in [[some 78,some 0],[some 0],[some 0,none],[some 0,some 77],[some 0,some 78,some 78]] do
    refuses (again bytes c {cert with entries := wrong}) "entry points"
    count := count + 1
  for i in [:c.bytecode.size] do
    refuses (again bytes {c with bytecode := c.bytecode.modify i (·+1)} cert) "machine code or hints"
    count := count + 1
  let some i := c.bytecode.findIdx? (· < 0) | throw (IO.userError "missing relative call")
  refuses (again bytes {c with bytecode := c.bytecode.modify i (·+Int.ofNat PRIME)} cert)
    "machine code or hints"
  count := count + 1
  let [(0,[x]),(23,[y]),(46,[z])] := c.hints | throw (IO.userError "narrow hints")
  for bad in [[],[(0,[x]),(23,[y])],[(1,[x]),(23,[y]),(46,[z])],[(0,[x]),(23,[z]),(46,[y])],
      [(0,[x ++ "!"]),(23,[y]),(46,[z])],[(0,[x]),(23,[y]),(46,[z,z])]] do
    refuses (again bytes {c with hints := bad} cert) "machine code or hints"
    count := count + 1
  let f := b.layout.helper
  let g := b.layout.main
  for bad in [abi v p {f with params := f.params.reverse} g,abi v p {f with rets := []} g,
      abi v p f {g with rets := g.rets.reverse},abi v p f {g with params := []},
      abi v p {f with id := g.id} g,abi other p f g,abi v {p with declared := []} f g] do
    require (!bad) "accepted changed nominal declaration"
    count := count + 1
  for i in [:p.stmts.size] do
    require (!abi v {p with stmts := p.stmts.set! i (.ret [999])} f g) s!"unchecked row {i}"
    count := count + 1
  for i in [1,13,25,44,46,55,64] do
    let some (SStmt.invoke lf xs bs) := p.stmts[i]? | throw (IO.userError "site")
    let changed := bs.map fun br => {br with results := br.results.map (·+1)}
    require (!abi v {p with stmts := p.stmts.set! i (.invoke lf xs changed)} f g)
      s!"unchecked output variables at {i}"
    count := count + 1
  for (id,_) in p.types do
    let altered := p.types.map fun (j,d) => (j,if j == id then {d with generic := "other"} else d)
    require (!abi v {p with types := altered} f g) s!"unchecked nominal type {id}"
    count := count + 1
  for i in [1,13,25,44] do
    let bad := {cert with stmts := cert.stmts.modify i fun row => {row with pc := row.pc+1}}
    require (!(again bytes c bad).isOk) s!"accepted relocated statement {i}"
    count := count + 1
  for bad in ([⟨[(1,300)],[]⟩,⟨[],[(13,[1])]⟩] : List Meta) do
    require (!(validate v bytes p c cert bad b.profile.2).isOk) "unexpected metadata"
    count := count + 1
  return count

private def samples : List Input :=
  ([0,1,255,256,257,2^32-1,2^32,2^32+1,2^64-1,2^64,2^64+1,
    ⟨2^128-1,by decide⟩,sample] : List Word).map Input.helper ++ [.caller]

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
    cells == Input.caller.checks.length && values == Input.caller.values.map toString)
    "pinned observation"
  require (b.report.uses == required && b.report.scopes == [("range_check",3)]) "range obligations"
  let mut rejected ← artifacts b again
  let mut checked := 0
  for i in samples do
    let img := image c i
    let run := fun memory n => Automatic.checkRun p c cert md (b.layout.function i) memory n (args i)
    let vs ← IO.ofExcept (run img (steps i))
    require (vs == result i && vs.map (·.map Fin.val) == [[150],i.values]) "source result"
    require (img.size == 150 && (img.extract 147 150).toList.map Fin.val == i.checks)
      "physical range cells"
    checked := checked + 1
    let (fp,last) := match i with
      | .helper _ => (114,137)
      | .caller => (117,147)
    let selectors := [fp,fp+5,fp+10]
    let extra := if ([.helper 0,.helper (2^128-1),.caller] : List Input).contains i then
        List.range' 110 (last-110) else selectors
    for j in extra ++ [147,148,149] do
      let value := img[j]!
      let bad := img.set! j (if selectors.contains j && value != 0 then 0 else value+1)
      require (!(run bad (steps i)).isOk) s!"altered witness cell {j} in invocation {checked}"
      rejected := rejected + 1
    for k in [steps i - 1,steps i + 1] do
      require (!(run img k).isOk) s!"wrong instruction count {k}"
      rejected := rejected + 1
    require (!(run img.pop (steps i)).isOk) "missing final range cell"
    rejected := rejected + 1
  return ⟨checked,rejected,none⟩

private def check : ProgramRunner.Check := fun ref native vm => do
  require vm.isNone "no external trace handler for this template"
  let bound ← IO.ofExcept
    (Conversions.bind ref.version ref.bytes ref.program ref.code ref.cert ref.md)
  let first ← controls bound ref.observation fun raw code cert =>
    (Conversions.bind ref.version raw ref.program code cert ref.md).map fun _ => ()
  let some n := native | return (first,none)
  let ⟨b,_,_⟩ ← IO.ofExcept (paired bound n.replay n.code n.cert n.md)
  let second ← controls b ref.observation fun raw code cert =>
    (bindNative ref.version raw code cert n.md n.replay).map fun _ => ()
  return (first,some second)

/-- Compare the exact source on the reference and, when supplied, placed native route. -/
def main (args : List String) : IO Unit :=
  ProgramRunner.run args "hc-test/source-conversions/v1" check
