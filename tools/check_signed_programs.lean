import HairyCairoChecker.Source.SignedPrograms
import ProgramRunner

/-! # `i128_ops` from the generic signed laws on both metered translations

The proof is `SignedPrograms.validate`. This driver replays concrete images
of edge inputs and checks that changed sources, profiles, entry tables, code
words, witness cells, range cells, instruction counts and coordinated
alignment changes are refused.
-/

open HairyCairoSpec HairyCairoChecker HairyCairoChecker.V1
open HairyCairoSpec.Source.SignedOps HairyCairoChecker.Source
open HairyCairoChecker.Source.SignedPrograms

variable {v : Upstream} {p : V1.Sierra} {c : V1.Casm} {cert : Cert} {md : Meta}

private abbrev Recheck := ByteArray → V1.Casm → Cert → Meta → Except String Unit

private def require (ok : Bool) (msg : String) : IO Unit := do
  unless ok do throw (IO.userError msg)

private def refuses (out : Except String Unit) (reason : String) : IO Unit := do
  match out with
  | .ok _ => throw (IO.userError s!"accepted changed {reason}")
  | .error _ => pure ()

private def artifacts (bytes : ByteArray) (md : Meta) (sierra metadata costs : Lean.Json)
    (sh : String) (again : Recheck) : IO Nat := do
  discard <| IO.ofExcept (again bytes c cert md)
  let mut count := 0
  let some src := String.fromUTF8? bytes | throw (IO.userError "source encoding")
  for raw in [bytes.push 0, bytes.extract 0 (bytes.size-1), bytes.set! 0 32,
      (src.replace "None => 77" "None => 78").toUTF8, (src.replace "cmp(5, 5)" "cmp(5, 6)").toUTF8] do
    refuses (again raw c cert md) "source bytes"
    count := count + 1
  let other := if v == .cairo219 then Upstream.cairo222 else Upstream.cairo219
  let switched := if c.upstream.isSome then none else some v
  for (code, receipt) in [({c with upstream := switched}, cert), ({c with upstream := some other}, cert),
      (c, {cert with upstream := other})] do
    refuses (again bytes code receipt md) "artifact profile"
    count := count + 1
  let es := cert.entries
  for wrong in [es.drop 1, es.set 2 ((es[2]?.join).map (· + 2))] do
    refuses (again bytes c {cert with entries := wrong} md) "entry points"
    count := count + 1
  -- The first and last words and the first two relative call targets. Each
  -- change replays the complete kernel check in the interpreter.
  let calls := ((List.range c.bytecode.size).filter fun i => c.bytecode[i]?.any (· < 0)).take 2
  let words := [0, c.bytecode.size - 1] ++ calls
  for i in words do
    refuses (again bytes {c with bytecode := c.bytecode.modify i (· + 1)} cert md) s!"code word {i}"
    count := count + 1
  -- Certified alignments: a coordinated change of the certificate and the
  -- cost row passes the solver, and the complete kernel check refuses it.
  let rows ← IO.ofExcept (costs.getObjValAs? (Array Lean.Json) "ap_changes")
  for row in rows.toList.take 1 do
    let i ← IO.ofExcept (row.getObjValAs? Nat "statement")
    let some stmt := cert.stmts[i]? | throw (IO.userError "missing alignment statement")
    let wrong : Nat := if stmt.align == 0 then 1 else 0
    let altered := costs.setObjVal! "ap_changes"
      (.arr (rows.map fun r => if r == row then row.setObjVal! "ap_change" (.num wrong) else r))
    let changed := {cert with stmts := cert.stmts.set! i {stmt with align := wrong}}
    match solve v p changed sierra metadata altered sh with
    | .error _ => pure ()
    | .ok m => refuses (again bytes c changed m) s!"coordinated alignment at {i}"
    count := count + 1
  return count

private def pairs : List (Int × Int) :=
  let lo : Int := -(2^127)
  let hi : Int := 2^127 - 1
  [(lo, hi), (hi, lo), (5, 5), (-1, -2), (0, 0), (lo, lo), (hi, hi), (lo, 1), (hi, -1), (-7, 9)]

private def operands : List Felt :=
  [0, 1, Felt.ofInt (-1), Felt.ofInt (2^127 - 1), Felt.ofInt (2^127), Felt.ofInt (-(2^127)),
    Felt.ofInt (-(2^127) - 1), Felt.ofNat' (2^251), Felt.ofNat' (2^128), 77]

private def samples : IO (List Input) := do
  let cmps ← pairs.mapM fun (a, b) => do
    let some u := decode (Felt.ofInt a) (Felt.ofInt b) | throw (IO.userError "sample range")
    pure (Input.cmp u)
  return cmps ++ operands.map Input.conv ++ [.main]

private def controls (b : Bound v p c cert md) (bytes : ByteArray) (obs : Lean.Json)
    (sierra metadata costs : Lean.Json) (sh : String) (again : Recheck) : IO ProgramRunner.Counts := do
  let status ← IO.ofExcept (obs.getObjValAs? String "status")
  let values ← IO.ofExcept (obs.getObjValAs? (List String) "values")
  require (status == "success" &&
    values == HairyCairoSpec.Source.SignedPrograms.values.map (fun x => toString x.val))
    "pinned observation"
  require (b.r.scopes == [("range_check", 5)]) "range obligations"
  let mut rejected ← artifacts (v := v) (p := p) (c := c) (cert := cert) bytes md sierra metadata costs sh again
  let d := policy p c cert
  let mut checked := 0
  for i in ← samples do
    let img := d.image c i
    let n := d.steps i
    let f := function p i
    let run := fun memory k =>
      (Automatic.machineRun p c cert md f memory k (args i) b.r).map fun _ => ()
    discard <| IO.ofExcept (run img n)
    let vs ← IO.ofExcept (Automatic.evaluate p md f (args i))
    require (vs == result i) s!"source result {checked}"
    checked := checked + 1
    for k in [n - 1, n + 1] do
      require (!(run img k).isOk) s!"wrong instruction count {k}"
      rejected := rejected + 1
    -- Every consumed range cell, and the first stack cell after the links.
    let used := match vs with
      | [rc] :: _ => rc.val - cursor
      | _ => 0
    for j in (List.range used).map (cursor + ·) do
      require (!(run (img.modify j (· + Felt.ofNat' (2^128))) n).isOk) s!"range cell {j}"
      rejected := rejected + 1
    require (!(run img.pop n).isOk) "missing final range cell"
    rejected := rejected + 1
  return ⟨checked, rejected, none⟩

private def check : ProgramRunner.Check := fun ref native vm => do
  require vm.isNone "no external trace handler for this template"
  let bound ← IO.ofExcept (bind ref.version ref.bytes ref.program ref.code ref.cert ref.md)
  let first ← controls bound ref.bytes ref.observation ref.sierra ref.metadata ref.costs ref.sh
    fun raw code cert md => (bind ref.version raw ref.program code cert md).map fun _ => ()
  let some n := native | return (first, none)
  let b ← IO.ofExcept (bindNative ref.version ref.bytes n.code n.cert n.md n.replay)
  let second ← controls b ref.bytes ref.observation n.sierra n.metadata n.costs n.sh
    fun raw code cert md => (bindNative ref.version raw code cert md n.replay).map fun _ => ()
  return (first, some second)

/-- Prove the exact source on the reference and, when supplied, placed native route. -/
def main (args : List String) : IO Unit :=
  ProgramRunner.run args "hc-test/source-signed/v1" check SignedPrograms.solve (certified := true)
