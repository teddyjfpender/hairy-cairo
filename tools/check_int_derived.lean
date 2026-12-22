import HairyCairoChecker.Source.IntDerived
import ProgramRunner

/-! # Integer-core programs from the generic laws on both metered translations

The proof is `IntDerived.validate`, for whichever program is supplied: no
source text, width or statement index is fixed here. This driver replays
concrete images of edge inputs of every declaration and checks that changed
sources, profiles, entry tables, code words, range cells and instruction
counts are refused. The solver reads certified alignments, so the report lists
every aligned row and `check_automatic_coverage.py` checks that the installed
checker refuses the coordinated change at each of them.
-/

open HairyCairoSpec HairyCairoSpec.Source HairyCairoChecker HairyCairoChecker.V1
open HairyCairoChecker.Source HairyCairoChecker.Source.IntDerived

variable {v : Upstream} {src : ByteArray} {p : V1.Sierra} {c : V1.Casm} {cert : Cert} {md : Meta}

private abbrev Recheck := ByteArray → V1.Casm → Cert → Meta → Except String Unit

private def require (ok : Bool) (msg : String) : IO Unit := do
  unless ok do throw (IO.userError msg)

private def refuses (out : Except String Unit) (reason : String) : IO Unit := do
  match out with
  | .ok _ => throw (IO.userError s!"accepted changed {reason}")
  | .error _ => pure ()

/-- Text edits that change the meaning. Those absent from the source are skipped. -/
private def edits : List (String × String) :=
  [("if a < b", "if b < a"), ("a == b", "a != b"), ("{ 1 } else", "{ 2 } else"),
   ("overflowing_sub(b)", "overflowing_add(b)"), ("overflowing_add(b)", "wrapping_add(b)"),
   ("a: i128, b: i128", "a: i128, b: i64"), ("a: i128, b: i128", "a: i64, b: i64"),
   ("Option<i128>", "Option<i64>"), ("None => 77", "None => 78"), ("cmp(5, 5)", "cmp(5, 6)"),
   ("Option<i16>", "Option<i32>"), ("{ r += 10; }", "{ r += 11; }"), ("let mut r", "let r"),
   ("wide_mul(b)", "overflowing_add(b)")]

private def artifacts (bytes : ByteArray) (md : Meta) (again : Recheck) : IO Nat := do
  discard <| IO.ofExcept (again bytes c cert md)
  let mut count := 0
  let some text := String.fromUTF8? bytes | throw (IO.userError "source encoding")
  let changed := edits.filterMap fun (old, new) =>
    let t := text.replace old new
    if t == text then none else some t.toUTF8
  require (5 ≤ changed.length) "too few source edits apply"
  for raw in [bytes.push 0, bytes ++ "fn extra() -> felt252 { 0 }".toUTF8] ++ changed do
    refuses (again raw c cert md) "source bytes"
    count := count + 1
  let other := if v == .cairo219 then Upstream.cairo222 else Upstream.cairo219
  let switched := if c.upstream.isSome then none else some v
  for (code, receipt) in [({c with upstream := switched}, cert), ({c with upstream := some other}, cert),
      (c, {cert with upstream := other})] do
    refuses (again bytes code receipt md) "artifact profile"
    count := count + 1
  let es := cert.entries
  let last := es.length - 1
  for wrong in [es.drop 1, es.set last ((es[last]?.join).map (· + 2))] do
    refuses (again bytes c {cert with entries := wrong} md) "entry points"
    count := count + 1
  -- The first and last words and the first two relative call targets. Each
  -- change replays the complete kernel check in the interpreter.
  let calls := ((List.range c.bytecode.size).filter fun i => c.bytecode[i]?.any (· < 0)).take 2
  for i in [0, c.bytecode.size - 1] ++ calls do
    refuses (again bytes {c with bytecode := c.bytecode.modify i (· + 1)} cert md) s!"code word {i}"
    count := count + 1
  return count

/-- Edge values of a parameter type, ten per type. -/
private def edges : Core.Int.Ty → List Core.Int.Val
  | .int w => [w.lo, w.hi - 1, 5, -1, 0, w.lo, w.hi - 1, w.lo, w.hi - 1, -7].map (.int w)
  | _ => [0, 1, Felt.ofInt (-1), Felt.ofInt (2^127 - 1), Felt.ofInt (2^127), Felt.ofInt (-(2^127)),
      Felt.ofInt (-(2^127) - 1), Felt.ofNat' (2^251), Felt.ofNat' (2^128), 77].map .felt

/-- Second operands paired with `edges` by position. -/
private def partners : Core.Int.Ty → List Core.Int.Val
  | .int w => [w.hi - 1, w.lo, 5, -2, 0, w.lo, w.hi - 1, 1, -1, 9].map (.int w)
  | t => (edges t).reverse

/-- Conversions asked on some path of a declaration: width and parameter. -/
private def casts (ps : List IntPaths.Path) : List (SignedOps.Width × Nat) :=
  (ps.flatMap fun q => q.state.known.filterMap fun r => match r.1 with
    | .cast w i => some (w, i)
    | _ => none).eraseDups

/-- Both sides of both endpoints of every conversion, with zero elsewhere. -/
private def endpoints (d : I) (ps : List IntPaths.Path) : List (List Core.Int.Val) :=
  (casts ps).flatMap fun (w, i) =>
    [-(w.half : Int) - 1, -(w.half : Int), w.half - 1, w.half].map fun n =>
      d.zeros.set i (.felt (Felt.ofInt n))

private def inputs (ts : List Core.Int.Ty) : List (List Core.Int.Val) :=
  if ts.isEmpty then [[]] else (List.range 10).map fun k =>
    ts.zipIdx.map fun (t, j) => ((if j % 2 == 0 then edges t else partners t)[k]?).getD (.felt 0)

private def samples (b : Bound v src p c cert md) : IO (List (Core.Int.Input src)) := do
  let mut out := []
  for (d, j) in b.decls.zipIdx do
    let extra := match classify d.2 with
      | some (.paths _ _ ps) => endpoints d.2 ps
      | _ => []
    for xs in inputs d.2.params ++ extra do
      if h : Core.Int.InputValid src j xs then out := ⟨j, xs, h⟩ :: out
      else throw (IO.userError s!"sample of declaration {j}")
  return out.reverse

private def controls (b : Bound v src p c cert md) (obs : Lean.Json) (again : Recheck) :
    IO ProgramRunner.Counts := do
  let status ← IO.ofExcept (obs.getObjValAs? String "status")
  let values ← IO.ofExcept (obs.getObjValAs? (List String) "values")
  let main := b.decls.length - 1
  let some (value, _) := Core.Int.run src main [] | throw (IO.userError "closed main")
  require (status == "success" && values == value.cells.map (fun x => toString x.val)) "pinned observation"
  let sites := required src p
  require (b.r.uses == sites && !sites.isEmpty &&
    b.r.scopes == [("range_check", sites.length)]) "range obligations"
  let mut rejected ← artifacts (v := v) (c := c) (cert := cert) src md again
  let d := policy src p c cert
  let mut checked := 0
  for i in ← samples b do
    let img := d.image c i
    let n := d.steps i
    let f := function p i
    let args := Core.Int.args src i
    let run := fun memory k =>
      (Automatic.machineRun p c cert md f memory k args b.r).map fun _ => ()
    discard <| IO.ofExcept (run img n)
    let vs ← IO.ofExcept (Automatic.evaluate p md f args)
    require (vs == Core.Int.result src i) s!"source result {checked}"
    checked := checked + 1
    for k in [n - 1, n + 1] do
      require (!(run img k).isOk) s!"wrong instruction count {k}"
      rejected := rejected + 1
    let used := match vs with
      | [rc] :: _ => rc.val - Core.Int.cursor
      | _ => 0
    -- Every consumed range cell, then the last cell of the image.
    for j in (List.range used).map (Core.Int.cursor + ·) do
      require (!(run (img.modify j (· + Felt.ofNat' (2^128))) n).isOk) s!"range cell {j}"
      rejected := rejected + 1
    require (!(run img.pop n).isOk) "missing final range cell"
    rejected := rejected + 1
  return ⟨checked, rejected, none⟩

private def check : ProgramRunner.Check := fun ref native vm => do
  require vm.isNone "no external trace handler for this template"
  let bound ← IO.ofExcept (bind ref.version ref.bytes ref.program ref.code ref.cert ref.md)
  let first ← controls bound ref.observation
    fun raw code cert md => (bind ref.version raw ref.program code cert md).map fun _ => ()
  let some n := native | return (first, none)
  let b ← IO.ofExcept (bindNative ref.version ref.bytes n.code n.cert n.md n.replay)
  let second ← controls b ref.observation
    fun raw code cert md => (bindNative ref.version raw code cert md n.replay).map fun _ => ()
  return (first, some second)

/-- Prove the exact source on the reference and, when supplied, placed native route. -/
def main (args : List String) : IO Unit :=
  ProgramRunner.run args "hc-test/source-int-core/v1" check ProgramProof.certified (certified := true)
