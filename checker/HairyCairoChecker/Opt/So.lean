import HairyCairoChecker.Opt.O2

/-! # `hc-check casm-so`: checking an `hc-cert/casm-superopt/v0` certificate

The rules `superopt` and `compact` (hs/hc-opt) rewrite CASM that an earlier pass produced (in practice O2's
output): it threads jumps on known constants, duplicates short tails over a `jmp`, deletes pushes
nothing reads and rematerialises constant or copied cells as immediates or their sources. It
writes a certificate naming every function it changed with a cut point in the old and the new
code (the loop body: the target of the function's back edge) and, optionally, a state map.

This rule checks that certificate by translation validation, with the machinery `casm-o2`
uses (`Opt/Exec.lean` lifts, `Opt/Sim.lean` `checkLoop`):

1. every function the certificate does not name is word for word the old one after relocation
   (`normFn`, as OBL-O2-RELOC);
2. each named function is lifted, old and new, at its cut (`liftLoop`);
3. the state map `R.alpha` sends every header cell the new body reads to its old value: the same
   cell (identity) unless the witness's `map` gives a linear form `Σ coef · [ap + q] + const`
   over old header cells; `R.inv` is empty;
4. coverage as in `casm-o2`: the new body reads only mapped cells, and every old path to the cut
   lists every old cell the map or the old body needs;
5. `checkLoop` must accept, so `checkLoop_sound` gives `LoopProg.Equiv` of the two models.

`checkLoop_sound` holds for every event-free map, so nothing about how the rules chose its
rewrites is trusted; the lift is (LIFT-1..7, docs/spec/04-certificates.o2-addendum.md O2C.5).
`LoopProg.Equiv` is equality of runs, so a `casm-so` acceptance composes with a `casm-o2`
acceptance of the step before it.
-/

namespace HairyCairoChecker.Opt

open Lean (Json)
open HairyCairoSpec HairyCairoSpec.Opt

/-- A witness map entry's value: `Σ coef · var q + const` over old header cells. -/
def soMapVal (e : Json) : Except String Poly := do
  let terms ← (← e.getObjValAs? (Array Json) "terms").toList.mapM fun t => do
    match ← t.getArr? with
    | #[a, b] => pure (← a.getInt?, ← b.getInt?)
    | _ => throw "map term: [coef, cell] expected"
  let c ← e.getObjValAs? Int "const"
  pure (terms.foldl (fun p (a, q) => Poly.add p (Poly.scale (felt a) (Poly.atom (.var q))))
    (Poly.const (felt c)))

/-- Checks one function the superoptimiser rewrote. -/
def checkOneSo (oldDoc newDoc : Doc) (name : String) (w : Json) : Except String String := do
  let some fo := oldDoc.fnNamed? name | throw s!"{name}: not in the old program"
  let some fn := newDoc.fnNamed? name | throw s!"{name}: not in the new program"
  unless fo.params == fn.params && fo.returns == fn.returns do
    throw s!"{name}: parameter or return cells differ"
  let cutOld ← w.getObjValAs? Nat "cut_old"
  let cutNew ← w.getObjValAs? Nat "cut_new"
  let lo ← (liftLoop oldDoc fo cutOld).mapError (s!"{name} (old): " ++ ·)
  let ln ← (liftLoop newDoc fn cutNew).mapError (s!"{name} (new): " ++ ·)
  let entries := ((w.getObjValAs? (Array Json) "map").toOption.getD #[]).toList
  let overrides ← entries.mapM fun e => do pure (← e.getObjValAs? Int "new", ← soMapVal e)
  -- every header cell the new program reads, at the cut and in its entry's `next` leaf
  let newVars := (treeVars [] ln.prog.body ++ overrides.map (·.1)).eraseDups
  let alpha : List (Int × Poly) := newVars.map fun q =>
    (q, (overrides.lookup q).getD (Poly.atom (.var q)))
  let R : Rel := { alpha, inv := [] }
  let dom := alpha.map (·.1)
  let oldNeed := closeVars lo.prog.body (alpha.flatMap fun t => polyVars t.2)
  let po : LoopProg := { entry := Tree.restrict oldNeed lo.prog.entry, body := Tree.restrict oldNeed lo.prog.body }
  let pn : LoopProg := { entry := Tree.restrict dom ln.prog.entry, body := Tree.restrict dom ln.prog.body }
  unless Tree.covers oldNeed po.entry && Tree.covers oldNeed po.body do
    throw s!"{name}: an old path reaches the cut without one of the cells {oldNeed}"
  unless Tree.covers dom pn.entry && Tree.covers dom pn.body do
    throw s!"{name}: a new path reaches the cut without one of the cells {dom}"
  unless checkLoop po pn R do
    throw s!"{name}: the new code does not simulate the old one \
      (checkLoop rejects: {checkOneLoop.explain po pn R})"
  pure s!"{name}: equivalent (checkLoop_sound; {Tree.leaves lo.prog.body}/{Tree.leaves ln.prog.body} \
    body paths, {overrides.length} remapped header cell(s))"

/-- The `casm-so` verdict. -/
def checkSo (oldJ newJ certJ : Json) : Except String String := do
  let fmt ← certJ.getObjValAs? String "format"
  unless fmt == "hc-cert/casm-superopt/v0" do throw s!"format {fmt}, expected hc-cert/casm-superopt/v0"
  let oldDoc ← parseDoc oldJ
  let newDoc ← parseDoc newJ
  sameFunctions oldDoc newDoc
  let fns ← (← certJ.getObjValAs? (Array Json) "functions").toList.mapM fun f => do
    pure (← f.getObjValAs? String "function", f)
  let rewritten := fns.map (·.1)
  unless rewritten.eraseDups == rewritten do throw "duplicate rewritten function"
  unless rewritten.eraseDups.length == rewritten.length do throw "a function is listed twice"
  for f in oldDoc.fns do
    unless rewritten.contains f.name do
      let some g := newDoc.fnNamed? f.name | throw s!"{f.name}: missing"
      unless f.params == g.params && f.returns == g.returns do throw s!"{f.name}: signature differs"
      unless (← normFn oldDoc f) == (← normFn newDoc g) do
        throw s!"{f.name}: not listed as rewritten, but its code differs"
  let mut lines : List String := []
  for (name, w) in fns do
    lines := lines ++ [← checkOneSo oldDoc newDoc name w]
  let head : String := s!"accepted: casm-so, {fns.length} rewritten function(s) checked, \
    {oldDoc.fns.length - fns.length} function(s) word for word; the lift (Opt/Exec.lean, \
    LIFT-1..7) is trusted"
  pure (head ++ String.join (lines.map ("\n  " ++ ·)))

end HairyCairoChecker.Opt
