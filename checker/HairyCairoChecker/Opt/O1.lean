import HairyCairoChecker.Opt.O2

/-! # `hc-check o1-loop`: checking O1-LOOP through upstream's lowering

O1-LOOP (hc-opt, `docs/spec/07-optimiser.addendum.md`) turns a self tail call in Sierra into a
backward jump. This rule checks it at the CASM level, on what actually runs: upstream's CASM for
the original Sierra (`base`, where the loop is a tail-recursive function) against upstream's CASM
for O1's Sierra (`o1`, where it is a loop). So it covers *O1-LOOP composed with upstream's
Sierra→CASM*, unmetered (`o2-run casm`), not the Sierra→Sierra step on its own.

For every function of `o1` with a backward `jmp` inside it (the loop, header `H` = its target):

1. the `base` function of the same name is lifted with each call as one iteration
   (`liftRec`: a self call followed only by copies of its return values is the next
   iteration, its arguments the new state), the `o1` function is lifted cut at `H`;
2. the state map is read off the O1 entry: each header cell the O1 loop reads holds, at the first
   arrival at `H`, a value over the arguments, which over the base function's argument cells is
   the map; base arguments every self call passes through unchanged are invariants (the O1 loop
   reads them from `fp`);
3. `checkLoop` must accept: `checkLoop_sound` gives `LoopProg.Equiv` of the two models.

Every other function must be word for word upstream's. O1-RANGE's removed range checks are
**not** checked: a function where they differ is rejected (its events differ). Run hc-opt with
`--range off` for programs this rule should accept.
-/

namespace HairyCairoChecker.Opt

open Lean (Json)
open HairyCairoSpec HairyCairoSpec.Opt

/-- Replaces every `arg c` by `var c` (an O1 header value over the base function's arguments). -/
def argToVar : Atom → Poly
  | .arg c => Poly.atom (.var c)
  | a => Poly.atom a

/-- Backward relative jumps inside a function: their targets. -/
def backJumps (d : Doc) (f : Fn) : List Nat :=
  let (lo, hi) := d.range f
  d.code.toList.filterMap fun (pc, i) =>
    match i.body with
    | .jump (.imm k) true =>
      let t := pc + k
      if lo ≤ pc && pc < hi && k < 0 && (lo : Int) ≤ t then some t.toNat else none
    | _ => none

/-- Checks one O1 loop function against its tail-recursive original. -/
def checkOneO1 (baseDoc o1Doc : Doc) (f : Fn) (h : Nat) : Except String String := do
  let some fb := baseDoc.fnNamed? f.name | throw s!"{f.name}: not in the base program"
  unless fb.params == f.params && fb.returns == f.returns do
    throw s!"{f.name}: parameter or return cells differ"
  let pb ← (liftRec baseDoc fb).mapError (s!"{f.name} (base): " ++ ·)
  let ln ← (liftLoop o1Doc f h).mapError (s!"{f.name} (o1): " ++ ·)
  let entryNext ← match Tree.nexts ln.prog.entry with
    | [cells] => pure cells
    | _ => throw s!"{f.name}: the O1 entry does not reach the header on exactly one path"
  let needN := closeVars ln.prog.body []
  let alpha ← needN.mapM fun q => do
    match entryNext.lookup q with
    | some p => pure (q, Poly.subst argToVar p)
    | none => throw s!"{f.name}: the O1 loop reads [ap + {q}] at the header, which its entry does not write"
  -- base arguments every self call passes through unchanged
  let argCells := (List.range f.params).map fun (i : Nat) => (-(2 + (f.params : Int)) + i)
  let inv := (argCells.filter fun c => (Tree.nexts pb.body).all fun cells =>
      match cells.lookup c with
      | some p => eqP p (Poly.atom (.var c))
      | none => false).map fun c => (c, Poly.atom (.arg c))
  let R : Rel := { alpha, inv }
  let oldNeed := closeVars pb.body (alpha.flatMap (fun t => polyVars t.2) ++ inv.map (·.1))
  let po : LoopProg := { entry := Tree.restrict oldNeed pb.entry, body := Tree.restrict oldNeed pb.body }
  let pn : LoopProg := { entry := Tree.restrict needN ln.prog.entry, body := Tree.restrict needN ln.prog.body }
  unless Tree.covers oldNeed po.entry && Tree.covers oldNeed po.body do
    throw s!"{f.name}: a base path makes a self call without one of the cells {oldNeed}"
  unless checkLoop po pn R do
    throw s!"{f.name}: the O1 loop does not simulate the tail-recursive function \
      (checkLoop rejects: {checkOneLoop.explain po pn R})"
  pure s!"{f.name}: equivalent to the tail-recursive original (checkLoop_sound; \
    {Tree.leaves pb.body}/{Tree.leaves ln.prog.body} paths, {inv.length} invariant argument(s))"

/-- The `o1-loop` verdict. -/
def checkO1 (baseJ o1J : Json) : Except String String := do
  let baseDoc ← parseDoc baseJ
  let o1Doc ← parseDoc o1J
  unless baseDoc.fns.map (·.name) == o1Doc.fns.map (·.name) do throw "the function lists differ"
  let mut lines : List String := []
  let mut loops := 0
  for f in o1Doc.fns do
    match (backJumps o1Doc f).eraseDups with
    | [] =>
      let some g := baseDoc.fnNamed? f.name | throw s!"{f.name}: missing"
      unless (← normFn baseDoc g) == (← normFn o1Doc f) do
        throw s!"{f.name}: has no loop, but its code differs from upstream's (O1-RANGE is not checked)"
    | [h] =>
      lines := lines ++ [← checkOneO1 baseDoc o1Doc f h]
      loops := loops + 1
    | hs => throw s!"{f.name}: {hs.length} loop headers"
  let head : String := s!"accepted: o1-loop, {loops} loop function(s) checked against their \
    tail-recursive originals, {o1Doc.fns.length - loops} function(s) word for word; the lift \
    (Opt/Exec.lean) is trusted"
  pure (head ++ String.join (lines.map ("\n  " ++ ·)))

end HairyCairoChecker.Opt
