import HairyCairoChecker.Opt.Exec
import HairyCairoChecker.Opt.Sim

/-! # `hc-check casm-o2`: checking an `hc-cert/casm-o2/v0` certificate

Inputs: upstream's CASM (`o2-run casm`), the O2 CASM (`hc-opt make o2`) and the certificate it
wrote (docs/spec/04-certificates.o2-addendum.md). For every loop the certificate says O2
rewrote:

1. the cut point is the old loop body (the header test's `jnz` target `B`) and its new pc
   (`pc_map`); both functions are lifted to `LoopProg`s (`Opt/Exec.lean`);
2. the witness gives the state map (`stateMap`): its `frame` entries (O2-FRAME locations and
   invariants, O2-CONST folded constants), `induction_variable` (O2-IV) and its `affine` part
   (O2-AFFINE); O2-ROTATE needs no map, because both programs are cut at the body;
3. `checkLoop` must accept, so `checkLoop_sound` gives `LoopProg.Equiv` of the two models;
4. coverage (trusted side of the lift): every `next` leaf of the old program lists every state
   cell either model reads, and the new body reads only cells the map defines.

Every function the certificate does not name as rewritten must be word for word upstream's,
with relative jumps landing on the same function-relative pc and calls on the same-named
function (OBL-O2-RELOC).

Nothing here reads the witness's other fields (`deleted_pushes` except to place the header test,
`tail`, `prologue`): the check does not depend on how O2 found its plan.
-/

namespace HairyCairoChecker.Opt

open Lean (Json)
open HairyCairoSpec HairyCairoSpec.Opt

/-- `"<tag>:<int>"`. -/
def tagged (s tag : String) : Option Int :=
  if s.startsWith (tag ++ ":") then (s.drop (tag.length + 1)).toString.toInt? else none

/-- The value an old location holds: `fp:c` (an argument, or an old prologue cell), `ap:o` (a
header cell, as a state variable at the cut point). -/
def oldLocVal (oldFp : List (Int × Poly)) (tBo : Int) (s : String) : Except String Poly :=
  match tagged s "fp", tagged s "ap" with
  | some c, _ =>
    if c < 0 then pure (Poly.atom (.arg c))
    else match oldFp.lookup c with
      | some p => pure p
      | none => throw s!"old location {s} is not a cell of the entry"
  | _, some o => pure (Poly.atom (.var (o - tBo)))
  | _, _ => throw s!"location {s}"

/-- The value of a new fp location: an argument or a new prologue cell (an fp home). -/
def newFpVal (newFp : List (Int × Poly)) (c : Int) : Except String Poly :=
  if c < 0 then pure (Poly.atom (.arg c))
  else match newFp.lookup c with
    | some p => pure p
    | none => throw s!"new fp home {c} is not a cell of the entry"

/-- What the checker found for one loop. -/
structure LoopVerdict where
  /-- The function. -/
  name : String
  /-- Rules the witness used. -/
  rules : List String
  /-- Leaves of the old and new body trees. -/
  leaves : Nat × Nat

/-- Builds the state map from the witness, with `tBo` / `tBn` the header test's pushes in the
old and new program. -/
def stateMap (w : Json) (oldDoc : Doc) (oldFp newFp : List (Int × Poly)) :
    Except String (Rel × List String) := do
  let ht ← (← w.getObjValAs? (Array Nat) "header_test").toList.mapM pure
  let deleted ← (← w.getObjValAs? (Array Json) "deleted_pushes").toList.mapM fun d => d.getObjValAs? Nat "pc"
  -- header-test pushes in the old program, and which survive
  let mut tBo : Int := 0
  let mut tNewHdr : Int := 0
  let mut hdrAlpha : List (Int × Int) := []   -- (new offset rel H', old offset rel H)
  for pc in ht do
    let some i := oldDoc.at? pc | throw s!"no header-test instruction at {pc}"
    if i.incAp then
      unless deleted.contains pc do
        hdrAlpha := hdrAlpha ++ [(tNewHdr, tBo)]
        tNewHdr := tNewHdr + 1
      tBo := tBo + 1
  let tBn := tNewHdr
  let iv := (w.getObjVal? "induction_variable").toOption.filter (· != Json.null)
  let ivSlot : Option Int := iv.bind fun v => (v.getObjValAs? Int "slot").toOption
  let aff := iv.bind fun v => (v.getObjVal? "affine").toOption.filter (· != Json.null)
  let affSlot : Option Int := aff.bind fun a => (a.getObjValAs? Int "slot").toOption
  let mut alpha : List (Int × Poly) := hdrAlpha.map fun (q, t) => (q - tBn, Poly.atom (.var (t - tBo)))
  let mut inv : List (Int × Poly) := []
  let mut rules : List String := []
  let mut frames := 0
  for e in (← w.getObjValAs? (Array Json) "frame").toList do
    let o ← e.getObjValAs? Int "old"
    let nw ← e.getObjValAs? String "new"
    let oldCell : Poly := Poly.atom (.var (o - tBo))
    if let some q := tagged nw "frame" then
      frames := frames + 1
      let mut v := oldCell
      if ivSlot == some o then
        let some ivj := iv | throw "induction variable"
        let sign ← ivj.getObjValAs? Int "sign"
        unless sign == 1 || sign == -1 do throw s!"induction-variable sign {sign}"
        let e ← oldLocVal oldFp tBo (← ivj.getObjValAs? String "invariant")
        v := Poly.scale (felt sign) (Poly.sub oldCell e)
        rules := rules ++ [s!"O2-IV (slot {o}, sign {sign})"]
      if affSlot == some o then
        let some a := aff | throw "affine"
        let some k := tagged (← a.getObjValAs? String "c_home") "fp" | throw "affine c_home"
        v := Poly.add oldCell (← newFpVal newFp k)
        rules := rules ++ [s!"O2-AFFINE (slot {o}, c in fp:{k})"]
      alpha := alpha ++ [(q - tBn, v)]
    else if let some c := tagged nw "invariant:fp" then
      inv := inv ++ [(o - tBo, ← newFpVal newFp c)]
      rules := rules ++ [s!"O2-FRAME invariant (header {o} in fp:{c})"]
    else if let some v := tagged nw "invariant:imm" then
      inv := inv ++ [(o - tBo, Poly.const (felt v))]
      rules := rules ++ [s!"O2-CONST invariant (header {o} = {v})"]
    else throw s!"frame entry {nw}"
  let consts := (← w.getObjValAs? (Array Json) "deleted_pushes").toList.filter fun d =>
    match d.getObjValAs? String "replaced_by" with
    | .ok s => s.startsWith "imm:" || s.startsWith "home:"
    | .error _ => false
  rules := [s!"O2-FRAME ({frames} carried cells, {deleted.length - consts.length} copies deleted)"] ++
    (if consts.isEmpty then [] else [s!"O2-CONST ({consts.length} constants folded or hoisted)"]) ++
    rules ++ (if (w.getObjValAs? Bool "rotated").toOption == some true then ["O2-ROTATE"] else [])
  pure ({ alpha, inv }, rules)

/-- Checks one rewritten loop function. -/
def checkOneLoop (oldDoc newDoc : Doc) (pcMap : List (Nat × Nat)) (name : String) (w : Json) :
    Except String LoopVerdict := do
  let some fo := oldDoc.fnNamed? name | throw s!"{name}: not in the old program"
  let some fn := newDoc.fnNamed? name | throw s!"{name}: not in the new program"
  unless fo.params == fn.params && fo.returns == fn.returns do
    throw s!"{name}: parameter or return cells differ"
  let ht ← (← w.getObjValAs? (Array Nat) "header_test").toList.mapM pure
  let some jnzPc := ht.getLast? | throw s!"{name}: empty header test"
  let cutOld ← match (oldDoc.at? jnzPc).map (·.body) with
    | some (Body.jnz (DoI.imm k) _) => pure ((jnzPc + k).toNat)
    | _ => throw s!"{name}: the header test does not end in jnz"
  -- a deleted instruction's label falls to the next kept one (the relocation of O2)
  let later := pcMap.filter fun (o, _) => o ≥ cutOld && o < (oldDoc.range fo).2
  let some (_, cutNew) := later.foldl (fun acc (o, n) => match acc with
      | some (o', _) => if o < o' then some (o, n) else acc
      | none => some (o, n)) none
    | throw s!"{name}: the loop body {cutOld} has no new pc"
  let lo ← (liftLoop oldDoc fo cutOld).mapError (s!"{name} (old): " ++ ·)
  let ln ← (liftLoop newDoc fn cutNew).mapError (s!"{name} (new): " ++ ·)
  let (R, rules) ← (stateMap w oldDoc lo.fpVals ln.fpVals).mapError (s!"{name}: witness: " ++ ·)
  -- coverage: the cells each model reads must be the cells it is given
  let dom := R.alpha.map (·.1)
  let newVars := (treeVars dom ln.prog.body).eraseDups
  for q in newVars do
    unless dom.contains q do throw s!"{name}: the new loop reads [ap + {q}] at the cut, which the witness does not map"
  let oldNeed := closeVars lo.prog.body (R.alpha.flatMap (fun t => polyVars t.2) ++
    R.inv.map (·.1) ++ R.inv.flatMap (fun t => polyVars t.2))
  let po : LoopProg := { entry := Tree.restrict oldNeed lo.prog.entry, body := Tree.restrict oldNeed lo.prog.body }
  let pn : LoopProg := { entry := Tree.restrict dom ln.prog.entry, body := Tree.restrict dom ln.prog.body }
  unless Tree.covers oldNeed po.entry && Tree.covers oldNeed po.body do
    throw s!"{name}: an old path reaches the cut without one of the cells {oldNeed}"
  unless checkLoop po pn R do
    throw s!"{name}: the new loop does not simulate the old one under the witness's state map \
      (checkLoop rejects: {explain po pn R})"
  pure { name, rules, leaves := (Tree.leaves lo.prog.body, Tree.leaves ln.prog.body) }
where
  /-- Which part of `checkLoop` failed, for the message. -/
  explain (po pn : LoopProg) (R : Rel) : String :=
    if !(R.alpha.all (fun t => Poly.noEv t.2) && R.inv.all (fun t => Poly.noEv t.2)) then
      "the state map uses external values"
    else if !(treeSim R po.entry pn.entry) then s!"entry segment: {firstDiff R po.entry pn.entry}"
    else s!"loop body: {firstDiff R (Tree.subst (fInv R.inv) po.body) (Tree.subst (fAlpha R) pn.body)}"
  /-- The first leaf or branch where two trees differ. -/
  firstDiff (R : Rel) : Tree → Tree → String
    | .leaf cso evo oo, .leaf csn evn on =>
      if !(csIn cso csn && csIn csn cso) then "assertions differ"
      else if !(evSim evo evn) then "events (calls, hints, memory reads) differ"
      else match oo, on with
        | .exit vo, .exit vn =>
          s!"returned values differ: old {vo.map showPoly}, new {vn.map showPoly}"
        | .next co, .next cn =>
          let bad := R.alpha.filter fun t => match cn.lookup t.1 with
            | some p => !(eqP p (Poly.subst (fCells co) t.2))
            | none => true
          let badI := R.inv.filter fun t => match co.lookup t.1 with
            | some p => !(eqP p (Poly.subst (fCells co) t.2))
            | none => true
          match bad, badI with
          | (q, a) :: _, _ =>
            s!"next state: new [ap + {q}] is {(cn.lookup q).map showPoly}, the map requires \
              {showPoly (Poly.subst (fCells co) a)}"
          | [], (k, v) :: _ =>
            s!"next state: old invariant [ap + {k}] is {(co.lookup k).map showPoly}, \
              expected {showPoly (Poly.subst (fCells co) v)}"
          | [], [] => "next state lists unmapped cells"
        | _, _ => "one returns where the other loops"
    | .branch co nzo zo, .branch cn nzn zn =>
      if !(eqPM co cn) then s!"branch conditions differ: old {showPoly co}, new {showPoly cn}"
      else if !(treeSim R nzo nzn) then firstDiff R nzo nzn else firstDiff R zo zn
    | _, _ => "the paths branch differently"

/-- Words of a function, with relative targets made function-relative or named. -/
def normFn (d : Doc) (f : Fn) : Except String (List String) := do
  let (lo, hi) := d.range f
  let mut out : List String := []
  for (pc, i) in d.code.toList do
    if lo ≤ pc && pc < hi then
      let hints := (i.hints.map (·.compress)).toString
      let tgt : Int → Except String String := fun k => do
        let t := (pc + k).toNat
        if lo ≤ t && t < hi then pure s!"local {t - lo}"
        else match d.fnAt? t with
          | some g => pure s!"fn {g.name}"
          | none => throw s!"{f.name}: relative target {t} is neither local nor a function entry"
      let b ← match i.body with
        | .jump (.imm k) true => pure s!"jmp {← tgt k}"
        | .jnz (.imm k) c => pure s!"jnz {← tgt k} {repr c}"
        | .call (.imm k) true => pure s!"call {← tgt k}"
        | .jump _ _ | .call _ _ | .jnz _ _ => throw s!"{f.name}: absolute or indirect control flow"
        | b => pure (toString (repr b))
      out := out ++ [s!"{b} {i.incAp} {hints}"]
  pure out

/-- The `casm-o2` verdict. -/
def checkO2 (oldJ newJ certJ : Json) : Except String String := do
  let fmt ← certJ.getObjValAs? String "format"
  unless fmt == "hc-cert/casm-o2/v0" do throw s!"format {fmt}, expected hc-cert/casm-o2/v0"
  let oldDoc ← parseDoc oldJ
  let newDoc ← parseDoc newJ
  sameFunctions oldDoc newDoc
  let pcMap ← (← certJ.getObjValAs? (Array Json) "pc_map").toList.mapM fun p => do
    match ← p.getArr? with
    | #[a, b] => pure (← a.getNat?, ← b.getNat?)
    | _ => throw "pc_map entry"
  let loops ← (← certJ.getObjValAs? (Array Json) "loops").toList.filterMapM fun l => do
    if (← l.getObjValAs? Bool "applied") then
      pure (some (← l.getObjValAs? String "function", ← l.getObjVal? "witness"))
    else pure none
  let rewritten := loops.map (·.1)
  unless rewritten.eraseDups == rewritten do throw "duplicate rewritten function"
  -- OBL-O2-RELOC: every other function word for word
  for f in oldDoc.fns do
    unless rewritten.contains f.name do
      let some g := newDoc.fnNamed? f.name | throw s!"{f.name}: missing"
      unless f.params == g.params && f.returns == g.returns do throw s!"{f.name}: signature differs"
      unless (← normFn oldDoc f) == (← normFn newDoc g) do
        throw s!"{f.name}: not rewritten, but its code differs (OBL-O2-RELOC)"
  let mut lines : List String := []
  for (name, w) in loops do
    let v ← checkOneLoop oldDoc newDoc pcMap name w
    lines := lines ++ [s!"{v.name}: equivalent (checkLoop_sound; {v.leaves.1}/{v.leaves.2} body paths; \
      rules: {", ".intercalate v.rules})"]
  let untouched := oldDoc.fns.length - rewritten.length
  let head : String := s!"accepted: casm-o2, {rewritten.length} rewritten loop function(s) checked, \
    {untouched} function(s) word for word; the lift (Opt/Exec.lean, LIFT-1..6) is trusted"
  pure (head ++ String.join (lines.map ("\n  " ++ ·)))

end HairyCairoChecker.Opt
