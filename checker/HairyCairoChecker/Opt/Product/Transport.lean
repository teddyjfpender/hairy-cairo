import HairyCairoChecker.Opt.Product.Flow

/-! # Checked transport of the product verifier's stack and range checks

The three fresh temporaries replace fifteen. An AP reference is either
above both regions, below both regions with a known adjustment of twelve,
or grounds for refusing this site. A reference through the original
range-check argument has to advance past all nine old checks. -/

namespace HairyCairoChecker.Opt.Product

open Lean (Json)
open Rewrite

/-- Local frame, point of insertion and live AP distance. -/
structure Frame where
  /-- Matched verifier. -/
  site : Site
  /-- Reserved FP cells at entry. -/
  locals : Nat
  /-- Old AP movement since the replaced sequence. -/
  movement : Distance

private def adjust (f : Frame) (c : CellR) : Except String CellR := do
  if c.reg == .fp then
    if c == f.site.rc then throw "range-check pointer escaped"
    if c.off ≥ (f.locals : Int) then throw "FP reference outside reserved locals"
    return c
  let pos := (f.movement.depth : Int) + c.off
  if pos ≥ 0 then return c
  if !f.movement.exact || pos ≥ -15 then throw "possible live verifier temporary"
  return ap (c.off + 12)

private def index (v : Site) (k : Int) : Except String Int := do
  if k < v.first + 9 then throw "range-check access overlaps old verifier"
  return k - 6

private def operand (f : Frame) (r : ResO) : Except String ResO := do
  match r with
  | .imm _ => return r
  | .cell c => return .cell (← adjust f c)
  | .dd c k =>
    if c == f.site.rc then return .dd c (← index f.site k)
    return .dd (← adjust f c) k
  | .bin mul c (.imm k) =>
    if !mul && c == f.site.rc then return .bin false c (.imm (← index f.site k))
    return .bin mul (← adjust f c) (.imm k)
  | .bin mul c (.cell x) => return .bin mul (← adjust f c) (.cell (← adjust f x))

private def hint (f : Frame) (fuel : Nat) (j : Json) : Except String Json := do
  match fuel with
  | 0 => throw "deeply nested hint"
  | n+1 =>
    if isCellObj j then return cell (← adjust f (← parseCell j))
    match j with
    | .arr vs => return .arr (← vs.mapM (hint f n))
    | .obj kv =>
      if (j.getObjVal? "register").isOk then throw "noncanonical cell in hint"
      let mut entries := []
      for (key,value) in kv.toList do entries := (key, ← hint f n value) :: entries
      return Json.mkObj entries
    | _ => return j

private def transport (f : Frame) (i : Ins) : Except String Ins := do
  let body ← match i.body with
    | .assert c r => do pure (Body.assert (← adjust f c) (← operand f r))
    | .jnz t c => do pure (Body.jnz t (← adjust f c))
    | _ => pure i.body
  return ⟨body,i.incAp,← i.hints.mapM (hint f 16)⟩

/-- Map original instruction locations to the compact layout. Calls
and branches into deleted code were excluded by the control-flow check. -/
def Site.relocate (v : Site) (pc : Nat) : Nat :=
  if pc < v.stop then pc else pc - (v.stop - v.start - words v.replacement)

private def branch (v : Site) (pc : Nat) (i : Ins) : Ins :=
  let rel := fun (k : Int) => DoI.imm ((v.relocate ((pc : Int) + k).toNat : Int) - v.relocate pc)
  let body := match i.body with
    | .jnz (.imm k) c => Body.jnz (rel k) c
    | .jump (.imm k) true => Body.jump (rel k) true
    | .call (.imm k) true => Body.call (rel k) true
    | _ => i.body
  { i with body }

/-- Rebuild the full proposed stream. All other functions are unchanged
except for control offsets that span the insertion. -/
def rebuild (d : Doc) (v : Site) (post : List (Nat × Distance)) : Except String (List Ins) := do
  let locals := match d.at? v.fn.entry with
    | some ⟨.addAp (.imm n),_,_⟩ => n.toNat
    | _ => 0
  let mut code := #[]
  for (pc,i) in d.code do
    if pc == v.start then code := code ++ v.replacement.toArray
    if v.start ≤ pc && pc < v.stop then continue
    let j ← match post.lookup pc with
      | none => pure i
      | some dist => (transport ⟨v,locals,dist⟩ i).mapError (fun e => s!"{pc}: {e}")
    code := code.push (branch v pc j)
  return code.toList

end HairyCairoChecker.Opt.Product
