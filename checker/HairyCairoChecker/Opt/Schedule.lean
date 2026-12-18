import HairyCairoChecker.Opt.Casm
import HairyCairoSpec.Opt.Schedule

/-! Fold a small AP reservation into a bounded prefix of assertions.
The original PC at the reservation survives. No other incoming control
transfer may enter the window. The source program is a checked lowering. -/

namespace HairyCairoChecker.Opt.Schedule

open Lean (Json toJson)

private def cell (d : Int) (x : CellR) : Option CellR := do
  let off := if x.reg == .ap then x.off + d else x.off
  guard (-32768 ≤ off && off < 32768)
  return {x with off}

private def arg (d : Int) : DoI → Option DoI
  | .cell x => DoI.cell <$> cell d x
  | .imm x => some (.imm x)

private def res (d : Int) : ResO → Option ResO
  | .cell x => ResO.cell <$> cell d x
  | .imm x => some (.imm x)
  | .dd x k => do
    guard (-32768 ≤ k && k < 32768)
    return .dd (← cell d x) k
  | .bin op x y => do return .bin op (← cell d x) (← arg d y)

-- Known hints use serde cell objects. Preserve all other fields and
-- their order within arrays. Reject deeper, unfamiliar encodings.
private def fields (d : Int) : Nat → Json → Option Json
  | 0, _ => none
  | k+1, j => do
    if isCellObj j then
      let c ← cell d (← (parseCell j).toOption)
      return Json.mkObj [("register", if c.reg == .ap then "AP" else "FP"), ("offset", toJson c.off)]
    match j with
    | .arr xs => return .arr (← xs.mapM (fields d k))
    | .obj pairs =>
      let items ← pairs.toArray.toList.mapM fun (key,value) => do
        return (key, ← fields d k value)
      return Json.mkObj items
    | _ => return j

private def hint (d : Int) (h : Json) : Option Json := do
  let (tag,_) ← (single h).toOption
  guard (["AllocSegment","WideMul128","DivMod","TestLessThan","TestLessThanOrEqual",
    "LinearSplit","SquareRoot","Uint256SquareRoot","Uint256DivMod","Uint512DivModByUint256"].contains tag)
  fields d 12 h

private abbrev Code := Array (Nat × Ins)

-- Stop at the first point where the original and scheduled APs agree.
-- Earlier increments are retained. Each newly set flag repays one cell.
private def window (incoming : Std.HashSet Nat) (xs : Code) (atIdx : Nat) : Option Code := do
  let (pc,⟨.addAp (.imm n), false, hs⟩) ← xs[atIdx]? | none
  guard (1 ≤ n && n ≤ 16)
  match hs with
  | [] => pure ()
  | [h] =>
    let (tag,_) ← (single h).toOption
    guard (tag == "AllocSegment" || tag == "WideMul128")
    let _ ← hint 0 h
  | _ => none
  let mut debt := n
  let mut result : Code := #[]
  for k in [:24] do
    let (q,⟨.assert dst rhs, inc, hints⟩) ← xs[atIdx+1+k]? | return ← none
    guard (!incoming.contains q)
    let rebased ← hints.mapM (hint debt)
    let h := if k == 0 then hs ++ rebased else rebased
    let i : Ins := ⟨.assert (← cell debt dst) (← res debt rhs), true, h⟩
    result := result.push (if k == 0 then pc else q, i)
    if !inc then debt := debt - 1
    if debt == 0 then return result
  none

/-- Derive the entire schedule without trusting any offsets in the witness.
Return the original reservation PCs of changed regions. -/
def pack (incoming : Std.HashSet Nat) (xs : Code) : Code × Array Nat := Id.run do
  let mut skip := 0
  let mut result := #[]
  let mut changed := #[]
  for idx in [:xs.size] do
    if idx < skip then continue
    let some item := xs[idx]? | continue
    if let some prefixCode := window incoming xs idx then
      changed := changed.push item.1
      for i in prefixCode do result := result.push i
      skip := idx + 1 + prefixCode.size
    else
      result := result.push item
  return (result,changed)

end HairyCairoChecker.Opt.Schedule
