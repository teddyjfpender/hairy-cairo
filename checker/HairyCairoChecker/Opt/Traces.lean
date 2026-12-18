import HairyCairoChecker.Opt.Casm
import HairyCairoSpec.Opt.Direct

/-! Order maximal fallthrough runs. A run ends at a return or an
unconditional jump. Only a direct, untargeted, effect-free jump can be
replaced by fallthrough to a still unplaced run in the same function.
The checker derives the order from the old labels. -/

namespace HairyCairoChecker.Opt.Traces

private abbrev Code := Array (Nat × Ins)

private structure Run where
  start : Nat
  owner : Nat
  first : Nat
  last : Nat

-- An unterminated last run stays pinned to the function boundary.
-- For example an empty enum arm may end in a failing assertion.
private def partitionCode (entries : Std.HashSet Nat) (xs : Code) :
    Option (Array Run × Std.HashMap Nat Nat) := do
  let (pc,_) ← xs[0]?
  guard (entries.contains pc)
  let mut order : Array Run := #[]
  let mut starts : Std.HashMap Nat Nat := {}
  let mut first := 0
  let mut owner := pc
  for idx in [:xs.size] do
    let (q,i) ← xs[idx]?
    if entries.contains q then
      guard (idx == first)
      owner := q
    let closed := match i.body with
      | .ret | .jump .. => true
      | _ => false
    if closed || (xs[idx+1]?.map fun (p,_) => entries.contains p).getD true then
      let (start,_) ← xs[first]?
      if closed then starts := starts.insert start order.size
      order := order.push ⟨start,owner,first,idx⟩
      first := idx+1
  guard (first == xs.size)
  return (order, starts)

private def nextRun (xs : Code) (order : Array Run) (starts : Std.HashMap Nat Nat)
    (incoming entries seen : Std.HashSet Nat) (r : Run) : Option Nat := do
  guard (r.first < r.last)
  let (pc,⟨.jump (.imm k) true, false, []⟩) ← xs[r.last]? | none
  guard (!incoming.contains pc && 0 ≤ (pc : Int)+k)
  let dest := ((pc : Int)+k).toNat
  let idx ← starts[dest]?
  let target ← order[idx]?
  guard (r.owner == target.owner && !entries.contains dest && !seen.contains idx)
  return idx

/-- Use at most one visit per unit. The stack holds a preferred successor
above the remaining roots. Every removed jump appears immediately before
the relocated image of its original target. -/
def arrange (incoming entries : Std.HashSet Nat) (xs : Code) : Code × Array Nat := Id.run do
  let some (order, starts) := partitionCode entries xs | return (xs, #[])
  let mut seen : Std.HashSet Nat := {}
  let mut result := #[]
  let mut removed := #[]
  let mut pending := List.range order.size
  for _ in [:2 * order.size] do
    let idx :: rest := pending | break
    pending := rest
    if seen.contains idx then continue
    let some r := order[idx]? | return (xs, #[])
    seen := seen.insert idx
    let successor := nextRun xs order starts incoming entries seen r
    let stop := if successor.isSome then r.last else r.last+1
    for pos in [r.first:stop] do
      let some pair := xs[pos]? | return (xs, #[])
      result := result.push pair
    if let some target := successor then
      pending := target :: pending
      removed := removed.push r.start
  if seen.size != order.size then return (xs, #[])
  return (result, removed)

end HairyCairoChecker.Opt.Traces
