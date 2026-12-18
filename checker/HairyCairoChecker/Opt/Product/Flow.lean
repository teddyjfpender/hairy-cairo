import HairyCairoChecker.Opt.Product.Window

/-! # Liveness boundary for the shorter product check

Allow forward control flow within the edited function. At a join, either every
incoming path has executed the product or none has. On a path after the product,
keep the distance to its original output stack. An unknown callee or unequal
distances retain only a lower bound, sufficient to prove that an access does
not reach back across the rewritten region. -/

namespace HairyCairoChecker.Opt.Product

/-- Old AP distance since the end of the verifier. -/
structure Distance where
  /-- Guaranteed number of new cells above the old verifier temporaries. -/
  depth : Nat
  /-- Whether depth is exact. -/
  exact : Bool

private abbrev Mark := Option Distance

private def combine (x y : Mark) : Except String Mark :=
  match x,y with
  | none,none => pure none
  | some a,some b => pure (some ⟨min a.depth b.depth, a.exact && b.exact && a.depth == b.depth⟩)
  | _,_ => throw "join straddles the product"

-- Lower bound on the cells written by the callee. Stop at its first
-- transfer, counting the frame and returned cells of a nested call.
-- A well-typed call returns its signature on a fresh stack.
private def minGrowth (d : Doc) (f : Fn) : Nat := Id.run do
  let mut total := 0
  let mut pc := f.entry
  for _ in [:16] do
    let some i := d.at? pc | break
    match i.body with
    | .assert .. => if i.incAp then total := total + 1
    | .addAp (.imm k) => total := total + k.toNat
    | .call (.imm k) true =>
      if let some g := d.fnAt? ((pc : Int)+k).toNat then total := total + 2 + g.returns
      break
    | _ => break
    pc := pc + i.size
  return max f.returns total

private def advance (v : Site) (d : Doc) (pc : Nat) (i : Ins) (m : Mark) : Except String Mark := do
  match i.body with
  | .addAp (.imm k) =>
    if k < 0 then throw "negative AP increment"
    return m.map fun x => {x with depth := x.depth + k.toNat}
  | .addAp .. => throw "dynamic AP increment"
  | .call (.imm k) true =>
    let some g := d.fnAt? ((pc : Int)+k).toNat | throw "call without signature"
    let some x := m | return none
    unless x.depth ≥ g.params do throw "callee inputs overlap deleted cells"
    return some ⟨x.depth + 2 + minGrowth d g,false⟩
  | .ret =>
    if m.any (·.depth < v.fn.returns) then throw "return overlaps deleted cells"
    return m
  | _ => return m.map fun x => {x with depth := x.depth + (if i.incAp then 1 else 0)}

private def targets (pc : Nat) (i : Ins) : Except String (List Nat) := do
  let next := pc + i.size
  match i.body with
  | .jnz (.imm k) _ => return [next, ((pc : Int)+k).toNat]
  | .jump (.imm k) true => return [((pc : Int)+k).toNat]
  | .ret => return []
  | .call (.imm _) true => return [next]
  | .jnz .. | .jump .. | .call .. => throw "dynamic control transfer"
  | _ => return [next]

/-- Every reachable instruction following the product in its own frame,
with the old distance before that instruction. The old AP change can
be shortened only for an uncalled entry or a self-recursive function
whose callers already have to treat its AP change as unknown. -/
def distances (v : Site) (d : Doc) : Except String (List (Nat × Distance)) := do
  let (entry,stop) := d.range v.fn
  let mut called := false
  let mut recursive := false
  let mut arrived : List (Nat × Mark) := [(entry,none)]
  let mut seen := false
  let mut result := []
  for (pc,i) in d.code do
    let inside := entry ≤ pc && pc < stop
    match i.body with
    | .call (.imm k) true =>
      let t := ((pc : Int)+k).toNat
      -- Other functions may contain local calls (e.g. dict squash).
      if entry < t && t < stop then throw "call into edited function body"
      if inside && (d.fnAt? t).isNone then throw "call without callee ABI"
      if t == entry then
        called := true
        if inside then recursive := true
    | .jnz (.imm k) _ | .jump (.imm k) true =>
      let t := ((pc : Int)+k).toNat
      unless inside == (entry ≤ t && t < stop) do throw "branch crosses edited function"
      if v.pc ≤ t && t < v.stop then throw "branch into product"
    | .call .. | .jnz .. | .jump .. => throw "indirect or absolute control"
    | _ => pure ()
    unless inside do continue
    if v.start ≤ pc && pc < v.stop then continue
    let some m := arrived.lookup pc | throw s!"unreachable instruction {pc}"
    if pc == v.pc then
      unless m.isNone do throw "product already visited"
      seen := true
      arrived := (v.stop, some ⟨0,true⟩) :: arrived
      continue
    if let some depth := m then result := (pc,depth) :: result
    let out ← advance v d pc i m
    for dest in (← targets pc i) do
      unless pc < dest && dest < stop do throw "loop or fallthrough across boundary"
      let combined ← match arrived.lookup dest with
        | some other => combine out other
        | none => pure out
      arrived := (dest,combined) :: arrived
  unless seen && (!called || recursive) do throw "cannot change static AP contract"
  return result.reverse

end HairyCairoChecker.Opt.Product
