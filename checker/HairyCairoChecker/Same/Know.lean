import HairyCairoChecker.Improve.Build

/-! # What the search knows at a pair of places

Nothing here is trusted. A class that no variable has any more keeps its number when it is part of a
known struct or variant. So a value stays known by its shape although its parts have gone, and paths
that build the same shape from different parts keep the shape where they meet. -/

namespace HairyCairoChecker.Same

open HairyCairoChecker.Improve (Know)
open HairyCairoSpec.Improve

/-- The parts of a struct or variant that have no class of their own. -/
private structure Numbers (κ : Type) [BEq κ] [Hashable κ] where
  parts : Std.HashMap κ Nat := {}
  next : Nat

private def Numbers.get {κ : Type} [BEq κ] [Hashable κ] (n : Numbers κ) (k : κ) : Nat × Numbers κ :=
  match n.parts[k]? with
  | some i => (i, n)
  | none => (n.next, ⟨n.parts.insert k n.next, n.next + 1⟩)

/-- A hash of an expression. -/
def digest : Ex → UInt64
  | .cls c => mixHash 1 (hash c)
  | .lit v => mixHash 2 (value v)
  | .nil => 3
  | .cons x y => mixHash 4 (mixHash (digest x) (digest y))
  | .app _ n j x => mixHash 5 (mixHash (hash (n, j)) (digest x))
where
  value : Val → UInt64
    | .cons x y => mixHash 3 (mixHash (value x) (value y))
    | .variant i x => mixHash 5 (mixHash (hash i) (value x))
    | .nil => 2
    | _ => 1

private instance : Hashable Ex := ⟨digest⟩

/-- The value of a variant, as an expression. -/
private def variant : Ex → Option (Nat × Ex)
  | .lit (.variant i v) => some (i, .lit v)
  | .app (.known (.init i)) 1 0 (.cons x (.lit .nil)) => some (i, x)
  | _ => none

/-- The first value and the rest, if it is a struct. -/
private def halves : Ex → Option (Ex × Ex)
  | .cons x y => some (x, y)
  | .lit (.cons x y) => some (.lit x, .lit y)
  | _ => none

/-- It is a struct, a variant or a constant. -/
private def known (e : Ex) : Bool := (variant e).isSome || (halves e).isSome || e matches .lit _

private def named (names : Names) (e : Ex) : Option Nat := (names.find? (·.2 = e)).map (·.1)

/-- A name with the new numbers. `top` is the name itself and not a part of one. -/
private partial def carry (names : Names) (ids : Nat → Option Nat) (top : Bool) (e : Ex)
    (n : Numbers Ex) : Option (Ex × Numbers Ex) :=
  match e with
  | .lit _ | .nil => some (e, n)
  | .cons x y => do
    let (x, n) ← carry names ids false x n
    let (y, n) ← carry names ids false y n
    return (x.pair y, n)
  | .app (.known (.init i)) 1 0 (.cons x (.lit .nil)) => do
    let (x, n) ← carry names ids false x n
    return (x.wrap i, n)
  | e =>
    match e.rename ids with
    | some y => some (y, n)
    | none =>
      if top then none else
      -- A value that is gone may have a known shape.
      match e, names.find? fun a => .cls a.1 == e && a.2.shaped with
      | .cls c, some a => carry (names.filter (·.1 != c)) ids false a.2 n
      | _, _ =>
      match (names.filter (·.2 = e)).findSome? fun a => ids a.1 with
      | some c => some (.cls c, n)
      | none =>
        let (c, n) := n.get e
        some (.cls c, n)

/-- Number the classes by first use, and forget what no live variable needs. -/
def trim (k : Know) : Know := Id.run do
  let mut ids : Std.HashMap Nat Nat := {}
  let mut old := #[]
  let mut new := #[]
  -- Classes with one name are one class.
  let mut first : Std.HashMap Ex Nat := {}
  let mut one : Std.HashMap Nat Nat := {}
  for (c, e) in k.names do
    match first[e]? with
    | some d => if c != d && !one.contains c && one.getD d d != c then one := one.insert c (one.getD d d)
    | none => first := first.insert e c
  for (x, c) in k.old do
    let c := one.getD c c
    let n := ids.getD c ids.size
    ids := ids.insert c n
    old := old.push (x, n)
  for (x, c) in k.new do
    let c := one.getD c c
    let n := ids.getD c ids.size
    ids := ids.insert c n
    new := new.push (x, n)
  for (c, d) in one do
    if let some n := ids[d]? then ids := ids.insertIfNew c n
  let mut facts : Array (Nat × Fact) := #[]
  for (c, f) in k.facts do
    let some n := ids[c]? | continue
    let fact := match f with
      | .settles q m => (ids[q]?).map (Fact.settles · m)
      | f => some f
    if let some f := fact then
      unless facts.contains (n, f) do facts := facts.push (n, f)
  let mut names : Array (Nat × Ex) := #[]
  let mut parts : Numbers Ex := { next := ids.size }
  -- First the shapes, then the functions, whose arguments may be parts of the shapes.
  for shapes in [true, false] do
    for (c, e) in k.names do
      unless known e == shapes do continue
      let some n := ids[c]? | continue
      let id := fun c => ids[c]? <|> parts.parts[Ex.cls c]?
      let some (e, more) := carry (k.names.filter (·.1 != c)) id true e parts | continue
      parts := more
      unless e == .cls n || names.contains (n, e) do names := names.push (n, e)
  return ⟨old.toList, new.toList, facts.toList, names.toList⟩

/-- The common form of two names, where `ids` numbers pairs of classes. -/
private partial def common (ids : Std.HashMap (Nat × Nat) Nat) (ns ns' : Names) (top : Bool) (x y : Ex)
    (n : Numbers (Ex × Ex)) : Option (Ex × Numbers (Ex × Ex)) :=
  match variant x, variant y with
  | some (i, a), some (j, b) =>
    if i == j then
      if x == y && (x matches .lit _) then some (x, n)
      else (common ids ns ns' false a b n).map fun r => (r.1.wrap i, r.2)
    else part n
  | _, _ => match halves x, halves y with
    | some (a, as), some (b, bs) => do
      let (h, n) ← common ids ns ns' false a b n
      let (t, n) ← common ids ns ns' false as bs n
      return (h.pair t, n)
    | _, _ =>
      if x == y && (x matches .lit _ | .nil) then some (x, n) else
      match plain x y with
      | some e => some (e, n)
      | none => part n
where
  plain : Ex → Ex → Option Ex
    | .cls a, .cls b => (ids[(a, b)]? <|> n.parts[(Ex.cls a, Ex.cls b)]?).map .cls
    | .lit a, .lit b => if a = b then some (.lit a) else none
    | .nil, .nil => some .nil
    | .cons a as, .cons b bs => do return .cons (← plain a b) (← plain as bs)
    | .app h n j a, .app h' n' j' b =>
      if h = h' ∧ n = n' ∧ j = j' then (plain a b).map (.app h n j) else none
    | _, _ => none
  part (n : Numbers (Ex × Ex)) : Option (Ex × Numbers (Ex × Ex)) :=
    if top then none else
    let classes (ns : Names) : Ex → List Nat
      | .cls c => [c]
      | e => (named ns e).toList
    match (classes ns x).findSome? fun a => (classes ns' y).findSome? fun b => ids[(a, b)]? with
    | some c => some (.cls c, n)
    | none =>
      let (c, n) := n.get (x, y)
      some (.cls c, n)

private def weaken (ids : Std.HashMap (Nat × Nat) Nat) : Fact → Fact → Option Fact
  | .low a b, .low a' b' => some (.low (min a a') (max b b'))
  | .high a b, .high a' b' => some (.high (min a a') (max b b'))
  | .settles q m, .settles q' m' => (ids[(q, q')]?).map (Fact.settles · (max m m'))
  | _, _ => none

/-- What holds in both. -/
def meet (x y : Know) : Know := Id.run do
  let mut ids : Std.HashMap (Nat × Nat) Nat := {}
  let mut sides := #[]
  for (a, b) in [(x.old, y.old), (x.new, y.new)] do
    let mut out := #[]
    for (s, c) in a do
      let some d := b.lookup s | continue
      let n := ids.getD (c, d) ids.size
      ids := ids.insert (c, d) n
      out := out.push (s, n)
    sides := sides.push out.toList
  let pairs := ids.toArray.qsort (·.2 < ·.2)
  let mut facts := #[]
  let mut names := #[]
  let mut parts : Numbers (Ex × Ex) := { next := ids.size }
  for ((c, d), n) in pairs do
    for (a, f) in x.facts do
      if a == c then
        for (b, g) in y.facts do
          if b == d then if let some h := weaken ids f g then
            unless facts.contains (n, h) do facts := facts.push (n, h)
  for shapes in [true, false] do
    for ((c, d), n) in pairs do
      for (a, e) in x.names do
        if a == c && known e == shapes then
          for (b, e') in y.names do
            if b == d then
              if let some (h, more) := common ids x.names y.names true e e' parts then
                parts := more
                unless h == .cls n || names.contains (n, h) do names := names.push (n, h)
  return ⟨sides[0]!, sides[1]!, facts.toList, names.toList⟩

/-- The structs and variants that the variables hold, without the numbers of their parts. -/
def shape (k : Know) : UInt64 :=
  let of (ps : Places) : UInt64 := ps.foldl (init := 11) fun h p => h + mixHash (hash p.1) (
    match k.names.find? fun x => x.1 == p.2 && ((variant x.2).isSome || (halves x.2).isSome) with
    | some x => skeleton x.2
    | none => 1)
  mixHash (of k.old) (of k.new)
where
  skeleton : Ex → UInt64
    | .lit v => digest.value v
    | .cons x y => mixHash 3 (mixHash (skeleton x) (skeleton y))
    | .app (.known (.init i)) _ _ (.cons x _) => mixHash 5 (mixHash (hash i) (skeleton x))
    | _ => 1

end HairyCairoChecker.Same
