import HairyCairoChecker.Same.Verdict

/-! # States of the search, and how they meet

Nothing here is trusted. `join` finds one state that several states are instances of, and `relate`
finds what two lists of values have in common. The checker tests every claim that comes out of this. -/

namespace HairyCairoChecker.Same

open HairyCairoSpec.Improve (Opened)
open HairyCairoSpec.Same (Ex Known Places Head)

instance : Hashable Ex := ⟨Ex.code⟩

/-- Its size, up to `n`. -/
def _root_.HairyCairoSpec.Same.Ex.size (n : Nat) : Ex → Nat
  | .cons x xs => if n = 0 then 0 else
    let a := x.size n
    if a ≥ n then n else a + xs.size (n - a)
  | .app _ xs => if n = 0 then 0 else 1 + xs.size (n - 1)
  | _ => 1

/-- No expression is nested deeper than this. -/
def depth : Nat := 100000

/-- Values above this size get a name of their own. -/
def sizeLimit : Nat := 2000

/-- It is too large to keep. -/
def _root_.HairyCairoSpec.Same.Ex.larger (e : Ex) : Bool := e.size sizeLimit ≥ sizeLimit

/-- Some value in it, below structs and enums, is too large to keep. -/
def _root_.HairyCairoSpec.Same.Ex.overgrown : Ex → Bool
  | .cons x xs => x.overgrown || xs.overgrown
  | e@(.app h xs) => match h with
    | .result (.fn (.build _)) _ | .result (.fn (.init ..)) _ => xs.overgrown
    | _ => e.larger
  | _ => false

/-- Where both programs are, what their variables hold and what is known. -/
structure State where
  /-- Statement of the first program. -/
  src : Nat
  /-- Statement of the second program. -/
  tgt : Nat
  /-- Variables of the first program. -/
  old : Places
  /-- Variables of the second program. -/
  new : Places
  /-- Calls that only the first program has opened. -/
  held : Opened := []
  /-- Calls that only the second program has opened. -/
  held' : Opened := []
  /-- What is known. -/
  known : Known := []
  /-- What only one program has found out, with `true` for the second one. -/
  pending : List ((Ex × Nat) × Bool) := []
  /-- The first program has made a move or taken a branch that the second one makes too, so the second one
  is next. -/
  lead : Bool := false
  /-- That move was a branch. -/
  chosen : Bool := false
  /-- Some value is too large. -/
  big : Bool := false
deriving Inhabited

/-! ## Several states -/

private structure Common where
  seen : Std.HashMap (List Ex) Ex := {}
  /-- For each atom its value in each state. -/
  atoms : Array (List Ex) := #[]

private def Common.name (es : List Ex) : StateM Common Ex := modifyGet fun c =>
  let e := .atom c.atoms.size
  (e, ⟨c.seen.insert es e, c.atoms.push es⟩)

/-- The head and the operands that all have. -/
private def heads : List Ex → Option (Head × List (List Ex))
  | .app h xs :: es => do
    let mut rows := [xs.args]
    for e in es do
      let .app h' ys := e | failure
      unless h' = h && ys.args.length == xs.args.length do failure
      rows := ys.args :: rows
    let columns := rows.reverse
    return (h, (List.range xs.args.length).map fun i => columns.map fun r => r[i]?.getD .nil)
  | _ => none

/-- If one value is a struct with known members, write all of them so. If one is an enum value with a
known variant, write constants of this variant so. -/
private def members (es : List Ex) : List Ex :=
  match es.findSome? fun e => match e with
    | .app h@(.result (.fn (.build n)) _) _ => if n = 0 then none else some (h, fun (e : Ex) => some <|
        .app h (.list ((List.range n).map fun j => .make (.result (.fn (.split n)) j) [e])))
    | .app h@(.result (.fn (.init n k)) _) _ => some (h, fun e => match e with
        | .lit v => if (HairyCairoSpec.Same.opened n v).1 = k then
            some (.app h (.list [.make (.result (.fn (.pick n)) 0) [e]])) else none
        | _ => none)
    | _ => none with
  | none => es
  | some (h, expand) => es.map fun e => match e with
    | .app h' _ => if h == h' then e else (expand e).getD e
    | _ => (expand e).getD e

/-- An expression that each of `es` is an instance of. -/
private def general (fuel : Nat) (es : List Ex) : StateM Common Ex := do
  if let some e := (← get).seen[es]? then return e
  let fuel + 1 := fuel | Common.name es
  if let e :: rest := es then
    if e matches .lit _ then if rest.all (· == e) then return e
  match heads (members es) with
  | some (h, rows) =>
    if es.any (·.larger) then
      if !(h matches .result (.fn (.build _)) _ | .result (.fn (.init ..)) _) then return ← Common.name es
    let xs ← rows.mapM (general fuel)
    let e := Ex.make h xs
    modify fun c => { c with seen := c.seen.insert es e }
    return e
  | none => Common.name es

/-- `e` over the atoms that stand for the expressions `sub`, if that is possible. -/
private def over (names : Std.HashMap Ex Ex) (fuel : Nat) (e : Ex) : Option Ex :=
  match names[e]? with
  | some x => some x
  | none => match fuel, e with
    | _, .lit _ => some e
    | fuel + 1, .app h xs => do return .make h (← xs.args.mapM (over names fuel))
    | _, _ => none

/-- What is known about the values that `sub` gives to new atoms. -/
def about (sub : Array Ex) (ks : Known) : Known :=
  let names := sub.zipIdx.foldl (fun m (e, k) => m.insertIfNew e (Ex.atom k)) ({} : Std.HashMap Ex Ex)
  ks.filterMap fun (e, b) => match over names depth e with
    | some (.app h xs) => some (.app h xs, b)
    | _ => none

/-- One state for all of them. For each it gives the expressions for the atoms, or `none` if nothing
has changed. -/
def join (ss : Array State) : State × Array (Option (Array Ex)) := Id.run do
  let some s := ss[0]? | return (default, #[])
  -- While only one program has made a move that the other one makes next, a new name for its result would
  -- hide that both get the same.
  if ss.size == 1 && (!s.big || s.lead) then return (s, #[none])
  let all := ss.toList
  let places (side : State → Places) : StateM Common Places :=
    (side s).mapM fun (x, _) => return (x, ← general depth (all.map fun s => ((side s).lookup x).getD .nil))
  let walk : StateM Common State := do
    let old ← places (·.old)
    let new ← places (·.new)
    let known := s.known.filter fun f => all.all fun t => t.known.contains f
    let known ← known.mapM fun (e, b) => return (← general depth (all.map fun _ => e), b)
    let pending := s.pending.filter fun f => all.all fun t => t.pending.contains f
    let pending ← pending.mapM fun ((e, b), k) => return ((← general depth (all.map fun _ => e), b), k)
    return { s with old, new, known, pending, big := false }
  let (state, c) := walk.run {}
  let subs := ss.mapIdx fun i _ => c.atoms.map fun es => es[i]?.getD .nil
  -- What each state knows in its own words.
  let facts := (about (subs[0]?.getD #[]) (s.known.take 40)).filter fun f =>
    !state.known.contains f && (ss.zip subs).all fun (t, sub) =>
      t.known.decide (f.1.sub fun c => sub[c]?.getD .nil).1 == some f.2
  return ({ state with known := facts ++ state.known }, subs.map some)

/-! ## Two lists of values -/

/-- All parts of an expression, within `depth` layers. -/
def parts (e : Ex) (seen : Std.HashSet Ex) : Std.HashSet Ex :=
  go depth e seen
where
  go : Nat → Ex → Std.HashSet Ex → Std.HashSet Ex
  | 0, _, seen => seen
  | fuel + 1, e, seen => if seen.contains e then seen else
    match e with
    | .app _ xs => xs.args.foldl (fun s x => go fuel x s) (seen.insert e)
    | _ => seen.insert e

/-- Values with the same position and the same content, from the front and from the back. -/
private def paired (as bs : List Ex) : List (Option Nat) × List (Option Nat) := Id.run do
  let a := as.toArray
  let b := bs.toArray
  let mut left := Array.replicate a.size none
  let mut right := Array.replicate b.size none
  let mut n := 0
  let mut j := 0
  for i in [0:a.size] do
    if let some k := (List.range (b.size - j)).find? fun k => b[j + k]! == a[i]! then
      -- Skip values of the second list only if that loses no closer partner.
      if k == 0 || !((List.range (a.size - i)).any fun d => 0 < d && d ≤ k && a[i + d]! == b[j]!) then
        left := left.set! i (some n)
        right := right.set! (j + k) (some n)
        n := n + 1
        j := j + k + 1
  return (left.toList, right.toList)

/-- An enum value with a known variant within the first `fuel` layers. -/
private def tagged : Nat → Ex → Bool
  | _, .app (.result (.fn (.init ..)) _) _ => true
  | _, .lit _ => true
  | fuel + 1, .app (.result (.fn (.build _)) _) xs => xs.args.any (tagged fuel)
  | _, _ => false

/-- Name everything that both lists share, and keep the structure around it where they differ. The
result holds the two lists over new atoms and the expression for each atom. With `variants`, a shared
enum value keeps its variant.

With `call`, equal arguments get one name. A loop can get its variables in another order: `s`, `x` and
`x`, `s`. After the first round both can be `x`. Two names by position would then say that the old `s` is
the new `x`. One name says what is true, and the next round tells them apart. -/
def relate (as bs : List Ex) (variants : Bool := false) (call : Bool := false) : List Ex × List Ex × Array Ex := Id.run do
  let (left, right) := paired as bs
  let named := (as.zip left).filterMap fun (e, k) => k.map fun _ => e
  let twice := call && (Std.HashSet.ofList named).size < named.length
  if !variants && !twice && (left ++ right).all (·.isSome) then
    let atoms := (List.range named.length).map Ex.atom
    return (atoms, atoms, named.toArray)
  let inA := as.foldl (fun s e => parts e s) {}
  let inB := bs.foldl (fun s e => parts e s) {}
  let name (e : Ex) : StateM (Array Ex × Std.HashMap Ex Ex) Ex := modifyGet fun (sub, seen) =>
    (.atom sub.size, (sub.push e, seen.insert e (.atom sub.size)))
  -- A shared value, with its constants and its variants if they are asked for.
  let rec shared (fuel : Nat) (e : Ex) : StateM (Array Ex × Std.HashMap Ex Ex) Ex := do
    if let some x := (← get).2[e]? then return x
    if variants && e matches .lit _ then return e
    match fuel, e with
    | fuel + 1, .app h xs =>
      if variants && tagged 3 e then
        let r := Ex.make h (← xs.args.mapM (shared fuel))
        modify fun (sub, seen) => (sub, seen.insert e r)
        return r
      name e
    | _, _ => name e
  let rec go (fuel : Nat) (other : Std.HashSet Ex) (e : Ex) : StateM (Array Ex × Std.HashMap Ex Ex) Ex := do
    if let some x := (← get).2[e]? then return x
    if e matches .lit _ then return e
    match fuel, e with
    | fuel + 1, .app h xs =>
      if other.contains e then name e else
        -- Structure helps only if there is something shared inside, or a constant that a caller asks for.
        let inside := xs.args.any fun x => (parts x {}).any fun y => other.contains y
        if !inside && !(variants && tagged 3 e) then name e else
          let ys ← xs.args.mapM (go fuel other)
          let r := Ex.make h ys
          modify fun (sub, seen) => (sub, seen.insert e r)
          return r
    | _, _ => name e
  let run : StateM (Array Ex × Std.HashMap Ex Ex) (List Ex × List Ex) := do
    let known ← named.mapM (shared 4)
    let known := known.toArray
    let xs ← (as.zip left).mapM fun (e, k) => match k with
      | some k => return known[k]?.getD .nil
      | none => go 40 inB e
    let ys ← (bs.zip right).mapM fun (e, k) => match k with
      | some k => return known[k]?.getD .nil
      | none => go 40 inA e
    return (xs, ys)
  let ((xs, ys), (sub, _)) := run.run (#[], {})
  return (xs, ys, sub)

end HairyCairoChecker.Same
