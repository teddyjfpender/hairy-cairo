import Std.Data.HashMap
import HairyCairoChecker.Improve.Read

/-! # Find a graph for the improvement checker

Nothing here is trusted. The builder walks both programs in step, meets what it knows where paths
join, and solves for the gas reserve. `HairyCairoSpec.Improve.accepts` checks the result. -/

namespace HairyCairoChecker.Improve

open HairyCairoSpec.Improve
open HairyCairoSpec.Simulation (Row Listing)

/-- A pair of places inside one activation of the function pair `root`. -/
private structure Key where
  root : Nat
  src : Nat
  tgt : Nat
  held : Opened
  held' : Opened
deriving BEq, Hashable, Inhabited

/-- What is known at a pair of places. -/
structure Know where
  /-- Variables of the old program. -/
  old : Places
  /-- Variables of the new program. -/
  new : Places
  /-- Ranges. -/
  facts : Facts
  /-- How values came about. -/
  names : Names
deriving Inhabited

private structure Spot where
  key : Key
  know : Know
  tag : Tag := .ret
  visits : Nat := 0
deriving Inhabited

private structure Work where
  spots : Array Spot := #[]
  index : Std.HashMap Key Nat := {}
  roots : Array Nat := #[]
  rootOf : Std.HashMap (Nat × Nat) Nat := {}
  queue : Array Nat := #[]
  swaps : Array Swap := #[]
  trees : Std.HashMap (Bool × Nat) (Option Dec) := {}

private abbrev M := StateT Work (Except String)

/-- Rename the classes of a name. A part without a new form is a class if one has that name. -/
private def refold (names : Names) (ids : Nat → Option Nat) : Ex → Option Ex
  | .cons x y => do return .cons (← refold names ids x) (← refold names ids y)
  | e@(.app h n j x) =>
    match refold names ids x with
    | some y => some (.app h n j y)
    | none => names.findSome? fun a => if a.2 = e then (ids a.1).map .cls else none
  | e => e.rename ids

/-- Classes at the same places. -/
private def pairs : Ex → Ex → List (Nat × Nat)
  | .cls a, .cls b => [(a, b)]
  | .cons x y, .cons x' y' => pairs x x' ++ pairs y y'
  | .app _ _ _ x, .app _ _ _ y => pairs x y
  | _, _ => []

private def classes : Ex → List Nat
  | .cls c => [c]
  | .cons x y => classes x ++ classes y
  | .app _ _ _ x => classes x
  | _ => []

/-- Number the classes by first use, and forget what no live variable needs. The content of a live
variant is needed by a later match on it. -/
private def Know.trim (k : Know) : Know := Id.run do
  let mut ids : Std.HashMap Nat Nat := {}
  let mut old := #[]
  let mut new := #[]
  for (x, c) in k.old do
    let n := ids.getD c ids.size
    ids := ids.insert c n
    old := old.push (x, n)
  for (x, c) in k.new do
    let n := ids.getD c ids.size
    ids := ids.insert c n
    new := new.push (x, n)
  for (c, e) in k.names do
    if ids.contains c && e.variant.isSome then
      for d in classes e do ids := ids.insertIfNew d ids.size
  let mut facts : Array (Nat × Fact) := #[]
  for (c, f) in k.facts do
    let some n := ids[c]? | continue
    let fact := match f with
      | .settles q m => (ids[q]?).map (Fact.settles · m)
      | f => some f
    if let some f := fact then
      unless facts.contains (n, f) do facts := facts.push (n, f)
  let mut names : Array (Nat × Ex) := #[]
  for (c, e) in k.names do
    let some n := ids[c]? | continue
    let some e := refold (k.names.filter (·.1 != c)) (ids[·]?) e | continue
    unless names.contains (n, e) do names := names.push (n, e)
  return ⟨old.toList, new.toList, facts.toList, names.toList⟩

/-- The common form of two names, where `ids` numbers pairs of classes. A part that has two forms
is a class if one has that name on both sides. -/
private def common (ids : Std.HashMap (Nat × Nat) Nat) (ns ns' : Names) : Ex → Ex → Option Ex
  | .cls a, .cls b => (ids[(a, b)]?).map .cls
  | .cons x xs, .cons y ys => do return .cons (← common ids ns ns' x y) (← common ids ns ns' xs ys)
  | .app h n j x, .app h' n' j' y =>
    (if h = h' ∧ n = n' ∧ j = j' then (common ids ns ns' x y).map (.app h n j) else none) <|>
      shared (.app h n j x) (.app h' n' j' y)
  | .nil, .nil => some .nil
  | x, y => if x = y then some x else shared x y
where
  shared (x y : Ex) : Option Ex :=
    let classes (ns : Names) : Ex → List Nat
      | .cls c => [c]
      | e => ns.filterMap fun a => if a.2 = e then some a.1 else none
    (classes ns x).findSome? fun a => (classes ns' y).findSome? fun b => (ids[(a, b)]?).map .cls

private def weaken (rename : Std.HashMap (Nat × Nat) Nat) (pair : Nat × Nat) :
    Fact → Fact → Option Fact
  | .low a b, .low a' b' => some (.low (min a a') (max b b'))
  | .high a b, .high a' b' => some (.high (min a a') (max b b'))
  | .settles q m, .settles q' m' => (rename[(q, q')]?).map (Fact.settles · (max m m'))
  | _, _ => let _ := pair; none

/-- What holds in both. -/
private def Know.meet (x y : Know) (widen : Bool) : Know := Id.run do
  let mut ids : Std.HashMap (Nat × Nat) Nat := {}
  let mut sides := #[]
  for (a, b) in [(x.old, y.old), (x.new, y.new)] do
    let at_ : Std.HashMap Slot Nat := b.foldl (fun m p => m.insert p.1 p.2) {}
    let mut out := #[]
    for (s, c) in a do
      let some d := at_[s]? | continue
      let n := ids.getD (c, d) ids.size
      ids := ids.insert (c, d) n
      out := out.push (s, n)
    sides := sides.push out.toList
  for (c, e) in x.names do
    if e.variant.isSome then
      for (d, g) in y.names do
        if ids.contains (c, d) && g.variant.isSome then
          for p in pairs e g do ids := ids.insertIfNew p ids.size
  let mut facts := #[]
  let mut names := #[]
  for ((c, d), n) in ids.toList do
    unless widen || x.facts.isEmpty || y.facts.isEmpty do
      for (c', f) in x.facts do
        if c' == c then
          for (d', g) in y.facts do
            if d' == d then
              if let some h := weaken ids (c, d) f g then facts := facts.push (n, h)
    for (c', e) in x.names do
      if c' == c then
        for (d', g) in y.names do
          if d' == d then
            if let some h := common ids x.names y.names e g then names := names.push (n, h)
  return Know.trim ⟨sides[0]!, sides[1]!, facts.toList, names.toList⟩

/-- One class for each name, as in `Node.fits`. -/
private def Know.unify (k : Know) : Know :=
  let twins := Names.twins k.names
  if twins.isEmpty then k else
  let f (c : Nat) := (twins.lookup c).getD c
  let places (ps : Places) := ps.map fun x => (x.1, f x.2)
  ⟨places k.old, places k.new, k.facts.map fun x => (f x.1, x.2.map f),
    k.names.map fun x => (f x.1, (x.2.rename (some <| f ·)).getD x.2)⟩

private def arrive (key : Key) (know : Know) : M Nat := do
  let know := know.unify
  let w ← get
  match w.index[key]? with
  | none =>
    let i := w.spots.size
    if i > 1000000 then throw "OBL-IMPROVE: graph limit"
    set { w with
      spots := w.spots.push { key, know := know.trim }
      index := w.index.insert key i
      queue := w.queue.push i }
    return i
  | some i =>
    let some s := w.spots[i]? | throw "unreachable"
    let met := s.know.meet know (s.visits > 40)
    let same := met.old == s.know.old && met.new == s.know.new &&
      met.facts.length == s.know.facts.length && met.facts.all s.know.facts.contains &&
      met.names.length == s.know.names.length && met.names.all s.know.names.contains
    if same then return i
    if s.visits > 2000 then throw "OBL-IMPROVE: no fixed point"
    set { w with
      spots := w.spots.set! i { s with know := met }
      queue := w.queue.push i }
    return i

variable (x : Pair)

/-- Where a node is, for a report. -/
def Pair.site (x : Pair) (src tgt : Nat) : String :=
  let owner := x.old.sierra.funcs.foldl (init := none) fun best f =>
    if f.entry ≤ src && (best.all fun (g : V1.SFunc) => g.entry ≤ f.entry) then some f else best
  s!"function {(owner.map (·.id)).getD 0}, old row {src}, new row {tgt}"

private def treeOf (new : Bool) (entry : Nat) (ps : List Nat) : M (Option Dec) := do
  if let some t := (← get).trees[(new, entry)]? then return t
  let t := tree (known x.decl) (if new then x.new else x.old).listing 256 entry ps
  modify fun w => { w with trees := w.trees.insert (new, entry) t }
  return t

/-- The first law that allows this call to be replaced. -/
private def replace (entry : Nat) (ps : List Nat) (entry' : Nat) (ps' : List Nat) (cs : List Nat)
    (facts : Facts) : M (Option Nat) := do
  if ps.length != cs.length || ps'.length != cs.length then return none
  let some old ← treeOf x false entry ps | return none
  let some new ← treeOf x true entry' ps' | return none
  for (l, i) in Laws.library.toList.zipIdx do
    if l.old = old ∧ l.new = new ∧ l.applies cs facts then
      let s : Swap := ⟨entry, ps, entry', ps', i⟩
      let w ← get
      if let some j := w.swaps.toList.findIdx? (· == s) then return some j
      set { w with swaps := w.swaps.push s }
      return some w.swaps.size
  return none

private def rootFor (entry entry' : Nat) (ps ps' : List Nat) : M (Option Nat) := do
  unless ps.length == ps'.length do return none
  let w ← get
  if let some r := w.rootOf[(entry, entry')]? then return w.roots[r]?
  let r := w.roots.size
  let rootOf := w.rootOf.insert (entry, entry') r
  let roots := w.roots.push 0
  set { w with rootOf, roots }
  let i ← arrive ⟨r, entry, entry', [], []⟩ ⟨params ps, params ps', [], []⟩
  modify fun w => { w with roots := w.roots.set! r i }
  return some i

/-- Rows that never have a counterpart. -/
private def idle : Option Row → Bool
  | some (.skip _) => true
  | _ => false

/-- The functions of the open calls. -/
private def inside (l : Listing) (held : Opened) : List Nat := held.filterMap fun h =>
  match l.rows[h.1 - 1]? with
  | some (Row.call entry _ _ _) => some entry
  | _ => none

/-- The longest line that is tried. -/
private def reach : Nat := 96

/-- The value, if it is the same in all runs. -/
private def fixed : Sv → Option Val
  | .word (.lit n) => some (.word n)
  | .cons a b => do return .cons (← fixed a) (← fixed b)
  | .nil => some .nil
  | .variant i a => do return .variant i (← fixed a)
  | _ => none

/-- What is known after two lines. Each value is a class. -/
private def landing (n : Node) (env env' : Vars) : Know := Id.run do
  let caps := n.facts.caps
  let mut values : Array Sv := #[]
  let mut sides := #[]
  for (ps, e) in [(n.old, env), (n.new, env')] do
    let slots := (ps.filterMap fun p => if p.1.1 = 0 then none else some p.1) ++
      (List.map (fun (v : Nat × Sv) => ((0, v.1) : Slot)) e).eraseDups
    let mut out := #[]
    for x in slots do
      let some s := ps.after n.names e x | continue
      let c := match values.toList.idxOf? s with
        | some c => c
        | none => values.size
      if c == values.size then values := values.push s
      out := out.push (x, c)
    sides := sides.push out.toList
  let origin (c : Nat) : Option Nat := values.toList.idxOf? (.param c)
  let mut facts := #[]
  let mut names := #[]
  for (s, c) in values.toList.zipIdx do
    let bound (f : Nat → Nat → Fact) (t : Tm) : Facts := ranged f c (0, t.max caps)
    match s with
    | .param d =>
      for (d', f) in n.facts do
        if d' == d then
          match f with
          | .settles .. => pure ()
          | f => facts := facts.push (c, f)
      for (d', e) in n.names do
        if d' == d then
          if let some e := refold (n.names.filter (·.1 != d)) origin e then names := names.push (c, e)
    | .word t => facts := facts ++ bound .low t
    | .cons (.word a) (.cons (.word b) .nil) => facts := facts ++ bound .low a ++ bound .high b
    | _ => pure ()
    if let some v := fixed s then
      if Sv.ofVal v == some s then names := names.push (c, .lit v)
  return Know.trim ⟨sides[0]!, sides[1]!, facts.toList, names.toList⟩

/-- The longest line of the old program that is tried. -/
private def span : Nat := 32

/-- A line of the old program can end after this row. -/
private def divides (pc : Nat) : Bool := match x.old.listing.rows[pc]? with
  | some (.op lib ..) => match x.decl lib with
    | some (.known op) => [.wideDiv, .divRem, .bits].contains op
    | _ => false
  | _ => false

/-- One step of a line outside calls. Structs, products with their check and decided branches are
left to other moves, which keep more of what is known. -/
private def advance (ps : Listing) (cap : Caps) (l : Line) : Option Line := do
  match ps.rows[l.pc]? with
  | some (.op lib _ _ [_]) =>
    if (x.decl lib) matches some (.known .mulClaim) | some (.known (.split _)) then none
  | some (.op ..) => none
  | _ => pure ()
  l.step (known x.decl) ps cap

/-- Lines of both programs from node `n` with the same outcome: their lengths, the places where
they end and what is known there. A line of the old program ends after a division or at once, and
the longest one is taken, so that the new program may merge two divisions. -/
private def lines (n : Node) : Option (Nat × Nat × Nat × Nat × Know) := do
  let caps := n.facts.caps
  let start : Line := ⟨n.src, n.old.vars n.names, []⟩
  let ends : List (Nat × Line) := Id.run do
    let mut out := []
    let mut l := start
    for k in [1:span] do
      let some next := advance x x.old.listing caps l | break
      if k == 1 || divides x l.pc then out := (k, next) :: out
      l := next
      if !divides x n.src then break
    return out
  ends.findSome? fun (k, l) => do
    let made := l.env.filterMap fun v => match v.2 with
      | .param _ | .word (.lit _) => none
      | s => if start.env.any (·.2 == s) then none else some s
    if made.isEmpty then none
    let mut l' : Line := ⟨n.tgt, n.new.vars n.names, []⟩
    for k' in [1:reach] do
      l' ← advance x x.new.listing caps l'
      if made.all (fun s => l'.env.any (·.2 == s)) && sameNeeds l.needs l'.needs then
        return (k, k', l.pc, l'.pc, landing n l.env l'.env)
    none

/-- The new program is about to make a call on the same values, so the two calls belong together. -/
private def awaits (n : Node) : Bool := Option.isSome do
  let some (.call _ _ args _) := x.old.listing.rows[n.src]? | none
  let vs ← (n.old.vars n.names).get args
  let mut l : Line := ⟨n.tgt, n.new.vars n.names, []⟩
  for _ in [1:reach] do
    if let some (.call _ _ args' _) := x.new.listing.rows[l.pc]? then
      return ← if l.env.get args' == some vs then some () else none
    l ← l.step (known x.decl) x.new.listing n.facts.caps
  none

/-- A call of the old program whose branches and results the known values decide, up to its return,
against a few statements of the new program. Each result is a constant or was there before.
Constants need no counterpart yet: both programs may use the same constant later. -/
private def answers (n : Node) : Option (Nat × Nat × Nat × Nat × Know) := do
  let caps := n.facts.caps
  let start : Line := ⟨n.src, n.old.vars n.names, []⟩
  let mut w : Walk := ⟨start, []⟩
  let mut k := 0
  repeat
    if k ≥ 4096 then none
    w ← w.step (known x.decl) x.old.listing caps
    k := k + 1
    if w.callers.isEmpty then break
  let l := w.line
  let made := l.env.filterMap fun v => match v.2 with
    | .param _ => none
    | s => if start.env.any (·.2 == s) then none else some s
  -- Other calls are paired with their body, which says more about the charges.
  if made.isEmpty || made.any (fun s => (fixed s).isNone) then none
  let mut l' : Line := ⟨n.tgt, n.new.vars n.names, []⟩
  for k' in [1:reach] do
    l' ← l'.step (known x.decl) x.new.listing caps
    if l'.pc != n.tgt && sameNeeds l.needs l'.needs then
      return (k, k', l.pc, l'.pc, landing n l.env l'.env)
  none

/-- A move that computes nothing. -/
private def light : Option Row → Bool
  | some (.op lib ..) => match x.decl lib with
    | some (.known op) => [.keep, .store, .nothing, .drop, .dup].contains op || (op matches .const _)
    | _ => false
  | _ => false

/-- The old program comes to a refund or a branch without computing anything before it. -/
private def nears : Nat → Nat → Bool
  | 0, _ => false
  | k + 1, pc => match x.old.listing.rows[pc]? with
    | some (.skip t) => nears k t
    | some (.op _ _ _ (_ :: _ :: _)) => true
    | some (.op lib _ _ [(t, _)]) =>
      x.decl lib == some (.known .refund) || (light x x.old.listing.rows[pc]? && nears k t)
    | _ => false

/-- With `apart`, each side passes a match on a known variant alone. -/
private def step (apart : Bool) (partner : Std.HashMap Nat Nat) (i : Nat) : M Unit := do
  let some s := (← get).spots[i]? | throw "unreachable"
  modify fun w => { w with spots := w.spots.set! i { s with visits := s.visits + 1 } }
  let ⟨root, src, tgt, held, held'⟩ := s.key
  let n : Node := { s.know with src, tgt, held, held', tag := .ret, here := [], exit := [], rank := 0, rank' := 0 }
  let settle (tag : Tag) : M Unit :=
    modify fun w => { w with spots := w.spots.modify i fun s => { s with tag := tag } }
  let row := x.old.listing.rows[src]?
  let row' := x.new.listing.rows[tgt]?
  -- A match on a known variant has one way out.
  let chooses : Option Row → Bool
    | some (.op lib ..) => match x.decl lib with
      | some (.known (.pick _)) => true
      | _ => false
    | _ => false
  let moveOld : M Bool := do
    if !apart && chooses row then return false
    let some a := alone Rules.library x.decl x.old.listing src held n.old n.names n.facts n.fresh | return false
    settle (.left (← arrive ⟨root, a.to, tgt, a.held, held'⟩ ⟨a.places, n.new, a.facts ++ n.facts, a.names ++ n.names⟩))
    return true
  let moveNew : M Bool := do
    if !apart && chooses row' then return false
    let some a := alone Rules.library x.decl x.new.listing tgt held' n.new n.names n.facts n.fresh | return false
    settle (.right (← arrive ⟨root, src, a.to, held, a.held⟩ ⟨n.old, a.places, a.facts ++ n.facts, a.names ++ n.names⟩))
    return true
  let refunds : Option Row → Bool
    | some (.op lib ..) => x.decl lib == some (.known .refund)
    | _ => false
  if idle row then discard moveOld; return
  if idle row' then discard moveNew; return
  if refunds row' && !refunds row then
    -- Past a branch that is known, the old program may come to the same refund.
    if nears x span src then if ← moveOld then return
    if let some (_, a) := regains x.decl x.new.listing tgt held' n.new then
      settle (.regain (← arrive ⟨root, src, a.to, held, a.held⟩ ⟨n.old, a.places, n.facts, n.names⟩))
      return
  if chooses row then if ← moveOld then return
  if chooses row' then if ← moveNew then return
  let resume (args args' xs xs' : List Nat) : M Nat :=
    let rs := (List.range xs.length).map (n.fresh + ·)
    arrive ⟨root, src + 1, tgt + 1, held, held'⟩
      ⟨n.old.bind args xs rs, n.new.bind args' xs' rs, n.facts, n.names⟩
  let both (args args' : List Nat) : Option (List Nat) := do
    let cs ← n.old.reads args
    if n.new.reads args' == some cs then some cs else none
  match row, row' with
  | some (.op lib _ args brs), some (.op lib' _ args' brs') =>
    if let some d := x.decl lib then
      if (lib == lib' || ((d matches .known _) && x.decl lib' == some d)) && brs.length == brs'.length then
        if let some cs := both args args' then
          let mut next := #[]
          for ((br, br'), b) in (brs.zip brs').zipIdx do
            let l := d.learn cs n.facts n.fresh b br.2.length
            next := next.push (← arrive ⟨root, br.1, br'.1, held, held'⟩
              ⟨n.old.bind args br.2 l.1, n.new.bind args' br'.2 l.1, l.2 ++ n.facts,
                d.names lib b cs n.names n.fresh br.2.length ++ n.names⟩)
          settle (.op next.toList)
          return
  | some (.call entry ps args xs), some (.call entry' ps' args' xs') =>
    if let some cs := both args args' then
      if xs.length == xs'.length then
        if partner[entry]? == some entry' then
          if let some enter ← rootFor entry entry' ps ps' then
            settle (.call enter (← resume args args' xs xs'))
            return
        else if let some item ← replace x entry ps entry' ps' cs n.facts then
          settle (.swap item (← resume args args' xs xs'))
          return
        else if !(partner.any fun _ e => e == entry') then
          throw s!"OBL-IMPROVE: no law allows the call at {x.site s.key.src s.key.tgt}"
  | some (.ret args), some (.ret args') =>
    if held.isEmpty && held'.isEmpty then
      if (both args args').isSome then
        settle .ret
        return
      throw s!"OBL-IMPROVE: different results at {x.site s.key.src s.key.tgt}"
  | _, _ => pure ()
  -- Values that only one side moves. Open a call only when the other side is not at one.
  let opens : Option Row → Bool | some (.call ..) => true | _ => false
  -- Prefer moves that compute nothing, so that both sides meet at the same operations.
  if light x row then if ← moveOld then return
  if opens row && !opens row' && !awaits x n then
    if let some (k, k', pc, pc', know) := answers x n then
      settle (.line k k' (← arrive ⟨root, pc, pc', held, held'⟩ know))
      return
  if light x row' then if ← moveNew then return
  let line : M Bool := do
    let some (k, k', pc, pc', know) := lines x n | return false
    settle (.line k k' (← arrive ⟨root, pc, pc', held, held'⟩ know))
    return true
  -- The new program may take a struct apart for a division. A line sees where the parts come from.
  if divides x src then if ← line then return
  if !opens row then if ← moveOld then return
  if !opens row' then if ← moveNew then return
  if ← line then return
  -- Both sides are at calls. If the old program is inside the function that the new one calls,
  -- the new one follows.
  if let some (.call entry' ..) := row' then
    let ahead := (inside x.old.listing held).countP (partner[·]? == some entry')
    if ahead > (inside x.new.listing held').count entry' then if ← moveNew then return
  if ← moveOld then return
  if ← moveNew then return
  throw s!"OBL-IMPROVE: the programs differ at {x.site s.key.src s.key.tgt}"

/-- The longest chains of moves of one side. -/
private def ranks (spots : Array Spot) (next : Tag → Option Nat) : Except String (Array Nat) := do
  let mut rank := Array.replicate spots.size 0
  let mut done := Array.replicate spots.size false
  for i in [0:spots.size] do
    let mut path := #[]
    let mut j := i
    while !done[j]! do
      path := path.push j
      if path.size > spots.size then throw "OBL-IMPROVE: one side runs alone for ever"
      match next spots[j]!.tag with
      | some k => j := k
      | none =>
        done := done.set! j true
        path := path.pop
    for k in path.reverse do
      rank := rank.set! k (rank[(next spots[k]!.tag).getD 0]! + 1)
      done := done.set! k true
  return rank

/-- The entries that both have. `none` stands for a place that no path reaches. -/
private def least : Option Lead → Option Lead → Option Lead
  | none, a | a, none => a
  | some a, some b => some (Lead.zip min a b)

/-- `a` is below `b` in some entry. -/
private def lowers (a : Lead) : Option Lead → Bool
  | some b => !b.le a
  | none => true

private def plus : Option Lead → Option Lead → Option Lead
  | some a, some b => some (a.add b)
  | _, _ => none

/-- Where no path leads, any amount will do. -/
private def never : Lead := [10 ^ 15]

/-- The gain of a gas statement on each branch, as `Decl.pays` counts it. -/
private def gain (s : Spot) (b : Nat) : Lead :=
  match x.old.listing.rows[s.key.src]?, x.new.listing.rows[s.key.tgt]? with
  | some (.op lib site _ _), some (.op _ site' _ _) =>
    let k := x.old.tariff.cost site
    let k' := x.new.tariff.cost site'
    match x.decl lib with
    | some (.known .withdraw) => if b == 0 then k.sub k' else []
    | some (.known .refund) => k'.sub k
    | _ => []
  | _, _ => []

/-- What a node needs before it moves. -/
private def need (s : Spot) : Option Lead :=
  match x.old.listing.rows[s.key.src]?, x.new.listing.rows[s.key.tgt]?, s.tag with
  | some (.op lib site _ _), some (.op _ site' _ _), .op _ =>
    match x.decl lib with
    | some (.known .withdraw) => some ((x.new.tariff.cost site').sub (x.old.tariff.cost site))
    | some (.syscall _) => some []
    | _ => none
  | _, _, _ => none

/-- A refused place and the calls that were replaced on the way to it. -/
structure Refusal where
  /-- Missing gas, and missing uses of builtins. -/
  short : Lead
  /-- Where. -/
  site : String
  /-- The function of the old program. -/
  owner : Nat
deriving Inhabited

/-- A graph for `accepts`, or places where the new program can be behind. -/
structure Plan where
  /-- Nodes. -/
  nodes : Array Node
  /-- Replacements. -/
  swaps : Array Swap
  /-- Nodes of the entry points. -/
  entries : List Nat
  /-- Places without enough gas. -/
  refusals : Array Refusal

/-- Walk both programs from their entry points. -/
private def walk (apart : Bool) : Except String Plan := do
  let old := x.old.sierra; let new := x.new.sierra
  let mut partner : Std.HashMap Nat Nat := {}
  let starts : Std.HashMap Nat Nat := new.funcs.foldl (fun m f => m.insert f.id f.entry) {}
  for f in old.funcs do
    if let some e := starts[f.id]? then partner := partner.insert f.entry e
  let run : M (List Nat) := do
    let mut ends := #[]
    for (f, f') in x.old.listing.funcs.zip x.new.listing.funcs do
      let some i ← rootFor f.1 f'.1 f.2 f'.2 | throw "OBL-IMPROVE: arity of an entry point"
      ends := ends.push i
    repeat
      let w ← get
      let some i := w.queue.back? | break
      set { w with queue := w.queue.pop }
      step x apart partner i
    return ends.toList
  let (ends, w) ← run.run {}
  let spots := w.spots
  let rank ← ranks spots fun | .left n => some n | _ => none
  let rank' ← ranks spots fun | .right n | .regain n => some n | _ => none
  -- The least gain from the entry of each activation, with calls summarized by their least gain.
  let mut dist : Array (Option Lead) := Array.replicate spots.size none
  let mut gains : Array (Option Lead) := Array.replicate w.roots.size none
  let mut callers : Array (Array Nat) := Array.replicate w.roots.size #[]
  let mut queue := w.roots
  let mut visits := Array.replicate spots.size 0
  for r in w.roots do dist := dist.set! r (some [])
  for i in [0:spots.size] do
    if let .call enter _ := spots[i]!.tag then
      callers := callers.modify spots[enter]!.key.root (·.push i)
  repeat
    let some i := queue.back? | break
    queue := queue.pop
    let s := spots[i]!
    let some d := dist[i]! | continue
    visits := visits.modify i (· + 1)
    if visits[i]! > 5000 then
      throw s!"OBL-IMPROVE: a loop can cost more at {x.site s.key.src s.key.tgt}"
    let edges : List (Nat × Lead) := match s.tag with
      | .op next => next.zipIdx.map fun (n, b) => (n, d.add (gain x s b))
      | .call enter resume =>
        match gains[spots[enter]!.key.root]! with
        | some g => [(resume, d.add g)]
        | none => []
      | .swap _ resume => [(resume, d)]
      | .left n | .right n | .line _ _ n => [(n, d)]
      | .regain n => [(n, d.add <| match x.new.listing.rows[s.key.tgt]? with
        | some (.op _ site _ _) => x.new.tariff.cost site
        | _ => [])]
      | .forgo n => [(n, d.sub <| match x.old.listing.rows[s.key.src]? with
        | some (.op _ site _ _) => x.old.tariff.cost site
        | _ => [])]
      | .ret => []
    if s.tag == .ret && lowers d gains[s.key.root]! then
      gains := gains.set! s.key.root (least d gains[s.key.root]!)
      queue := queue ++ callers[s.key.root]!.filter fun c => dist[c]!.isSome
    for (n, v) in edges do
      if lowers v dist[n]! then
        dist := dist.set! n (least v dist[n]!)
        queue := queue.push n
  -- The least amount at the entry of each activation.
  let mut base : Array (Option Lead) := Array.replicate w.roots.size none
  let mut inside : Array (Array (Nat × Nat)) := Array.replicate w.roots.size #[]
  for i in [0:spots.size] do
    if let .call enter _ := spots[i]!.tag then
      if dist[i]!.isSome then
        inside := inside.modify spots[i]!.key.root (·.push (i, spots[enter]!.key.root))
  let mut todo := #[]
  for e in ends do
    base := base.set! spots[e]!.key.root (some [])
    todo := todo.push spots[e]!.key.root
  let mut rounds := 0
  repeat
    let some r := todo.back? | break
    todo := todo.pop
    rounds := rounds + 1
    if rounds > 200 * w.roots.size + 1000 then throw "OBL-IMPROVE: recursive calls can cost more"
    for (i, c) in inside[r]! do
      let v := plus base[r]! dist[i]!
      if v.any (lowers · base[c]!) then
        base := base.set! c (least v base[c]!)
        todo := todo.push c
  let mut refusals := #[]
  let mut nodes := #[]
  let entryRoots := ends.map fun e => spots[e]!.key.root
  for i in [0:spots.size] do
    let s := spots[i]!
    let r := s.key.root
    let here := plus base[r]! dist[i]!
    let exit := plus base[r]! gains[r]!
    let owner := (old.funcs.foldl (init := (0, 0)) fun best f =>
      if f.entry ≤ s.key.src && best.1 ≤ f.entry then (f.entry, f.id) else best).2
    let bound := match s.tag with
      | .ret => if entryRoots.contains r then some [] else none
      | _ => need x s
    if let (some here, some n) := (here, bound) then
      unless Lead.le n here do
        refusals := refusals.push ⟨Lead.sub n here, x.site s.key.src s.key.tgt, owner⟩
    nodes := nodes.push {
      src := s.key.src, tgt := s.key.tgt, old := s.know.old, new := s.know.new, held := s.key.held
      held' := s.key.held', facts := s.know.facts, names := s.know.names, tag := s.tag
      here := here.getD never, exit := exit.getD never
      rank := rank[i]!, rank' := rank'[i]! }
  return { nodes, swaps := w.swaps, entries := ends, refusals }

/-- Compare equal matches with each other. If the programs differ then, one of them can have a match
whose way the other one knows, and each side takes its own way. -/
def plan : Except String Plan := do
  match walk x false with
  | .ok made => return made
  | .error why => match walk x true with
    | .ok made => return made
    | .error _ => throw why

end HairyCairoChecker.Improve
