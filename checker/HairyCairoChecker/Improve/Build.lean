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

private structure Know where
  cells : List Cell
  facts : Facts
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

/-- Number the classes by first use, and forget what no live variable needs. -/
private def Know.trim (k : Know) : Know := Id.run do
  let mut names : Std.HashMap Nat Nat := {}
  let mut cells := #[]
  for c in k.cells do
    let n := names.getD c.cls names.size
    names := names.insert c.cls n
    cells := cells.push { c with cls := n }
  let mut facts : Array (Nat × Fact) := #[]
  for (c, f) in k.facts do
    let some n := names[c]? | continue
    let fact := match f with
      | .settles q m => (names[q]?).map (Fact.settles · m)
      | f => some f
    if let some f := fact then
      unless facts.contains (n, f) do facts := facts.push (n, f)
  return ⟨cells.toList, facts.toList⟩

private def weaken (rename : Std.HashMap (Nat × Nat) Nat) (pair : Nat × Nat) :
    Fact → Fact → Option Fact
  | .low a b, .low a' b' => some (.low (min a a') (max b b'))
  | .high a b, .high a' b' => some (.high (min a a') (max b b'))
  | .settles q m, .settles q' m' => (rename[(q, q')]?).map (Fact.settles · (max m m'))
  | _, _ => let _ := pair; none

/-- What holds in both. -/
private def Know.meet (x y : Know) (widen : Bool) : Know := Id.run do
  let mut at_ : Std.HashMap (Slot × Slot) Nat := {}
  for c in y.cells do at_ := at_.insert (c.old, c.new) c.cls
  let mut names : Std.HashMap (Nat × Nat) Nat := {}
  let mut cells := #[]
  for c in x.cells do
    let some d := at_[(c.old, c.new)]? | continue
    let n := names.getD (c.cls, d) names.size
    names := names.insert (c.cls, d) n
    cells := cells.push { c with cls := n }
  let mut facts := #[]
  unless widen || x.facts.isEmpty || y.facts.isEmpty do
    for ((c, d), n) in names.toList do
      for (c', f) in x.facts do
        if c' == c then
          for (d', g) in y.facts do
            if d' == d then
              if let some h := weaken names (c, d) f g then facts := facts.push (n, h)
  return Know.trim ⟨cells.toList, facts.toList⟩

private def Know.size (k : Know) : Nat × Nat × Nat :=
  (k.cells.length, (k.cells.foldl (fun m c => max m (c.cls + 1)) 0), k.facts.length)

private def arrive (key : Key) (know : Know) : M Nat := do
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
    let same := met.cells == s.know.cells && met.facts.length == s.know.facts.length &&
      met.facts.all s.know.facts.contains
    if same then return i
    if s.visits > 2000 then throw "OBL-IMPROVE: no fixed point"
    set { w with
      spots := w.spots.set! i { s with know := met }
      queue := w.queue.push i }
    return i

variable (x : Pair)

private def Pair.site (x : Pair) (key : Key) : String :=
  let owner := x.old.sierra.funcs.foldl (init := none) fun best f =>
    if f.entry ≤ key.src && (best.all fun (g : V1.SFunc) => g.entry ≤ f.entry) then some f else best
  s!"function {(owner.map (·.id)).getD 0}, old row {key.src}, new row {key.tgt}"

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
  let i ← arrive ⟨r, entry, entry', [], []⟩ ⟨params ps ps', []⟩
  modify fun w => { w with roots := w.roots.set! r i }
  return some i

/-- Rows that never have a counterpart. -/
private def idle : Option Row → Bool
  | some (.skip _) => true
  | _ => false

private def step (partner : Std.HashMap Nat Nat) (i : Nat) : M Unit := do
  let some s := (← get).spots[i]? | throw "unreachable"
  modify fun w => { w with spots := w.spots.set! i { s with visits := s.visits + 1 } }
  let ⟨root, src, tgt, held, held'⟩ := s.key
  let n : Node := ⟨src, tgt, s.know.cells, held, held', s.know.facts, .ret, 0, 0, 0, 0⟩
  let settle (tag : Tag) : M Unit :=
    modify fun w => { w with spots := w.spots.modify i fun s => { s with tag := tag } }
  let row := x.old.listing.rows[src]?
  let row' := x.new.listing.rows[tgt]?
  let moveOld : M Bool := do
    let some a := alone x.decl x.old.listing src held | return false
    let cells := n.cells.filterMap fun c => (a.shift.slot c.old).map fun y => { c with old := y }
    settle (.left (← arrive ⟨root, a.to, tgt, a.held, held'⟩ ⟨cells, n.facts⟩))
    return true
  let moveNew : M Bool := do
    let some a := alone x.decl x.new.listing tgt held' | return false
    let cells := n.cells.filterMap fun c => (a.shift.slot c.new).map fun y => { c with new := y }
    settle (.right (← arrive ⟨root, src, a.to, held, a.held⟩ ⟨cells, n.facts⟩))
    return true
  let refunds : Option Row → Bool
    | some (.op lib ..) => x.decl lib == some (.known .refund)
    | _ => false
  if idle row then discard moveOld; return
  if idle row' then discard moveNew; return
  if refunds row' && !refunds row then
    if let some (_, a) := regains x.decl x.new.listing tgt held' then
      let cells := n.cells.filterMap fun c => (a.shift.slot c.new).map fun y => { c with new := y }
      settle (.regain (← arrive ⟨root, src, a.to, held, a.held⟩ ⟨cells, n.facts⟩))
      return
  let resume (args args' xs xs' : List Nat) : M Nat :=
    arrive ⟨root, src + 1, tgt + 1, held, held'⟩
      ⟨bind n.cells args args' xs xs' ((List.range xs.length).map (n.fresh + ·)), n.facts⟩
  match row, row' with
  | some (.op lib _ args brs), some (.op lib' _ args' brs') =>
    if lib == lib' && brs.length == brs'.length then
      if let some cs := reads n.cells args args' then
        if let some d := x.decl lib then
          let mut next := #[]
          for ((br, br'), b) in (brs.zip brs').zipIdx do
            let l := d.learn cs n.facts n.fresh b br.2.length
            next := next.push (← arrive ⟨root, br.1, br'.1, held, held'⟩
              ⟨bind n.cells args args' br.2 br'.2 l.1, l.2 ++ n.facts⟩)
          settle (.op next.toList)
          return
  | some (.call entry ps args xs), some (.call entry' ps' args' xs') =>
    if let some cs := reads n.cells args args' then
      if xs.length == xs'.length then
        if partner[entry]? == some entry' then
          if let some enter ← rootFor entry entry' ps ps' then
            settle (.call enter (← resume args args' xs xs'))
            return
        else if let some item ← replace x entry ps entry' ps' cs n.facts then
          settle (.swap item (← resume args args' xs xs'))
          return
        else if !(partner.any fun _ e => e == entry') then
          throw s!"OBL-IMPROVE: no law allows the call at {x.site s.key}"
  | some (.ret args), some (.ret args') =>
    if held.isEmpty && held'.isEmpty then
      if (reads n.cells args args').isSome then
        settle .ret
        return
      throw s!"OBL-IMPROVE: different results at {x.site s.key}"
  | _, _ => pure ()
  -- Values that only one side moves. Open a call only when the other side is not at one.
  let opens : Option Row → Bool | some (.call ..) => true | _ => false
  if !opens row then if ← moveOld then return
  if !opens row' then if ← moveNew then return
  if ← moveOld then return
  if ← moveNew then return
  throw s!"OBL-IMPROVE: the programs differ at {x.site s.key}"

private def far : Int := 10 ^ 15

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

/-- The gain of a gas statement on each branch, as `Decl.pays` counts it. -/
private def gain (s : Spot) (b : Nat) : Int :=
  match x.old.listing.rows[s.key.src]?, x.new.listing.rows[s.key.tgt]? with
  | some (.op lib site _ _), some (.op _ site' _ _) =>
    let k : Int := x.old.tariff.amount site
    let k' : Int := x.new.tariff.amount site'
    match x.decl lib with
    | some (.known .withdraw) => if b == 0 then k - k' else 0
    | some (.known .refund) => k' - k
    | _ => 0
  | _, _ => 0

/-- What a node needs before it moves. -/
private def need (s : Spot) : Option Int :=
  match x.old.listing.rows[s.key.src]?, x.new.listing.rows[s.key.tgt]?, s.tag with
  | some (.op lib site _ _), some (.op _ site' _ _), .op _ =>
    match x.decl lib with
    | some (.known .withdraw) =>
      some ((x.new.tariff.amount site' : Int) - x.old.tariff.amount site)
    | some (.syscall _) => some 0
    | _ => none
  | _, _, _ => none

/-- A refused place and the calls that were replaced on the way to it. -/
structure Refusal where
  /-- Missing gas. -/
  short : Int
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
def plan : Except String Plan := do
  let old := x.old.sierra; let new := x.new.sierra
  let mut partner : Std.HashMap Nat Nat := {}
  let starts : Std.HashMap Nat Nat := new.funcs.foldl (fun m f => m.insert f.id f.entry) {}
  for f in old.funcs do
    if let some e := starts[f.id]? then partner := partner.insert f.entry e
  let walk : M (List Nat) := do
    let mut ends := #[]
    for (f, f') in x.old.listing.funcs.zip x.new.listing.funcs do
      let some i ← rootFor f.1 f'.1 f.2 f'.2 | throw "OBL-IMPROVE: arity of an entry point"
      ends := ends.push i
    repeat
      let w ← get
      let some i := w.queue.back? | break
      set { w with queue := w.queue.pop }
      step x partner i
    return ends.toList
  let (ends, w) ← walk.run {}
  let spots := w.spots
  let rank ← ranks spots fun | .left n => some n | _ => none
  let rank' ← ranks spots fun | .right n | .regain n => some n | _ => none
  -- The least gain from the entry of each activation, with calls summarized by their least gain.
  let mut dist : Array Int := Array.replicate spots.size far
  let mut gains : Array Int := Array.replicate w.roots.size far
  let mut callers : Array (Array Nat) := Array.replicate w.roots.size #[]
  let mut queue := w.roots
  let mut visits := Array.replicate spots.size 0
  for r in w.roots do dist := dist.set! r 0
  for i in [0:spots.size] do
    if let .call enter _ := spots[i]!.tag then
      callers := callers.modify spots[enter]!.key.root (·.push i)
  repeat
    let some i := queue.back? | break
    queue := queue.pop
    let s := spots[i]!
    let d := dist[i]!
    visits := visits.modify i (· + 1)
    if visits[i]! > 5000 then
      throw s!"OBL-IMPROVE: a loop can cost more at {x.site s.key}"
    let edges : List (Nat × Int) := match s.tag with
      | .op next => next.zipIdx.map fun (n, b) => (n, d + gain x s b)
      | .call enter resume =>
        let g := gains[spots[enter]!.key.root]!
        if g ≥ far / 2 then [] else [(resume, d + g)]
      | .swap _ resume => [(resume, d)]
      | .left n | .right n => [(n, d)]
      | .regain n => [(n, d + match x.new.listing.rows[s.key.tgt]? with
        | some (.op _ site _ _) => (x.new.tariff.amount site : Int)
        | _ => 0)]
      | .ret => []
    if s.tag == .ret && d < gains[s.key.root]! then
      gains := gains.set! s.key.root d
      queue := queue ++ callers[s.key.root]!.filter fun c => dist[c]! < far / 2
    for (n, v) in edges do
      if v < dist[n]! then
        dist := dist.set! n v
        queue := queue.push n
  -- The least amount at the entry of each activation.
  let mut base : Array Int := Array.replicate w.roots.size far
  let mut inside : Array (Array (Nat × Nat)) := Array.replicate w.roots.size #[]
  for i in [0:spots.size] do
    if let .call enter _ := spots[i]!.tag then
      if dist[i]! < far / 2 then
        inside := inside.modify spots[i]!.key.root (·.push (i, spots[enter]!.key.root))
  let mut todo := #[]
  for e in ends do
    base := base.set! spots[e]!.key.root 0
    todo := todo.push spots[e]!.key.root
  let mut rounds := 0
  repeat
    let some r := todo.back? | break
    todo := todo.pop
    rounds := rounds + 1
    if rounds > 200 * w.roots.size + 1000 then throw "OBL-IMPROVE: recursive calls can cost more"
    for (i, c) in inside[r]! do
      let v := base[r]! + dist[i]!
      if v < base[c]! then
        base := base.set! c v
        todo := todo.push c
  let mut refusals := #[]
  let mut nodes := #[]
  let entryRoots := ends.map fun e => spots[e]!.key.root
  for i in [0:spots.size] do
    let s := spots[i]!
    let r := s.key.root
    let live := dist[i]! < far / 2 && base[r]! < far / 2
    let here := if live then base[r]! + dist[i]! else far
    let exit := min far (base[r]! + gains[r]!)
    let owner := (old.funcs.foldl (init := (0, 0)) fun best f =>
      if f.entry ≤ s.key.src && best.1 ≤ f.entry then (f.entry, f.id) else best).2
    let bound := match s.tag with
      | .ret => if entryRoots.contains r then some 0 else none
      | _ => need x s
    if live then
      if let some n := bound then
        if here < n then refusals := refusals.push ⟨n - here, x.site s.key, owner⟩
    nodes := nodes.push {
      src := s.key.src, tgt := s.key.tgt, cells := s.know.cells, held := s.key.held
      held' := s.key.held', facts := s.know.facts, tag := s.tag, here, exit
      rank := rank[i]!, rank' := rank'[i]! }
  return { nodes, swaps := w.swaps, entries := ends, refusals }

end HairyCairoChecker.Improve
