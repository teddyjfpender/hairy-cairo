import HairyCairoChecker.Same.Join

/-! # Functions with the same code

Nothing here is trusted. Two functions that differ only in the numbers of their statements, variables
and callees need no search: both programs make the same move at every step, and every variable of one
holds what its partner holds. `Twins.add` writes this down as a graph, with one or two nodes for each
statement of the functions and of everything they call. The checker tests the graph like any other. -/

namespace HairyCairoChecker.Same

open HairyCairoSpec.Same (Ex Places Node Go Deal Tag Decl alone news)
open HairyCairoSpec.Simulation (Listing)

/-- A graph with the first node for each pair of functions in it, by the entry statements. -/
structure Twins where
  /-- The nodes. -/
  nodes : Array Node := #[]
  /-- The ways in which pairs of functions return. -/
  posts : Array (List Deal) := #[]
  /-- The first nodes. -/
  first : Std.HashMap (Nat × Nat) Nat := {}
deriving Inhabited

/-- Two functions to compare, and the node that calls them. -/
private structure Callees where
  node : Nat
  entry : Nat
  entry' : Nat
  params : List Nat
  params' : List Nat
  /-- The number of results. -/
  width : Nat

/-- Where a move of both programs leads. The move is at position `slot` in the tag of `node`. -/
private structure Target where
  node : Nat
  slot : Nat
  src : Nat
  tgt : Nat
  old : Places
  new : Places

private def nowhere : Go := ⟨0, none⟩

private def aim (slot : Nat) (g : Go) : Tag → Tag
  | .op gs => .op (gs.set slot g)
  | .left gs => .left (gs.set slot g)
  | .right gs => .right (gs.set slot g)
  | .call e gs => .call e (gs.set slot g)
  | t => t

/-- One pair of functions. The calls in it come back with it. -/
private def Twins.body (decl : Nat → Option Decl) (p q : Listing) (t : Twins) (c : Callees) :
    Option (Twins × List Callees) := do
  guard (c.params.length == c.params'.length)
  let post := t.posts.size
  -- Statements only lead to later ones, so the moves of one program alone come to an end.
  let node (src tgt : Nat) (old new : Places) : Node :=
    { src, tgt, old, new, held := [], held' := [], known := [], tag := .op []
      rank := p.rows.size - src, rank' := q.rows.size - tgt, post }
  let named (ps : Places) : Places := ps.zipIdx.map fun (v, k) => (v.1, .atom k)
  let es := news 0 c.params.length
  let first := t.nodes.size
  let mut nodes := t.nodes.push
    (node c.entry c.entry' (HairyCairoSpec.Same.params c.params es) (HairyCairoSpec.Same.params c.params' es))
  let mut seen : Std.HashMap (Nat × Nat) Nat := .insert {} (c.entry, c.entry') first
  let mut calls : List Callees := []
  let mut todo := [first]
  repeat
    let i :: rest := todo | break
    todo := rest
    let n ← nodes[i]?
    let mut targets : List Target := []
    match ← p.rows[n.src]?, ← q.rows[n.tgt]? with
    | .ret args, .ret _ =>
      let es ← n.old.reads args
      nodes := nodes.modify i ({ · with tag := .ret ⟨0, some es.toArray⟩ })
    | .call entry params args xs, .call entry' params' args' xs' =>
      let es ← n.old.reads args
      let rs := news n.fresh xs.length
      nodes := nodes.modify i ({ · with tag := .call ⟨0, some es.toArray⟩ [nowhere] })
      calls := { node := i, entry, entry', params, params', width := xs.length } :: calls
      targets := [⟨i, 0, n.src + 1, n.tgt + 1, n.old.bind args xs rs, n.new.bind args' xs' rs⟩]
    | row, row' =>
      if let some as := alone decl p n.src [] n.old [] then
        -- The first program moves, and what its branch says decides the branch of the second one.
        let size := nodes.size
        nodes := nodes.modify i ({ · with tag := .left ((List.range as.length).map (⟨size + ·, none⟩)) })
        for a in as do
          let [b] ← alone decl q n.tgt [] n.new a.known | failure
          targets := ⟨nodes.size, 0, a.to, b.to, a.places, b.places⟩ :: targets
          nodes := nodes.push { node a.to n.tgt a.places n.new with known := a.known, tag := .right [nowhere] }
      else
        let (.op lib _ args brs, .op _ _ args' brs') := (row, row') | failure
        let d ← decl lib
        let es ← n.old.reads args
        nodes := nodes.modify i ({ · with tag := .op (brs.map fun _ => nowhere) })
        for ((br, br'), k) in (brs.zip brs').zipIdx do
          let rs ← d.binds es n.fresh br.2.length
          targets := ⟨i, k, br.1, br'.1, n.old.bind args br.2 rs, n.new.bind args' br'.2 rs⟩ :: targets
    for a in targets do
      let j := seen[(a.src, a.tgt)]?.getD nodes.size
      if j == nodes.size then
        guard (a.old.length == a.new.length)
        nodes := nodes.push (node a.src a.tgt (named a.old) (named a.new))
        seen := seen.insert (a.src, a.tgt) j
        todo := j :: todo
      let there ← nodes[j]?
      let sub ← there.old.mapM fun v => a.old.lookup v.1
      nodes := nodes.modify a.node fun n => { n with tag := aim a.slot ⟨j, some sub.toArray⟩ n.tag }
  let plain := news 0 c.width
  return (⟨nodes, t.posts.push [⟨plain, plain, []⟩], t.first.insert (c.entry, c.entry') first⟩, calls)

/-- Add two functions with the same code and all that they call, and give their first node. No answer
means that the code is not the same. -/
def Twins.add (decl : Nat → Option Decl) (p q : Listing) (t : Twins) (f f' : Nat × List Nat) (width : Nat) :
    Option (Twins × Nat) := do
  let mut t := t
  let mut calls : Array Callees := #[]
  let mut todo : List Callees := [⟨0, f.1, f'.1, f.2, f'.2, width⟩]
  repeat
    let c :: rest := todo | break
    todo := rest
    if t.first.contains (c.entry, c.entry') then continue
    let (more, inner) ← t.body decl p q c
    t := more
    calls := calls ++ inner
    todo := inner ++ todo
  let mut nodes := t.nodes
  for c in calls do
    let first ← t.first[(c.entry, c.entry')]?
    nodes := nodes.modify c.node fun n => { n with tag := match n.tag with
      | .call g gs => .call { g with to := first } gs
      | tag => tag }
  return ({ t with nodes }, ← t.first[(f.1, f'.1)]?)

end HairyCairoChecker.Same
