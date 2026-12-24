import Std.Data.TreeMap
import HairyCairoChecker.Same.Know
import HairyCairoChecker.Same.Verdict

/-! # Find a graph that shows the same behaviour

Nothing here is trusted. The builder walks both functions in step. Each program first makes all
moves that it can make alone: it moves values, builds and takes apart known structs, matches on
known variants and enters calls that the other program has inlined. Where neither can, both have to
run the same operation. The first place where they do not is the obstacle that a report names. -/

namespace HairyCairoChecker.Same

open HairyCairoChecker.V1
open HairyCairoChecker.Improve (Know)
open HairyCairoSpec.Improve
open HairyCairoSpec.Simulation (Row Listing)

/-! ## Functions of one program -/

/-- What the builder knows about the functions of one program, by entry statement. -/
structure Calls where
  /-- Equal for functions with the same body, whose calls have the same bodies too. -/
  digest : Std.HashMap Nat UInt64
  /-- Functions that can reach themselves. -/
  loops : Std.HashSet Nat
  /-- The digests of everything that a function reaches. -/
  reach : Std.HashMap Nat (Std.HashSet UInt64)

/-- The statements of a function in the order of a walk, with its callees. The hash leaves out the
numbers of variables and statements and what is called. -/
private def body (l : Listing) (entry : Nat) (params : List Nat) : UInt64 × Array Nat := Id.run do
  let mut vars : Std.HashMap Nat Nat := {}
  let mut seen : Std.HashMap Nat Nat := {}
  let mut calls := #[]
  let mut h : UInt64 := 7
  for v in params do
    vars := vars.insert v vars.size
  h := mixHash h (hash params.length)
  let mut todo := [entry]
  repeat
    let pc :: rest := todo | break
    todo := rest
    if let some k := seen[pc]? then
      h := mixHash h (hash (1, k))
      continue
    seen := seen.insert pc seen.size
    let bind (vars : Std.HashMap Nat Nat) (xs : List Nat) :=
      xs.foldl (fun m x => m.insert x m.size) vars
    match l.rows[pc]? with
    | some (.skip to) => todo := to :: todo
    | some (.ret args) => h := mixHash h (hash (2, args.map (vars[·]?)))
    | some (.call to ps args xs) =>
      h := mixHash h (hash (3, args.map (vars[·]?), xs.length))
      calls := calls.push to
      let _ := ps
      vars := bind vars xs
      todo := (pc + 1) :: todo
    | some (.op lib _ args brs) =>
      h := mixHash h (hash (4, lib, args.map (vars[·]?), brs.map (·.2.length)))
      for (_, xs) in brs do vars := bind vars xs
      todo := brs.map (·.1) ++ todo
    | none => h := mixHash h 5
  return (h, calls)

private def calls (l : Listing) (funcs : List (Nat × List Nat)) : Calls := Id.run do
  let mut bodies : Std.HashMap Nat (UInt64 × Array Nat) := {}
  for (e, ps) in funcs do bodies := bodies.insert e (body l e ps)
  let mut digest : Std.HashMap Nat UInt64 := bodies.fold (fun m e b => m.insert e b.1) {}
  for _ in [0:24] do
    digest := bodies.fold (init := {}) fun m e b =>
      m.insert e (b.2.foldl (fun h c => mixHash h (digest.getD c 0)) b.1)
  let mut loops : Std.HashSet Nat := {}
  let mut reach := {}
  for (e, _) in funcs do
    let mut seen : Std.HashSet Nat := {}
    let mut todo := (bodies.getD e (0, #[])).2
    repeat
      let some c := todo.back? | break
      todo := todo.pop
      if seen.contains c then continue
      seen := seen.insert c
      todo := todo ++ (bodies.getD c (0, #[])).2
    if seen.contains e then loops := loops.insert e
    reach := reach.insert e (seen.fold (fun s c => s.insert (digest.getD c 0)) {})
  return ⟨digest, loops, reach⟩

/-- What the builder needs of both programs. -/
structure Guide where
  /-- The first program. -/
  old : Calls
  /-- The second program. -/
  new : Calls

/-- Look at all functions of both programs. -/
def Ready.guide {p q : Sierra} (x : Ready p q) : Guide :=
  let funcs (r : Sierra) := r.funcs.map fun f => (f.entry, f.params.map (·.1))
  ⟨calls x.old (funcs p), calls x.new (funcs q)⟩

/-! ## The walk -/

/-- How much the search tries to share. -/
structure Plan where
  /-- Calls of equal functions stay calls. -/
  keep : Bool
  /-- Paths that meet share their continuation although they know different things. -/
  meet : Bool
  /-- One program may run a function before the other one does. The names of all results are kept
  until then. -/
  ahead : Bool

/-- Why the walk stopped. -/
structure Obstacle where
  /-- Statement of the first program. -/
  old : Nat
  /-- Statement of the second program. -/
  new : Nat
  /-- What is in the way. -/
  reason : String
deriving Inhabited

private structure Key where
  root : Nat
  src : Nat
  tgt : Nat
  held : Opened
  held' : Opened
  shape : UInt64
deriving BEq, Hashable, Inhabited

private structure Spot where
  key : Key
  know : Know
  tag : Tag := .ret
deriving Inhabited

/-- Where a place comes in the order of both programs. Every move goes forward. -/
private abbrev Rank := Nat × List Nat × List Nat × Nat

/-- Statements inside a call come before the statement where it resumes. -/
private def before : List Nat → List Nat → Ordering
  | [], [] => .eq
  | [], _ => .gt
  | _, [] => .lt
  | a :: as, b :: bs => (compare a b).then (before as bs)

private def order (a b : Rank) : Ordering :=
  (compare a.1 b.1).then <| (before a.2.1 b.2.1).then <| (before a.2.2.1 b.2.2.1).then <|
    compare a.2.2.2 b.2.2.2

private structure Work where
  spots : Array Spot := #[]
  index : Std.HashMap Key Nat := {}
  roots : Std.HashMap (Nat × Nat) Nat := {}
  queue : Std.TreeMap Rank Nat order := {}
  done : Array Nat := #[]

private abbrev M := StateT Work (Except Obstacle)

private def key (plan : Plan) (k : Know) : UInt64 :=
  if plan.meet then shape k else hash (k.old, k.new, k.names.map fun x => (x.1, digest x.2))

private def limit : Nat := 200000

private def arrive (plan : Plan) (root src tgt : Nat) (held held' : Opened) (know : Know) : M Nat := do
  let know := trim plan.ahead know
  let key : Key := ⟨root, src, tgt, held, held', key plan know⟩
  let w ← get
  match w.index[key]? with
  | none =>
    let i := w.spots.size
    if i ≥ limit then throw ⟨src, tgt, "the comparison grows too large"⟩
    let rank : Rank := (root, (src :: held.map (·.1)).reverse, (tgt :: held'.map (·.1)).reverse, i)
    set { w with
      spots := w.spots.push { key, know }
      index := w.index.insert key i
      queue := w.queue.insert rank i }
    return i
  | some i =>
    let some s := w.spots[i]? | throw ⟨src, tgt, "unreachable"⟩
    set { w with spots := w.spots.set! i { s with know := meet plan.ahead s.know know } }
    return i

private def startOf (plan : Plan) (entry entry' : Nat) (ps ps' : List Nat) : M Nat := do
  if let some i := (← get).roots[(entry, entry')]? then return i
  let i ← arrive plan (← get).roots.size entry entry' [] [] ⟨params ps, params ps', [], []⟩
  modify fun w => { w with roots := w.roots.insert (entry, entry') i }
  return i

/-- A libfunc, for a report. -/
private def label (names : Nat → Option Term) : Option Row → String
  | some (.op lib ..) => match names lib with
    | some (.decl g _) => g
    | _ => "an unknown operation"
  | some (.call ..) => "a call"
  | some (.ret _) => "a return"
  | _ => "nothing"

variable {p q : Sierra}

private def step (x : Ready p q) (g : Guide) (plan : Plan) (i : Nat) : M Unit := do
  let some s := (← get).spots[i]? | throw ⟨0, 0, "unreachable"⟩
  let ⟨root, src, tgt, held, held', _⟩ := s.key
  let stop {α : Type} (reason : String) : M α := throw ⟨src, tgt, reason⟩
  let n : Node := { s.know with src, tgt, held, held', tag := .ret, here := [], exit := [], rank := 0, rank' := 0 }
  let settle (tag : Tag) : M Unit :=
    modify fun w => { w with spots := w.spots.modify i fun s => { s with tag := tag } }
  let row := x.old.rows[src]?
  let row' := x.new.rows[tgt]?
  let moveOld : M Bool := do
    let some a := alone x.decl x.old src held n.old n.names n.facts n.fresh | return false
    settle (.left (← arrive plan root a.to tgt a.held held' ⟨a.places, n.new, a.facts ++ n.facts, a.names ++ n.names⟩))
    return true
  let moveNew : M Bool := do
    let some a := alone x.decl x.new tgt held' n.new n.names n.facts n.fresh | return false
    settle (.right (← arrive plan root src a.to held a.held ⟨n.old, a.places, a.facts ++ n.facts, a.names ++ n.names⟩))
    return true
  let isCall : Option Row → Option Nat
    | some (.call entry ..) => some entry
    | _ => none
  if let some (_, a) := regains x.decl x.old src held n.old then
    settle (.forgo (← arrive plan root a.to tgt a.held held' ⟨a.places, n.new, n.facts, n.names⟩))
    return
  if let some (_, a) := regains x.decl x.new tgt held' n.new then
    settle (.regain (← arrive plan root src a.to held a.held ⟨n.old, a.places, n.facts, n.names⟩))
    return
  -- A function that the other program has not run yet waits for it.
  let waits (names : Names) (ps : Places) : Option Row → Bool
    | some (.op lib _ args [(_, xs)]) => match x.decl lib >>= (·.head lib), ps.reads args with
      | some (k, h), some cs => h.sure (xs.length - k) &&
        !(names.any (·.2.knows h (xs.length - k) (Ex.list ((cs.drop k).map names.of))))
      | _, _ => false
    | _ => false
  let late := waits n.names n.old row
  let late' := waits n.names n.new row'
  if (isCall row).isNone && !late then if ← moveOld then return
  if (isCall row').isNone && !late' then if ← moveNew then return
  if plan.ahead then
    -- Unless both run the same function on the same values, the first one to wait goes ahead.
    let same := match row, row' with
      | some (.op lib _ args _), some (.op lib' _ args' _) =>
        lib == lib' && n.old.reads args == n.new.reads args'
      | _, _ => false
    unless same do
      if late then if ← moveOld then return
      if late' then if ← moveNew then return
  let both (args args' : List Nat) : Option (List Nat) := do
    let cs ← n.old.reads args
    if n.new.reads args' == some cs then some cs else none
  let enter (old : Bool) (entry : Nat) : M Unit := do
    if (if old then g.old else g.new).loops.contains entry then
      stop "only one program calls this recursive function here"
    unless ← (if old then moveOld else moveNew) do stop "a call that cannot be followed"
  match row, row' with
  | some (.call entry ps args xs), some (.call entry' ps' args' xs') =>
    let loop := g.old.loops.contains entry
    let loop' := g.new.loops.contains entry'
    let h := g.old.digest.getD entry 0
    let h' := g.new.digest.getD entry' 1
    let values := both args args'
    if values.isSome && xs.length == xs'.length && ps.length == ps'.length &&
        ((loop && loop') || (plan.keep && h == h')) then
      let rs := (List.range xs.length).map (n.fresh + ·)
      let first ← startOf plan entry entry' ps ps'
      settle (.call first (← arrive plan root (src + 1) (tgt + 1) held held'
        ⟨n.old.bind args xs rs, n.new.bind args' xs' rs, n.facts, n.names⟩))
    else if loop && loop' then stop "a recursive function gets other arguments"
    else if loop then enter false entry'
    else if loop' then enter true entry
    else if ((g.new.reach.getD entry' {}).contains h) && h != h' then enter false entry'
    else enter true entry
  | some (.call entry ..), _ => enter true entry
  | _, some (.call entry' ..) => enter false entry'
  | some (.op lib _ args brs), some (.op lib' _ args' brs') =>
    let some d := x.decl lib | stop s!"{label x.merged.name row} is not covered"
    let some d' := x.decl lib' | stop s!"{label x.merged.name row'} is not covered"
    unless lib == lib' || ((d matches .known _) && d' == d) do
      stop s!"different operations: {label x.merged.name row} and {label x.merged.name row'}"
    let some cs := both args args' |
      stop s!"other operands of {label x.merged.name row}"
    let mut next := #[]
    for ((br, br'), b) in (brs.zip brs').zipIdx do
      let l := d.learn cs n.facts n.fresh b br.2.length
      next := next.push (← arrive plan root br.1 br'.1 held held'
        ⟨n.old.bind args br.2 l.1, n.new.bind args' br'.2 l.1, l.2 ++ n.facts,
          d.names lib cs n.names n.fresh br.2.length ++ n.names ++ d.forms cs n.names b n.fresh⟩)
    settle (.op next.toList)
  | some (.ret args), some (.ret args') =>
    unless held.isEmpty && held'.isEmpty do stop "a return that cannot be followed"
    if (both args args').isNone then stop "different results"
    settle .ret
  | _, _ => stop s!"different operations: {label x.merged.name row} and {label x.merged.name row'}"

/-- A graph and its first node. -/
structure Graph where
  /-- The nodes. -/
  nodes : Array Node
  /-- The node of the two functions. -/
  first : Nat

/-- Walk both functions. -/
def build (x : Ready p q) (g : Guide) (plan : Plan) (f f' : SFunc) : Except Obstacle Graph := do
  let walk : M Nat := do
    let first ← startOf plan f.entry f'.entry (f.params.map (·.1)) (f'.params.map (·.1))
    repeat
      let some (r, i) := (← get).queue.minEntry? | break
      modify fun w => { w with queue := w.queue.erase r, done := w.done.push i }
      step x g plan i
    return first
  let (first, w) ← walk.run {}
  let mut rank := Array.replicate w.spots.size 0
  let mut rank' := Array.replicate w.spots.size 0
  for i in w.done.reverse do
    match w.spots[i]!.tag with
    | .left n | .forgo n => rank := rank.set! i (rank[n]! + 1)
    | .right n | .regain n => rank' := rank'.set! i (rank'[n]! + 1)
    | _ => pure ()
  let nodes := w.spots.mapIdx fun i s =>
    { src := s.key.src, tgt := s.key.tgt, old := s.know.old, new := s.know.new, held := s.key.held
      held' := s.key.held', facts := s.know.facts, names := s.know.names, tag := s.tag
      here := [], exit := [], rank := rank[i]!, rank' := rank'[i]! }
  return ⟨nodes, first⟩

/-- The searches, in order. -/
def plans : List Plan := [⟨true, true, false⟩, ⟨false, true, false⟩, ⟨true, true, true⟩, ⟨false, true, true⟩, ⟨true, false, false⟩]

/-- The answer for two functions. -/
inductive Answer (x : Ready p q) (f f' : SFunc) where
  /-- The checker accepted this graph, so `same_sound` applies. -/
  | same (nodes : Array Node) (first : Nat) (proof : x.accepts f f' nodes first = true)
  /-- No graph was found. This says nothing about the behaviour. -/
  | undecided (why : Obstacle)

/-- Compare two functions. -/
def compare (x : Ready p q) (g : Guide) (f f' : SFunc) : Answer x f f' := Id.run do
  let mut first : Option Obstacle := none
  for plan in plans do
    match build x g plan f f' with
    | .ok r =>
      if h : x.accepts f f' r.nodes r.first then return .same r.nodes r.first h
      let bad := r.nodes.find? fun n =>
        !Node.ok x.decl x.old x.new .none .none #[] #[] r.nodes n
      first := first.or (bad.map fun n => ⟨n.src, n.tgt, "the checker rejects the graph"⟩)
    | .error e => first := first.or (some e)
  return .undecided (first.getD ⟨f.entry, f'.entry, "the checker rejects the graph"⟩)

end HairyCairoChecker.Same
