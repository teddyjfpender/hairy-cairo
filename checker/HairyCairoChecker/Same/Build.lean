import Std.Data.TreeMap
import HairyCairoChecker.Same.Twin

/-! # Find a graph that shows the same behaviour

Nothing here is trusted. The search runs both functions on expressions. Each program first makes all moves
that it can make alone. If both wait at a branch, a call or an operation that they must make
together, the search picks one of these:

* a branch that depends on known values may be taken by one program first. The other one finds the
  outcome in what is known;
* two functions that are called at the same time are compared once, for a relation of their arguments,
  and the calls stay calls. The search finds in which ways the two return. For functions that call
  themselves it starts from a guess and repeats until the guess holds. The first guess is that both
  return the same and nothing more is known. If that is not enough for the callers, a second search
  collects the ways to return, with the variants and the constants in them;
* a call that has no partner is entered. If the search fails and there were calls of functions that only
  read, a last search enters these too.

Paths that meet at the same two statements continue as one. The first place where the search cannot go
on is the obstacle that a report names. -/

namespace HairyCairoChecker.Same

open HairyCairoChecker.V1
open HairyCairoSpec.Improve (Opened)
open HairyCairoSpec.Same (Ex Known Places Node Go Deal Tag Alone alone)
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
  /-- The operations of a function, with everything it calls, that no program can run alone. -/
  effects : Std.HashMap Nat (Std.HashSet Nat)
  /-- Functions that a program can run alone and that read the state, themselves or in a call. -/
  readers : Std.HashSet Nat

/-- The statements of a function in the order of a walk, with its callees and its operations. The hash leaves out the
numbers of variables and statements and what is called. -/
private def body (l : Listing) (entry : Nat) (params : List Nat) : UInt64 × Array Nat × List Nat := Id.run do
  let mut vars : Std.HashMap Nat Nat := {}
  let mut seen : Std.HashMap Nat Nat := {}
  let mut calls := #[]
  let mut libs := []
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
      libs := lib :: libs
      for (_, xs) in brs do vars := bind vars xs
      todo := brs.map (·.1) ++ todo
    | none => h := mixHash h 5
  return (h, calls, libs)

private def calls (alone reads : Nat → Bool) (l : Listing) (funcs : List (Nat × List Nat)) : Calls := Id.run do
  let mut bodies : Std.HashMap Nat (UInt64 × Array Nat × List Nat) := {}
  for (e, ps) in funcs do bodies := bodies.insert e (body l e ps)
  let mut digest : Std.HashMap Nat UInt64 := bodies.fold (fun m e b => m.insert e b.1) {}
  for _ in [0:24] do
    digest := bodies.fold (init := {}) fun m e b =>
      m.insert e (b.2.1.foldl (fun h c => mixHash h (digest.getD c 0)) b.1)
  let mut loops : Std.HashSet Nat := {}
  let mut reach := {}
  let mut effects := {}
  let mut readers := {}
  for (e, _) in funcs do
    let mut seen : Std.HashSet Nat := {}
    let mut todo := (bodies.getD e (0, #[], [])).2.1
    let mut libs : Std.HashSet Nat := .ofList (bodies.getD e (0, #[], [])).2.2
    repeat
      let some c := todo.back? | break
      todo := todo.pop
      if seen.contains c then continue
      seen := seen.insert c
      let (_, more, own) := bodies.getD c (0, #[], [])
      todo := todo ++ more
      libs := libs.insertMany own
    if seen.contains e then loops := loops.insert e
    let own := libs.filter (!alone ·)
    effects := effects.insert e own
    if own.isEmpty && libs.any reads then readers := readers.insert e
    reach := reach.insert e (seen.fold (fun s c => s.insert (digest.getD c 0)) {})
  return ⟨digest, loops, reach, effects, readers⟩

/-- What the builder needs of both programs. -/
structure Guide where
  /-- The first program. -/
  old : Calls
  /-- The second program. -/
  new : Calls

/-- Look at all functions of both programs. -/
def Ready.guide {p q : Sierra} (x : Ready p q) : Guide :=
  let funcs (r : Sierra) := r.funcs.map fun f => (f.entry, f.params.map (·.1))
  let alone (lib : Nat) : Bool := match x.decl lib with
    | some (.sure ..) | some .refund => true
    | _ => false
  let reads (lib : Nat) : Bool := match x.decl lib with
    | some (.sure cursors _ hidden) => hidden < cursors
    | _ => false
  ⟨calls alone reads x.old (funcs p), calls alone reads x.new (funcs q)⟩

/-! ## The walk -/

/-- Why the search stopped. -/
structure Obstacle where
  /-- Statement of the first program. -/
  old : Nat
  /-- Statement of the second program. -/
  new : Nat
  /-- What is in the way. -/
  reason : String
  /-- What both programs hold there. -/
  state : Option State := none
  /-- The first operand of the two operations that is not known to be equal. -/
  differs : Option (Ex × Ex) := none
  /-- One way to get there: statements of both programs, the last ones first. It helps a reader to
  find the source line, because a statement of the library has none. -/
  path : List (Nat × Nat) := []
deriving Inhabited

private def Obstacle.at (old new : Nat) (reason : String) : Obstacle := { old, new, reason }

/-- The callers that a program returns to, from the outside in, and then its statement. Every move
goes forward, and statements inside a call come before the statement where it resumes. -/
private abbrev Stand := List Nat

private def before : Stand → Stand → Ordering
  | [], [] => .eq
  | [], _ => .gt
  | _, [] => .lt
  | a :: as, b :: bs => (compare a b).then (before as bs)

private def order (a b : Stand × Stand) : Ordering := (before a.1 b.1).then (before a.2 b.2)

/-- The results of two calls that both panic, where only the data of the panics differ. -/
private def panicking (ks : Known) (es es' : List Ex) : Option (List Ex × List Ex × Array Ex) := do
  let data (e : Ex) : Option Ex := match ks.settled e with
    | .app (.result (.fn (.init 1 1)) 0) (.cons x .nil) => some x
    | .lit (.variant 1 v) => some (.lit v)
    | _ => none
  let x ← es.getLast? >>= data
  let x' ← es'.getLast? >>= data
  guard (ks.equals es.dropLast es'.dropLast)
  let n := es.length - 1
  let out (k : Nat) := (List.range n).map Ex.atom ++ [.app (.result (.fn (.init 1 1)) 0) (.list [.atom k])]
  return (out n, out (n + 1), (es.dropLast ++ [x, x']).toArray)

/-- What a pair of functions is asked: two functions and how their arguments are related. -/
private structure Query where
  entry : Nat
  entry' : Nat
  args : List Ex
  args' : List Ex
  /-- See `Work.precise`. -/
  precise : Bool
  /-- See `Work.inside`. -/
  inside : Bool
deriving BEq, Hashable

/-- A pair of functions that is or was compared. -/
private structure Pair where
  /-- Its position in the table of ways to return. -/
  post : Nat
  /-- Its first node. -/
  first : Nat
  /-- All its paths are done. -/
  done : Bool

private structure Work where
  nodes : Array Node := #[]
  posts : Array (List Deal) := #[]
  pairs : Std.HashMap Query Pair := {}
  /-- Finished queries, in order. -/
  done : Array Query := #[]
  /-- Pairs in progress whose guess was used. -/
  used : Std.HashSet Nat := {}
  /-- Pairs of functions that did not work out. -/
  bad : Std.HashMap (Nat × Nat) Obstacle := {}
  /-- The same with the arguments, for all entry points. -/
  failed : Std.HashMap Query Obstacle := {}
  /-- Nodes that the search may still make. -/
  left : Nat := 0
  /-- Collect the results of functions that call themselves, without the guess that they are equal. -/
  precise : Bool := false
  /-- Enter the functions that only read. The results of a call have new names, so a caller does not see
  that the state is the same after it, and that a later read gives what an earlier one gave. -/
  inside : Bool := false
  /-- Such a function was compared as a call. -/
  readers : Bool := false
  /-- That guess was the answer for some functions. Later entry points use them too. -/
  guessed : Bool := false

private abbrev M := ExceptT Obstacle (StateM Work)

/-- Nodes for one pair of entry points. -/
private def limit : Nat := 300000

/-- A state that a move leads to, with the place for its node in the tag of the move. -/
private structure Arrival where
  node : Nat
  slot : Nat
  state : State

private abbrev Queue := Std.TreeMap (Stand × Stand) (Array Arrival) order

/-- The longest path that an obstacle keeps. -/
private def longest : Nat := 400

/-- The way to node `i`, the last statements first. `via` has the node before each node. -/
private def trail (nodes : Array Node) (via : Std.HashMap Nat Nat) (i : Nat) : List (Nat × Nat) := Id.run do
  let mut out := #[]
  let mut at_ := i
  for _ in [0:longest] do
    let some n := nodes[at_]? | break
    out := out.push (n.src, n.tgt)
    let some next := via[at_]? | break
    at_ := next
  return out.toList

private def stand (pc : Nat) (held : Opened) : Stand := (pc :: held.map (·.1)).reverse

private def Queue.arrive (q : Queue) (a : Arrival) : Queue :=
  q.alter (stand a.state.src a.state.held, stand a.state.tgt a.state.held') fun as =>
    some ((as.getD #[]).push a)

/-- A libfunc, for a report. -/
private def label (names : Nat → Option Term) : Option Row → String
  | some (.op lib ..) => match names lib with
    | some (.decl g _) => g
    | _ => "an unknown operation"
  | some (.call ..) => "a call"
  | some (.ret _) => "a return"
  | _ => "nothing"

private def Tag.goes : Tag → List Go
  | .op gs | .left gs | .right gs => gs
  | .call g gs => g :: gs
  | .ret _ => []

private def Tag.aim (slot : Nat) (g : Go) : Tag → Tag
  | .op gs => .op (gs.set slot g)
  | .left gs => .left (gs.set slot g)
  | .right gs => .right (gs.set slot g)
  | .call e gs => .call e (gs.set slot g)
  | t => t

variable {p q : Sierra}

/-- What one program can do next. -/
private inductive Turn where
  /-- One move alone. -/
  | go (a : Alone)
  /-- A branch that is not known. -/
  | fork (index : Ex) (as : List Alone)
  /-- A call. -/
  | call (entry : Nat) (enter : Option Alone)
  /-- Nothing alone. -/
  | stop

private def turn (row : Option Row) (as : Option (List Alone)) : Turn :=
  match row, as with
  | some (.call entry ..), as => .call entry (as.bind (·.head?))
  | _, some [a] => .go a
  | _, some (a :: as) => .fork ((a.known.head?.map (·.1)).getD .nil) (a :: as)
  | _, _ => .stop

/-- The two statements do the same. Then the programs go on together, so that paths which meet again have
the same values in both. -/
private def alike : Option Row → Option Row → Bool
  | some (.op lib ..), some (.op lib' ..) => lib == lib'
  | some (.skip _), some (.skip _) => true
  | some (.ret _), some (.ret _) => true
  | _, _ => false

/-- The state after a move of one program alone. -/
private def State.after (s : State) (second : Bool) (forked : Bool) (a : Alone) : State :=
  let news := a.known.filter fun x => x.1 matches .app .. | .atom _
  let fresh := news.filter fun x => (s.known.decide x.1).isNone
  let pending := if forked then news.map (fun x => (x, second)) ++ s.pending
    else s.pending.filter fun x => x.2 == second || !news.any (·.1 == x.1.1)
  -- After a branch of the first program the second one goes on until it has decided a branch too, but not
  -- out of its function.
  let lead := if second then s.lead && s.chosen && news.isEmpty && s.held'.length ≤ a.held.length else forked
  let s := { s with known := fresh ++ s.known, pending, lead, chosen := lead && (forked || s.chosen) }
  let s := if second then { s with tgt := a.to, new := a.places, held' := a.held }
    else { s with src := a.to, old := a.places, held := a.held }
  -- New values come first.
  { s with big := s.big || (a.places.take 16).any (·.2.overgrown) }

/-- All atoms of `as` occur in `bs`. -/
private def within (as bs : List Ex) : Bool :=
  let atoms (es : List Ex) : List Ex := (es.foldl (fun s e => parts e s) ({} : Std.HashSet Ex)).toList.filter (· matches .atom _)
  let there := atoms bs
  (atoms as).all there.contains

/-- It only takes structs and enums apart or builds them. Where one of two functions computes more than
that on the results of the other one, its caller does the same later, and both have to be entered. -/
private def formed (fuel : Nat) (e : Ex) : Bool :=
  match fuel, e with
  | fuel + 1, .app (.result (.fn f) _) xs => (match f with
    | .build _ | .split _ | .init .. | .pick _ | .not => true
    | _ => false) && xs.args.all (formed fuel)
  | _, .app .. => false
  | _, _ => true

private def shiftFact (fresh : Nat) (x : Ex × Nat) : Ex × Nat := ((x.1.sub (HairyCairoSpec.Same.aside fresh)).1, x.2)

/-- What one program still has to find out. -/
private def State.waiting (s : State) : UInt64 := hash (s.pending.map fun x => (x.1.1.code, x.1.2, x.2))

/-- The variants of the variables whose variant is known. -/
private def State.variants (s : State) : UInt64 :=
  let of (ps : Places) := ps.filterMap fun p => match p.2 with
    | .app (.result (.fn (.init _ k)) _) _ => some (p.1, k)
    | _ => none
  hash (of s.old, of s.new)

/-- The constants that variables hold. -/
private def State.constants (s : State) : UInt64 :=
  let of (ps : Places) := ps.filterMap fun p => match p.2 with
    | .lit _ => some (p.1, p.2.code)
    | _ => none
  hash (of s.old, of s.new)

private def split (key : State → UInt64) (as : Array Arrival) : Array (UInt64 × Array Arrival) :=
  as.foldl (init := #[]) fun groups a =>
    let h := key a.state
    match groups.findIdx? (·.1 == h) with
    | some i => groups.modify i fun x => (x.1, x.2.push a)
    | none => groups.push (h, #[a])

mutual

/-- One node with its moves. -/
private def step (x : Ready p q) (g : Guide) (fuel : Nat) (post : Nat) (top : Bool) (i : Nat) (s : State)
    (queue : Queue) : M Queue := do
  let fuel + 1 := fuel | throw (.at s.src s.tgt "calls are nested too deeply")
  let stop {α : Type} (reason : String) : M α := throw (.at s.src s.tgt reason)
  let settle (tag : Tag) : M Unit := modify fun w => { w with nodes := w.nodes.modify i ({ · with tag }) }
  let row := x.old.rows[s.src]?
  let row' := x.new.rows[s.tgt]?
  let nowhere : Go := ⟨0, none⟩
  let move (second forked : Bool) (as : List Alone) : M Queue := do
    let gs := as.map fun _ => nowhere
    settle (if second then .right gs else .left gs)
    return (as.zipIdx).foldl (init := queue) fun q (a, k) => q.arrive ⟨i, k, s.after second forked a⟩
  let enter (second : Bool) (entry : Nat) (a : Option Alone) : M Queue := do
    let some a := a | stop "a call that cannot be followed"
    -- A recursive function may end soon on known values.
    if (if second then g.new else g.old).loops.contains entry && 12 < (a.held.filter (·.1 == (a.held.headD default).1)).length then
      stop "only one program calls this recursive function here"
    if a.held.length > 60 then stop "calls are nested too deeply"
    move second false [a]
  let t := turn row (alone x.decl x.old s.src s.held s.old s.known)
  let t' := turn row' (alone x.decl x.new s.tgt s.held' s.new s.known)
  -- Paths that meet again before the second program follows lose what the programs have in common.
  if s.lead then
    if let .go a := t' then return ← move true false [a]
  if let .go a := t then
    let lead := t' matches .go _ && alike row row'
    settle (.left [nowhere])
    return queue.arrive ⟨i, 0, { s.after false false a with lead }⟩
  if let .go a := t' then return ← move true false [a]
  match t, t' with
  | .fork e as, .fork e' as' =>
    if e != e' && s.pending.any (!·.2) && !s.pending.any (·.2) then move true true as'
    else move false true as
  | .fork _ as, .stop => move false true as
  | .stop, .fork _ as => move true true as
  | .fork _ as, .call entry a => if g.new.loops.contains entry then move false true as else enter true entry a
  | .call entry a, .fork _ as => if g.old.loops.contains entry then move true true as else enter false entry a
  | .call entry a, .stop => enter false entry a
  | .stop, .call entry a => enter true entry a
  | .call entry a, .call entry' a' =>
    let loop := g.old.loops.contains entry
    let loop' := g.new.loops.contains entry'
    let h := g.old.digest.getD entry 0
    let h' := g.new.digest.getD entry' 1
    if loop && !loop' then return ← enter true entry' a'
    if loop' && !loop then return ← enter false entry a
    if !loop && g.old.readers.contains entry && g.new.readers.contains entry' then
      if (← get).inside then return ← enter false entry a
      modify fun w => { w with readers := true }
    if h != h' && !loop then
      if (g.new.reach.getD entry' {}).contains h then return ← enter true entry' a'
      if (g.old.reach.getD entry {}).contains h' then return ← enter false entry a
      -- Functions that ask for different things do not match. The one that asks for more is a wrapper.
      let e := g.old.effects.getD entry {}
      let e' := g.new.effects.getD entry' {}
      let more := e.any (!e'.contains ·)
      let more' := e'.any (!e.contains ·)
      if more || more' then
        if e.isEmpty then return ← enter false entry a
        if e'.isEmpty then return ← enter true entry' a'
        if more' && !more then return ← enter true entry' a'
        return ← enter false entry a
      -- Without operations, only equal arguments say that two functions belong together.
      if e.isEmpty then
        let args (r : Option Row) (ps : Places) := match r with
          | some (.call _ _ args _) => ps.reads args
          | _ => none
        if args row s.old != args row' s.new then return ← enter false entry a
    let (some (.call _ ps args xs), some (.call _ ps' args' xs')) := (row, row') | stop "unreachable"
    let some es := s.old.reads args | stop "a call that cannot be followed"
    let some es' := s.new.reads args' | stop "a call that cannot be followed"
    let (as, as', sub) := relate es es' (call := true)
    let found : Except Obstacle Pair ← ExceptT.lift
      (compare x g fuel ⟨entry, entry', as, as', (← get).precise, (← get).inside⟩ ps ps' (xs.length, xs'.length) false).run
    -- If one program returns something that the other one does not, the call has to be entered.
    let posts := (← get).posts
    let useful (r : Pair) : Bool :=
      loop || ((posts[r.post]?.getD []).all fun d => within d.old d.new && within d.new d.old &&
        (d.old == d.new || d.old.all (formed depth) && d.new.all (formed depth)))
    let found : Except Obstacle Pair := do
      let r ← found
      if useful r then return r
      throw (.at entry entry' "two functions that do not match")
    match found with
    | .ok r =>
      let deals := (← get).posts[r.post]?.getD []
      let some n := (← get).nodes[i]? | stop "unreachable"
      let shift (es : List Ex) := es.map fun e => (e.sub (HairyCairoSpec.Same.aside n.fresh)).1
      settle (.call ⟨r.first, some sub⟩ (deals.map fun _ => nowhere))
      return deals.zipIdx.foldl (init := queue) fun queue (d, k) => queue.arrive ⟨i, k, { s with
        src := s.src + 1, tgt := s.tgt + 1
        old := s.old.bind args xs (shift d.old), new := s.new.bind args' xs' (shift d.new)
        known := d.known.map (shiftFact n.fresh) ++ s.known
        -- Both callers still have to look at the results.
        pending := (d.known.map (shiftFact n.fresh)).flatMap (fun x =>
          (if within [x.1] (shift d.old) then [(x, true)] else []) ++
          (if within [x.1] (shift d.new) then [(x, false)] else [])) ++ s.pending }⟩
    | .error why =>
      if (← get).left == 0 then throw why
      if loop then throw why
      enter false entry a
  | .stop, .stop => match row, row' with
    | some (.op lib _ args brs), some (.op lib' _ args' brs') =>
      let some d := x.decl lib | stop s!"{label x.merged.name row} is not covered"
      let some d' := x.decl lib' | stop s!"{label x.merged.name row'} is not covered"
      unless lib == lib' || (d == .withdraw && d' == d) do
        stop s!"different operations: {label x.merged.name row} and {label x.merged.name row'}"
      let some es := s.old.reads args | stop s!"unknown operands of {label x.merged.name row}"
      let some es' := s.new.reads args' | stop s!"unknown operands of {label x.merged.name row}"
      unless s.known.equals es es' do
        throw { old := s.src, new := s.tgt, reason := s!"other operands of {label x.merged.name row}"
                differs := (es.zip es').find? fun (e, e') => !s.known.equals [e] [e'] }
      let some n := (← get).nodes[i]? | stop "unreachable"
      settle (.op (brs.map fun _ => nowhere))
      let mut queue := queue
      for ((br, br'), k) in (brs.zip brs').zipIdx do
        let some rs := d.binds es n.fresh br.2.length | stop s!"{label x.merged.name row} is not covered"
        queue := queue.arrive ⟨i, k, { s with src := br.1, tgt := br'.1
                                              old := s.old.bind args br.2 rs, new := s.new.bind args' br'.2 rs }⟩
      return queue
    | some (.ret args), some (.ret args') =>
      let some es := s.old.reads args | stop "unknown results"
      let some es' := s.new.reads args' | stop "unknown results"
      let equal := s.known.equals es es'
      let panic := if top && !equal then panicking s.known es es' else none
      if top && !equal then
        if panic.isNone then stop "the proof cannot show that both return the same"
        if !x.scope.quiet then stop "both panic, and the proof cannot show that the data of the panic are the same"
      let known := (← get).posts[post]?.getD []
      let plain := (List.range es.length).map Ex.atom
      let (as, as', sub) := panic.getD (relate es es' (!top && known.length < 8 && !known.any (·.old == plain)))
      -- Ways to return differ also in what is known about the results, if there are not too many.
      let facts := if top || known.length ≥ 8 then [] else about sub s.known
      let d : Deal := ⟨as, as', facts⟩
      match known.findIdx? fun e => e.old == d.old && e.new == d.new && (e.known.isEmpty || e.known == facts) with
      | some k => settle (.ret ⟨k, some sub⟩)
      | none =>
        if known.length ≥ 12 then stop "too many different results"
        modify fun w => { w with posts := w.posts.modify post (· ++ [d]) }
        settle (.ret ⟨known.length, some sub⟩)
      return queue
    | _, _ => stop s!"different operations: {label x.merged.name row} and {label x.merged.name row'}"
  | _, _ => stop "unreachable"

/-- All paths of a pair of functions. -/
private def explore (x : Ready p q) (g : Guide) (fuel : Nat) (post : Nat) (top : Bool) (start : State) : M Unit := do
  let fuel + 1 := fuel | throw (.at start.src start.tgt "calls are nested too deeply")
  let mut queue : Queue := ({} : Queue).insert ([], []) #[⟨0, 0, start⟩]
  let mut first := true
  let mut via : Std.HashMap Nat Nat := {}
  repeat
    let some (k, as) := queue.minEntry? | break
    queue := queue.erase k
    -- Paths that know different things that one program still has to find out stay apart, if they are few.
    let mut groups := split (fun s => mixHash s.waiting (mixHash s.variants s.constants)) as
    if groups.size > 8 then groups := split (fun s => mixHash s.waiting s.variants) as
    if groups.size > 8 then groups := split State.waiting as
    if groups.size > 8 then groups := #[(0, as)]
    for (_, as) in groups do
      let (s, subs) := join (as.map (·.state))
      let i := (← get).nodes.size
      if (← get).left == 0 then throw (.at s.src s.tgt "the comparison grows too large")
      let n : Node := { src := s.src, tgt := s.tgt, old := s.old, new := s.new, held := s.held
                        held' := s.held', known := s.known, tag := .op [], rank := 0, rank' := 0, post }
      modify fun w => { w with left := w.left - 1, nodes := w.nodes.push n }
      unless first do
        if let some a := as[0]? then via := via.insert i a.node
        for (a, k) in as.zipIdx do
          modify fun w => { w with nodes := w.nodes.modify a.node fun n =>
            { n with tag := Tag.aim a.slot ⟨i, subs[k]?.join⟩ n.tag } }
      first := false
      let before := via
      queue ← tryCatch (step x g fuel post top i s queue) fun why => do
        let path := (why.path ++ trail (← get).nodes before i).take longest
        throw { why with state := why.state.or (some s), path }

/-- Compare two functions for a relation of their arguments. -/
private def compare (x : Ready p q) (g : Guide) (fuel : Nat) (k : Query) (ps ps' : List Nat)
    (widths : Nat × Nat) (top : Bool) : M Pair := do
  let fuel + 1 := fuel | throw (.at k.entry k.entry' "calls are nested too deeply")
  if let some r := (← get).pairs[k]? then
    unless r.done do modify fun w => { w with used := w.used.insert r.post }
    return r
  if !top then
    if let some why := (← get).bad[(k.entry, k.entry')]? then throw why
    if let some why := (← get).failed[k]? then
      modify fun w => { w with bad := w.bad.insert (k.entry, k.entry') why }
      throw why
  -- A function that calls itself with values that keep growing has no common relation.
  let open_ := (← get).pairs.fold (init := 0) fun n q r =>
    if !r.done && q.entry == k.entry && q.entry' == k.entry' then n + 1 else n
  if open_ > 4 then throw (.at k.entry k.entry' "the arguments of a recursive function keep growing apart")
  let post := (← get).posts.size
  let alike : Deal := let es := (List.range widths.1).map Ex.atom; ⟨es, es, []⟩
  let guess := if widths.1 == widths.2 && g.old.loops.contains k.entry && !k.precise then [alike] else []
  modify fun w => { w with posts := w.posts.push guess }
  let since := (← get).done.size
  let size := (← get).nodes.size
  let forget : M Unit := modify fun w =>
    { w with pairs := (w.done.extract since w.done.size).foldl (·.erase ·) w.pairs, done := w.done.extract 0 since }
  let start : State := { src := k.entry, tgt := k.entry', old := HairyCairoSpec.Same.params ps k.args
                         new := HairyCairoSpec.Same.params ps' k.args' }
  let mut known := guess
  for round in [0:7] do
    let first := (← get).nodes.size
    modify fun w => { w with pairs := w.pairs.insert k ⟨post, first, false⟩, used := w.used.erase post }
    let result : Except Obstacle Unit ← ExceptT.lift (explore x g fuel post top start).run
    let w ← get
    let used := w.used.contains post
    match result with
    | .error why =>
      if used then forget
      if (← get).done.size == since then modify fun w => { w with nodes := w.nodes.shrink size }
      if used && round == 0 && !guess.isEmpty then
        known := []
        modify fun w => { w with posts := w.posts.set! post [] }
        continue
      -- Does it fail for the next entry point too? Not if it ran into a guess or into the limit.
      let open_ := w.pairs.fold (init := false) fun b q r => b || (!r.done && q != k && w.used.contains r.post)
      modify fun w => { w with
        pairs := w.pairs.erase k
        bad := if top then w.bad else w.bad.insert (k.entry, k.entry') why
        failed := if top || open_ || w.left == 0 then w.failed else w.failed.insert k { why with state := none } }
      throw why
    | .ok () =>
      let now := w.posts[post]?.getD []
      if !used || now.length == known.length then
        let r : Pair := ⟨post, first, true⟩
        modify fun w => { w with pairs := w.pairs.insert k r, done := w.done.push k
                                 guessed := w.guessed || (round == 0 && !guess.isEmpty) }
        return r
      forget
      if round == 0 && !guess.isEmpty then
        known := []
        modify fun w => { w with posts := w.posts.set! post [] }
      else known := now
  let why : Obstacle := .at k.entry k.entry' "the results of a recursive function are not understood"
  modify fun w => { w with pairs := w.pairs.erase k, bad := w.bad.insert (k.entry, k.entry') why }
  throw why

end

/-! ## All entry points -/

/-- The nodes that can be reached from `firsts`, with new numbers. -/
private def Work.graph (w : Work) (firsts : Array Nat) : Graph × Array Nat := Id.run do
  let mut number : Array (Option Nat) := Array.replicate w.nodes.size none
  let mut out : Array Nat := #[]
  for f in firsts do
    let mut todo := [f]
    repeat
      let i :: rest := todo | break
      todo := rest
      if number[i]?.join.isSome || i ≥ w.nodes.size then continue
      number := number.set! i (some out.size)
      out := out.push i
      todo := (Tag.goes w.nodes[i]!.tag).map (·.to) ++ todo
  let to (g : Go) : Go := { g with to := (number[g.to]?.join).getD 0 }
  let nodes := out.map fun i =>
    let n := w.nodes[i]!
    { n with rank := w.nodes.size - i, rank' := w.nodes.size - i, tag := match n.tag with
      | .op gs => .op (gs.map to)
      | .left gs => .left (gs.map to)
      | .right gs => .right (gs.map to)
      | .call g gs => .call (to g) (gs.map to)
      | .ret g => .ret g }
  return (⟨nodes, w.posts⟩, firsts.map fun f => (number[f]?.join).getD 0)

/-- The search for one pair of entry points. -/
private def attempt (x : Ready p q) (g : Guide) (f f' : SFunc) : StateM Work (Except Obstacle Nat) := do
  let ps := f.params.map (·.1)
  let ps' := f'.params.map (·.1)
  if ps.length != ps'.length then
    return .error (.at f.entry f'.entry "the functions take different numbers of arguments")
  let es := HairyCairoSpec.Same.news 0 ps.length
  let search (precise inside : Bool) : StateM Work (Except Obstacle Pair) := do
    modify fun w => { w with bad := {}, precise, inside }
    (compare x g 600 ⟨f.entry, f'.entry, es, es, precise, inside⟩ ps ps' (0, 0) true).run
  modify fun w => { w with left := limit }
  match ← search false false with
  | .ok r => return .ok r.first
  | .error why =>
    -- The first obstacle is the one to report: the other searches look at more ways at once.
    if (← get).guessed then
      if let .ok r ← search true false then return .ok r.first
    if (← get).readers then
      if let .ok r ← search false true then return .ok r.first
    return .error why

/-- The answer for two functions. -/
inductive Answer (x : Ready p q) (f f' : SFunc) where
  /-- The checker accepted this graph, so `same_sound` applies. -/
  | same (graph : Graph) (first : Nat) (nodes : x.nodesOk graph = true)
      (entry : x.entryOk graph f f' first = true)
  /-- No graph was found. This says nothing about the behaviour. -/
  | undecided (why : Obstacle)

private def rejected (f f' : SFunc) : Obstacle := .at f.entry f'.entry "the checker rejects the graph"

/-- Compare pairs of functions with the search. One graph serves all pairs that it can follow. If the
checker does not accept it, each pair gets a graph of its own. -/
private def searched (x : Ready p q) (g : Guide) (pairs : List (SFunc × SFunc)) :
    List ((f : SFunc × SFunc) × Answer x f.1 f.2) := Id.run do
  let mut w : Work := {}
  let mut found := #[]
  for (f, f') in pairs do
    let (r, w') := (attempt x g f f').run w
    w := w'
    found := found.push ((f, f'), r)
  let firsts := found.filterMap fun (_, r) => r.toOption
  let (graph, numbers) := w.graph firsts
  if h : x.nodesOk graph = true then
    let mut out := #[]
    let mut k := 0
    for (f, r) in found do
      match r with
      | .ok _ =>
        let first := numbers[k]?.getD 0
        k := k + 1
        if e : x.entryOk graph f.1 f.2 first = true then out := out.push ⟨f, .same graph first h e⟩
        else out := out.push ⟨f, .undecided (rejected f.1 f.2)⟩
      | .error why => out := out.push ⟨f, .undecided why⟩
    return out.toList
  return found.toList.map fun (f, r) => ⟨f, match r with
    | .error why => .undecided why
    | .ok i =>
      let (graph, numbers) := w.graph #[i]
      let first := numbers[0]?.getD 0
      if h : x.nodesOk graph = true then
        if e : x.entryOk graph f.1 f.2 first = true then .same graph first h e
        else .undecided (rejected f.1 f.2)
      else
        let bad := graph.nodes.find? fun n =>
          !HairyCairoSpec.Same.Node.ok x.decl x.old x.new graph.posts graph.nodes n
        .undecided ((bad.map fun n => { rejected f.1 f.2 with old := n.src, new := n.tgt }).getD (rejected f.1 f.2))⟩

/-- Pairs of functions with the same code. No answer leaves the pair to the search. -/
private def twins (x : Ready p q) (g : Guide) (pairs : List (SFunc × SFunc)) :
    List ((f : SFunc × SFunc) × Option (Answer x f.1 f.2)) := Id.run do
  let mut t : Twins := {}
  let mut found := #[]
  for (f, f') in pairs do
    let equal := g.old.digest[f.entry]? == g.new.digest[f'.entry]?
    let made := if equal then
      t.add x.decl x.old x.new (f.entry, f.params.map (·.1)) (f'.entry, f'.params.map (·.1)) f.rets.length else none
    t := (made.map (·.1)).getD t
    found := found.push ((f, f'), made.map (·.2))
  let graph : Graph := ⟨t.nodes, t.posts⟩
  if h : x.nodesOk graph = true then
    return found.toList.map fun (f, first) => ⟨f, first.bind fun first =>
      if e : x.entryOk graph f.1 f.2 first = true then some (.same graph first h e) else none⟩
  return found.toList.map fun (f, _) => ⟨f, none⟩

/-- Compare pairs of functions. Only functions whose code changed, or something that they call, need the
search. -/
def answers (x : Ready p q) (g : Guide) (pairs : List (SFunc × SFunc)) :
    List ((f : SFunc × SFunc) × Answer x f.1 f.2) := Id.run do
  let quick := twins x g pairs
  let mut rest := searched x g ((quick.filter (·.2.isNone)).map (·.1))
  let mut out := #[]
  for ⟨f, a⟩ in quick do
    match a, rest with
    | some a, _ => out := out.push ⟨f, a⟩
    | none, r :: more =>
      out := out.push r
      rest := more
    | none, [] => out := out.push ⟨f, .undecided (rejected f.1 f.2)⟩
  return out.toList

end HairyCairoChecker.Same
