import HairyCairoSpec.Improve.Lead
import HairyCairoSpec.Improve.Line
import HairyCairoSpec.Improve.Names
import HairyCairoSpec.Improve.Reserve

/-!
# The checker for improvements

An untrusted producer supplies a graph. Each node pairs a statement of the old program with one of
the new program and gives the class of the value of each variable on both sides, what is known
about the classes, the calls that only one side has opened, and how much gas the new
program is ahead. `accepts` checks every node locally, and
`accepted` proves once that an accepted graph is an improvement of the whole program, for all
inputs, budgets, builtin prices, hosts and provers.
-/

namespace HairyCairoSpec.Improve

open HairyCairoSpec.EndToEnd
open HairyCairoSpec.Simulation (Row Listing)

/-! ## The witness -/

/-- An activation and a variable. The running activation is 0 and its caller is 1. -/
abbrev Slot := Nat × Nat

/-- Variables of one program and the classes of their values. Variables with the same class are
equal, also across the two programs. -/
abbrev Places := List (Slot × Nat)

/-- Where the callers of calls that only one side has opened resume, and their results. -/
abbrev Opened := List (Nat × List Nat)

/-- The proposed move, with the nodes that follow. -/
inductive Tag where
  /-- The same operation, with a node for each branch. -/
  | op (next : List Nat)
  /-- The same call. -/
  | call (enter resume : Nat)
  /-- A call of another function, by an entry of the table of replacements. -/
  | swap (item resume : Nat)
  /-- Both return. -/
  | ret
  /-- The old program moves alone. -/
  | left (next : Nat)
  /-- The new program moves alone. -/
  | right (next : Nat)
  /-- The new program gets a refund that the old one does not have. -/
  | regain (next : Nat)
  /-- The old program runs `n` statements and the new one `n'`, with the same outcome. -/
  | line (n n' next : Nat)
deriving DecidableEq, Repr, Inhabited

/-- One pair of places. -/
structure Node where
  /-- Statement of the old program. -/
  src : Nat
  /-- Statement of the new program. -/
  tgt : Nat
  /-- Variables of the old program. -/
  old : Places
  /-- Variables of the new program. -/
  new : Places
  /-- Calls that only the old program has opened. -/
  held : Opened
  /-- Calls that only the new program has opened. -/
  held' : Opened
  /-- What is known. -/
  facts : Facts
  /-- How values came about. -/
  names : Names
  /-- What happens next. -/
  tag : Tag
  /-- The new wallet is ahead by at least this here. -/
  here : Lead
  /-- And by at least this at the return. -/
  exit : Lead
  /-- Bounds the moves of the old program alone. -/
  rank : Nat
  /-- Bounds the moves of the new program alone. -/
  rank' : Nat
deriving Repr, Inhabited

/-- The price of each gas statement: a solved amount and a count for each builtin with its own
price, which the operating system fixes at run time. -/
structure Tariff where
  /-- Solved amount. -/
  amount : Nat → Nat
  /-- Uses of each priced builtin. -/
  tokens : Nat → List Nat

/-- The price at a statement when the builtins cost `π`. -/
def Tariff.price (t : Tariff) (π : Nat → Nat) (site : Nat) : Nat :=
  t.amount site + ((t.tokens site).zipIdx.map fun x => x.1 * π x.2).sum

/-- The price before the prices of the builtins are known. -/
def Tariff.cost (t : Tariff) (site : Nat) : Lead :=
  (t.amount site : Int) :: (t.tokens site).map fun (n : Nat) => (n : Int)

private theorem Lead.rest_tokens (π : Nat → Nat) : ∀ (i : Nat) (us : List Nat),
    Lead.rest π i (us.map fun (n : Nat) => (n : Int)) = ((us.zipIdx i).map fun x => x.1 * π x.2).sum
  | _, [] => rfl
  | i, u :: us => by
    simp only [List.map_cons, Lead.rest, List.zipIdx_cons, List.sum_cons, rest_tokens π (i + 1) us]
    push_cast; rfl

theorem Tariff.cost_worth (t : Tariff) (π : Nat → Nat) (site : Nat) :
    (t.cost site).worth π = t.price π site := by
  simp only [cost, price, Lead.worth, Lead.rest_tokens]; push_cast; rfl

/-- A proved equality between two functions without gas, host and loops. It holds where the ranges
`pre` hold for the arguments and the arguments in `same` are equal. A law without a proof cannot
be written down. -/
structure Law where
  /-- What the old function computes. -/
  old : Dec
  /-- What the new function computes. -/
  new : Dec
  /-- Number of results. -/
  results : Nat
  /-- Ranges by position of the argument. -/
  pre : List (Nat × Fact)
  /-- Equal arguments, by position. -/
  same : List (Nat × Nat)
  /-- The width of every leaf. -/
  wide : old.width results = true
  /-- Both compute the same, and get stuck on the same arguments. -/
  sound : ∀ ρ : Actuals, (∀ x ∈ pre, x.2.Holds (fun _ => .token) (ρ.at x.1)) →
    (∀ x ∈ same, ρ.at x.1 = ρ.at x.2) → old.eval ρ = new.eval ρ

/-- A replacement of the function at `entry` by the one at `entry'`. -/
structure Swap where
  /-- Old function. -/
  entry : Nat
  /-- Its parameters. -/
  params : List Nat
  /-- New function. -/
  entry' : Nat
  /-- Its parameters. -/
  params' : List Nat
  /-- Position in the library of laws. -/
  law : Nat
deriving DecidableEq, Repr, Inhabited

/-! ## The checks -/

/-- A variable that keeps its place while `args` are consumed and `xs` are bound. -/
def stays (args xs : List Nat) (x : Slot) : Bool := x.1 ≠ 0 ∨ (x.2 ∉ args ∧ x.2 ∉ xs)

/-- The places after the program binds results of the classes `rs` to `xs`. -/
def Places.bind (ps : Places) (args xs rs : List Nat) : Places :=
  (xs.zip rs).map (fun x => ((0, x.1), x.2)) ++ ps.filter fun p => stays args xs p.1

/-- The classes of operands. -/
def Places.reads (ps : Places) (args : List Nat) : Option (List Nat) :=
  args.mapM fun x => ps.lookup (0, x)

/-- Where a variable is after a call or a return that its program makes alone. -/
inductive Shift where
  /-- A call bound `args` to `params`. -/
  | enter (args params : List Nat)
  /-- A return bound `args` to `xs`. -/
  | leave (args xs : List Nat)

/-- The new place of a variable, if it is still live. -/
def Shift.slot : Shift → Slot → Option Slot
  | .enter args ps, (0, v) => match args.idxOf? v with
    | some i => ps[i]?.map (0, ·)
    | none => some (1, v)
  | .enter .., (d + 1, v) => some (d + 2, v)
  | .leave args xs, (0, v) => (args.idxOf? v).bind fun i => xs[i]?.map (0, ·)
  | .leave _ xs, (1, v) => if v ∈ xs then none else some (0, v)
  | .leave .., (d + 2, v) => some (d + 1, v)

/-- All places afterwards. -/
def Places.shift (ps : Places) (s : Shift) : Places :=
  ps.filterMap fun p => (s.slot p.1).map (·, p.2)

/-- The result of a silent move at a known statement. -/
structure Alone where
  /-- Next statement. -/
  to : Nat
  /-- Places of the program afterwards. -/
  places : Places
  /-- New names. -/
  names : Names
  /-- New facts. -/
  facts : Facts
  /-- The open calls afterwards. -/
  held : Opened

/-- The silent move of `p` at statement `i`. New classes start at `fresh`. -/
def alone (decl : Nat → Option Decl) (p : Listing) (i : Nat) (held : Opened) (ps : Places)
    (names : Names) (facts : Facts) (fresh : Nat) : Option Alone :=
  match p.rows[i]? with
  | some (.skip t) => some ⟨t, ps, [], [], held⟩
  | some (.op lib _ args [(t, xs)]) => do
    let d ← decl lib
    let cs ← ps.reads args
    let (rs, new, more) ← d.solo lib cs names facts fresh xs.length
    if rs.length = xs.length ∧ xs.Nodup then some ⟨t, ps.bind args xs rs, new, more, held⟩ else none
  | some (.call entry params args xs) =>
    if args.length = params.length ∧ params.Nodup ∧ (ps.reads args).isSome
    then some ⟨entry, ps.shift (.enter args params), [], [], (i + 1, xs) :: held⟩ else none
  | some (.ret args) => match held with
    | (pc, xs) :: held => if args.length = xs.length ∧ xs.Nodup ∧ (ps.reads args).isSome
        then some ⟨pc, ps.shift (.leave args xs), [], [], held⟩ else none
    | [] => none
  -- A match on a value that is known to be a variant has one way out.
  | some (.op lib _ args brs) => do
    let some (.known (.pick n)) := decl lib | none
    let [c] ← ps.reads args | none
    let (i, e) ← (names.of c).variant
    let (t, xs) ← brs[i]?
    let (r, new) := names.content fresh e
    if i < n ∧ xs.length = 1 ∧ xs.Nodup then some ⟨t, ps.bind args xs [r], new, [], held⟩ else none
  | _ => none

/-- The refund of `p` at statement `i`, with its site. The wallet moves, the values stay. -/
def regains (decl : Nat → Option Decl) (p : Listing) (i : Nat) (held : Opened) (ps : Places) :
    Option (Nat × Alone) :=
  match p.rows[i]? with
  | some (.op lib site args [(t, xs)]) => do
    let cs ← ps.reads args
    if decl lib = some (.known .refund) ∧ args.length = xs.length ∧ xs.Nodup
    then some (site, ⟨t, ps.bind args xs cs, [], [], held⟩) else none
  | _ => none

/-- One fact gives another, where `μ` renames the classes of the second. -/
def Fact.gives (μ : List (Nat × Nat)) : Fact → Fact → Bool
  | .low a b, .low a' b' | .high a b, .high a' b' => a' ≤ a ∧ b ≤ b'
  | .settles c m, .settles c' m' => μ.lookup c' = some c ∧ m ≤ m'
  | _, _ => false

/-- Classes at the same places. -/
def Ex.pairs : Ex → Ex → List (Nat × Nat)
  | .cls a, .cls b => [(a, b)]
  | .cons x y, .cons x' y' => x.pairs x' ++ y.pairs y'
  | .app _ _ _ x, .app _ _ _ y => x.pairs y
  | _, _ => []

/-- The class of a state that a class of a node stands for. Names give the classes that no
variable has. Nothing depends on how this is found. -/
def Node.match (n : Node) (old new : Places) (names : Names) : List (Nat × Nat) :=
  let μ := n.old.filterMap (fun t => (old.lookup t.1).map (t.2, ·)) ++
    n.new.filterMap fun t => (new.lookup t.1).map (t.2, ·)
  -- The content of a variant can be a class without a variable.
  let μ := n.names.foldl (init := μ) fun μ x => match x.2.variant, μ.lookup x.1 with
    | some (_, e), some c => match names.findSome? fun y => if y.1 = c then y.2.variant else none with
      | some (_, e') => (e.pairs e').foldl (init := μ) fun μ p =>
          if (μ.lookup p.1).isSome then μ else p :: μ
      | none => μ
    | _, _ => μ
  n.names.foldr (init := μ) fun x μ => match μ.lookup x.1 with
    | some _ => μ
    | none => match x.2.rename (μ.lookup ·) with
      | some e => match names.find? (·.2 = e) with
        | some y => (x.1, y.1) :: μ
        | none => μ
      | none => μ

/-- The places, facts and names of a state give those that node `n` claims. -/
def Node.fitsAt (n : Node) (old new : Places) (held held' : Opened) (facts : Facts) (names : Names) :
    Bool :=
  let μ := n.match old new names
  let places (ts ss : Places) := ts.all fun t => match μ.lookup t.2 with
    | some c => ss.contains (t.1, c)
    | none => false
  n.held = held ∧ n.held' = held' ∧ places n.old old ∧ places n.new new ∧
    (n.facts.all fun t => match μ.lookup t.1 with
      | some c => facts.any fun s => s.1 = c ∧ s.2.gives μ t.2
      | none => false) ∧
    n.names.all fun t => match μ.lookup t.1, t.2.rename (μ.lookup ·) with
      | some c, some e => names.gives c e
      | _, _ => false

/-- Classes with the name of an earlier class, and that class. -/
def Names.twins (ns : Names) : List (Nat × Nat) :=
  ns.filterMap fun x => match ns.find? (·.2 = x.2) with
    | some y => if y.1 = x.1 then none else some (x.1, y.1)
    | none => none

/-- One class of those with the same name. -/
def Names.one (ns : Names) (c : Nat) : Nat := (ns.twins.lookup c).getD c

/-- A fact about other classes. -/
def Fact.map (f : Nat → Nat) : Fact → Fact
  | .settles c m => .settles (f c) m
  | x => x

/-- `Node.fitsAt` after classes with the same name became one, so that it does not matter which of
them a side uses. -/
def Node.fits (n : Node) (old new : Places) (held held' : Opened) (facts : Facts) (names : Names) :
    Bool :=
  let twins := names.twins
  if twins.isEmpty then n.fitsAt old new held held' facts names else
  let f (c : Nat) := (twins.lookup c).getD c
  let places (ps : Places) := ps.map fun x => (x.1, f x.2)
  n.fitsAt (places old) (places new) held held' (facts.map fun x => (f x.1, x.2.map f))
    (names.map fun x => (f x.1, (x.2.rename (some <| f ·)).getD x.2))

/-- The places at the start of a function. -/
def params (ps : List Nat) : Places := ps.zipIdx.map fun x => ((0, x.1), x.2)

/-- The node of a function entry. Nothing is assumed about its arguments. -/
def Node.enters (n : Node) (entry entry' : Nat) (ps ps' : List Nat) : Bool :=
  n.src = entry ∧ n.tgt = entry' ∧ n.held = [] ∧ n.held' = [] ∧ n.facts = [] ∧
    n.names = [] ∧ n.old = params ps ∧ n.new = params ps' ∧ ps.Nodup ∧ ps'.Nodup ∧ ps.length = ps'.length

/-- All classes that the node names are below `n`. -/
def Node.below (x : Node) (n : Nat) : Bool :=
  x.old.all (·.2 < n) ∧ x.new.all (·.2 < n) ∧ (x.facts.all fun f => f.1 < n ∧ f.2.below n) ∧
    x.names.all fun e => e.1 < n ∧ e.2.under n

/-- One more than the largest class in it. -/
def Ex.top : Ex → Nat
  | .cls c => c + 1
  | .cons x y => max x.top y.top
  | .app _ _ _ x => x.top
  | _ => 0

/-- The first class that the node does not name. -/
def Node.fresh (x : Node) : Nat :=
  let places (ps : Places) (m : Nat) := ps.foldl (fun m p => max m (p.2 + 1)) m
  let facts := x.facts.foldl (fun m f => max m (match f.2 with
      | .settles c _ => max (f.1 + 1) (c + 1)
      | _ => f.1 + 1)) (places x.new (places x.old 0))
  x.names.foldl (fun m e => max m (max (e.1 + 1) e.2.top)) facts

/-- Classes and facts after a declaration. -/
def Decl.learn (d : Decl) (cs : List Nat) (fs : Facts) (fresh b n : Nat) : List Nat × Facts :=
  match d with
  | .known op => op.learn cs fs fresh b n
  | .function k => if cs.length < k then ((List.range n).map (fresh + ·), []) else
    (cs.take k ++ (List.range (n - k)).map (fresh + k + ·), [])
  | _ => ((List.range n).map (fresh + ·), [])

/-- `Act.Ready`. -/
def Decl.ready (args : List Nat) (brs : List (Nat × List Nat)) : Decl → Bool
  | .known .withdraw => match brs with
    | (_, xs) :: (_, ys) :: _ => min 2 args.length = xs.length ∧ min 2 args.length = ys.length
    | _ => false
  | .syscall widths => brs.map (·.2.length) = widths
  | _ => true

/-- `Act.Pays` for prices `k` and `k'`, whatever the builtins cost. -/
def Decl.pays (k k' r : Lead) (b : Nat) (r' : Lead) : Decl → Bool
  | .known .withdraw => k'.le (k.add r) ∧ r'.le (if b = 0 then (r.add k).sub k' else r)
  | .known .refund => r'.le ((r.add k').sub k)
  | .syscall _ => Lead.le [] r ∧ r'.le r
  | _ => r'.le r

section Check

variable (decl : Nat → Option Decl) (p q : Listing) (t t' : Tariff) (laws : Array Law)
  (swaps : Array Swap) (nodes : Array Node)

/-- The operations that the explorer may use. -/
def known (lib : Nat) : Option Op :=
  match decl lib with
  | some (.known op) => some op
  | _ => none

/-- Both functions have the trees of the law. -/
def Swap.ok (fuel : Nat) (s : Swap) : Bool :=
  match laws[s.law]? with
  | some l => tree (known decl) p fuel s.entry s.params = some l.old ∧
      tree (known decl) q fuel s.entry' s.params' = some l.new
  | none => false

/-- The law applies to arguments of the classes `cs`. -/
def Law.applies (l : Law) (cs : List Nat) (facts : Facts) : Bool :=
  (l.pre.all fun x => match cs[x.1]? with
    | some c => facts.any fun f => f.1 = c ∧ f.2.gives [] x.2
    | none => false) ∧
  l.same.all fun x => match cs[x.1]?, cs[x.2]? with
    | some c, some d => c = d
    | _, _ => false

/-- One branch of a common operation. -/
def Node.branch (n : Node) (d : Decl) (s s' : Nat) (lib : Nat) (args args' cs : List Nat)
    (b : Nat) (br br' : Nat × List Nat) (next : Nat) : Bool :=
  match nodes[next]? with
  | some m =>
    let l := d.learn cs n.facts n.fresh b br.2.length
    m.src = br.1 ∧ m.tgt = br'.1 ∧ br.2.length = br'.2.length ∧ br.2.Nodup ∧ br'.2.Nodup ∧
      n.exit.le m.exit ∧ d.pays (t.cost s) (t'.cost s') n.here b m.here ∧
      m.fits (n.old.bind args br.2 l.1) (n.new.bind args' br'.2 l.1) n.held n.held' (l.2 ++ n.facts)
        (d.names lib cs n.names n.fresh br.2.length ++ n.names)
  | none => false

/-- The node after a call. -/
def Node.resumes (n m : Node) (args args' xs xs' : List Nat) : Bool :=
  m.src = n.src + 1 ∧ m.tgt = n.tgt + 1 ∧ xs.length = xs'.length ∧ xs.Nodup ∧ xs'.Nodup ∧
    n.exit.le m.exit ∧
    let rs := (List.range xs.length).map (n.fresh + ·)
    m.fits (n.old.bind args xs rs) (n.new.bind args' xs' rs) n.held n.held' n.facts n.names

/-- The value of a class at the start of a line. -/
def Names.start (ns : Names) (c : Nat) : Sv :=
  match ns.find? fun x => x.1 = c ∧ x.2 matches .lit _ with
  | some (_, .lit v) => (Sv.ofVal v).getD (.param c)
  | _ => .param c

/-- The variables of the running activation at the start of a line. -/
def Places.vars (ps : Places) (ns : Names) : Vars :=
  ps.filterMap fun p => if p.1.1 = 0 then some (p.1.2, ns.start p.2) else none

/-- The value of a variable at the end of a line. -/
def Places.after (ps : Places) (ns : Names) (env : Vars) (x : Slot) : Option Sv :=
  if x.1 = 0 then env.find? x.2 else (ps.lookup x).map ns.start

/-- The bounds that the facts give. -/
def Facts.caps (fs : Facts) : Caps := fun c j => if j = 1 then (fs.high c).2 else (fs.low c).2

/-- The value has the property. -/
def Sv.has (cap : Caps) (fs : Facts) : Sv → Fact → Bool
  | .param c, f => fs.any fun x => x.1 = c ∧ x.2.gives [] f
  | .word t, .low 0 m => t.under cap (m + 1)
  | .cons (.word t) (.cons (.word _) .nil), .low 0 m => t.under cap (m + 1)
  | .cons (.word _) (.cons (.word t) .nil), .high 0 m => t.under cap (m + 1)
  | _, _ => false

/-- Both lines end in the values that node `m` claims. -/
def Node.lands (n m : Node) (env env' : Vars) : Bool :=
  let μ := m.old.filterMap (fun t => (n.old.after n.names env t.1).map (t.2, ·)) ++
    m.new.filterMap fun t => (n.new.after n.names env' t.1).map (t.2, ·)
  let same (c : Nat) (s : Option Sv) : Bool := (μ.lookup c).isSome ∧ μ.lookup c = s
  let origin (c : Nat) : Option Nat := match μ.lookup c with
    | some (.param d) => if d < n.fresh then some d else none
    | _ => none
  m.held = n.held ∧ m.held' = n.held' ∧
    (m.old.all fun t => same t.2 (n.old.after n.names env t.1)) ∧
    (m.new.all fun t => same t.2 (n.new.after n.names env' t.1)) ∧
    (m.facts.all fun t => match μ.lookup t.1 with
      | some s => s.has n.facts.caps n.facts t.2
      | none => false) ∧
    m.names.all fun t => match μ.lookup t.1, t.2 with
      | some (.param c), e => match e.rename origin with
        | some e => n.names.contains (c, e)
        | none => false
      | some s, .lit v => Sv.ofVal v = some s
      | _, _ => false

/-- The needs are the same. -/
def sameNeeds (xs ys : List Need) : Bool := (xs.all (· ∈ ys)) ∧ ys.all (· ∈ xs)

/-- One node. -/
def Node.ok (n : Node) : Bool :=
  n.below n.fresh &&
  match n.tag with
  | .op next => match p.rows[n.src]?, q.rows[n.tgt]? with
    | some (.op lib s args brs), some (.op lib' s' args' brs') =>
      match decl lib, n.old.reads args with
      | some d, some cs => (lib = lib' ∨ (d matches .known _ ∧ decl lib' = some d)) ∧
          n.new.reads args' = some cs ∧
          brs.length = brs'.length ∧ next.length = brs.length ∧ d.ready args brs ∧ d.ready args' brs' ∧
          (brs.zip (brs'.zip next)).zipIdx.all fun x =>
            n.branch t t' nodes d s s' lib args args' cs x.2 x.1.1 x.1.2.1 x.1.2.2
      | _, _ => false
    | _, _ => false
  | .call enter resume => match p.rows[n.src]?, q.rows[n.tgt]?, nodes[enter]?, nodes[resume]? with
    | some (.call entry ps args xs), some (.call entry' ps' args' xs'), some a, some m =>
      (n.old.reads args).isSome ∧ n.new.reads args' = n.old.reads args ∧ args.length = ps.length ∧
        a.enters entry entry' ps ps' ∧ n.resumes m args args' xs xs' ∧
        a.here.le n.here ∧ m.here.le ((n.here.sub a.here).add a.exit)
    | _, _, _, _ => false
  | .swap item resume => match p.rows[n.src]?, q.rows[n.tgt]?, swaps[item]?, nodes[resume]? with
    | some (.call entry ps args xs), some (.call entry' ps' args' xs'), some s, some m =>
      match laws[s.law]?, n.old.reads args with
      | some l, some cs => n.new.reads args' = some cs ∧ s.entry = entry ∧ s.params = ps ∧ s.entry' = entry' ∧ s.params' = ps' ∧
          args.length = ps.length ∧ args.length = ps'.length ∧ l.results = xs.length ∧
          l.applies cs n.facts ∧ n.resumes m args args' xs xs' ∧ m.here.le n.here
      | _, _ => false
    | _, _, _, _ => false
  | .ret => match p.rows[n.src]?, q.rows[n.tgt]? with
    | some (.ret args), some (.ret args') => (n.old.reads args).isSome ∧
        n.new.reads args' = n.old.reads args ∧ n.held = [] ∧ n.held' = [] ∧ n.exit.le n.here
    | _, _ => false
  | .left next => match alone decl p n.src n.held n.old n.names n.facts n.fresh, nodes[next]? with
    | some a, some m => m.src = a.to ∧ m.tgt = n.tgt ∧ m.rank < n.rank ∧ m.here.le n.here ∧
        n.exit.le m.exit ∧ m.fits a.places n.new a.held n.held' (a.facts ++ n.facts)
          (a.names ++ n.names)
    | _, _ => false
  | .right next => match alone decl q n.tgt n.held' n.new n.names n.facts n.fresh, nodes[next]? with
    | some a, some m => m.src = n.src ∧ m.tgt = a.to ∧ m.rank' < n.rank' ∧ m.here.le n.here ∧
        n.exit.le m.exit ∧ m.fits n.old a.places n.held a.held (a.facts ++ n.facts)
          (a.names ++ n.names)
    | _, _ => false
  | .regain next => match regains decl q n.tgt n.held' n.new, nodes[next]? with
    | some (s, a), some m => m.src = n.src ∧ m.tgt = a.to ∧ m.rank' < n.rank' ∧
        m.here.le (n.here.add (t'.cost s)) ∧ n.exit.le m.exit ∧
        m.fits n.old a.places n.held a.held n.facts n.names
    | _, _ => false
  | .line k k' next =>
    match Line.run (known decl) p n.facts.caps k ⟨n.src, n.old.vars n.names, []⟩,
        Line.run (known decl) q n.facts.caps k' ⟨n.tgt, n.new.vars n.names, []⟩, nodes[next]? with
    | some l, some l', some m => n.src ≠ l.pc ∧ n.tgt ≠ l'.pc ∧ m.src = l.pc ∧ m.tgt = l'.pc ∧
        sameNeeds l.needs l'.needs ∧ m.here.le n.here ∧ n.exit.le m.exit ∧ n.lands m l.env l'.env
    | _, _, _ => false

/-- The entry points, by position. -/
def entriesOk (entries : List Nat) : Bool :=
  p.funcs.size = q.funcs.size ∧ (List.range p.funcs.size).all fun j =>
    match p.funcs[j]?, q.funcs[j]?, entries[j]?.bind (nodes[·]?) with
    | some f, some f', some n => n.enters f.1 f'.1 f.2 f'.2 ∧ n.here.le [] ∧ Lead.le [] n.exit
    | _, _, _ => false

/-- **The checker.** `fuel` bounds the explored paths of replaced functions. -/
def accepts (fuel : Nat) (entries : List Nat) : Bool :=
  entriesOk p q nodes entries ∧ swaps.all (Swap.ok decl p q laws fuel) ∧
    nodes.all (Node.ok decl p q t t' laws swaps nodes)

end Check

end HairyCairoSpec.Improve
