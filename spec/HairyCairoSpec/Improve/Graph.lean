import HairyCairoSpec.Improve.Facts
import HairyCairoSpec.Improve.Region
import HairyCairoSpec.Improve.Reserve

/-!
# The checker for improvements

An untrusted producer supplies a graph. Each node pairs a statement of the old program with one of
the new program and lists which variables hold equal values, what is known about them, the calls
that only one side has opened, and the gas reserve. `accepts` checks every node locally, and
`accepted` proves once that an accepted graph is an improvement of the whole program, for all
inputs, budgets, builtin prices, hosts and provers.
-/

namespace HairyCairoSpec.Improve

open HairyCairoSpec.EndToEnd
open HairyCairoSpec.Simulation (Row Listing)

/-! ## The witness -/

/-- An activation and a variable. The running activation is 0 and its caller is 1. -/
abbrev Slot := Nat × Nat

/-- An old and a new variable that hold the value of class `cls`. -/
structure Cell where
  /-- In the old program. -/
  old : Slot
  /-- In the new program. -/
  new : Slot
  /-- Class of the value. -/
  cls : Nat
deriving DecidableEq, Repr, Inhabited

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
deriving DecidableEq, Repr, Inhabited

/-- One pair of places. -/
structure Node where
  /-- Statement of the old program. -/
  src : Nat
  /-- Statement of the new program. -/
  tgt : Nat
  /-- Equal variables. -/
  cells : List Cell
  /-- Calls that only the old program has opened. -/
  held : Opened
  /-- Calls that only the new program has opened. -/
  held' : Opened
  /-- What is known. -/
  facts : Facts
  /-- What happens next. -/
  tag : Tag
  /-- The new wallet is ahead by at least this here. -/
  here : Int
  /-- And by at least this at the return. -/
  exit : Int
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

/-- Where a variable is after a silent move of its program. -/
inductive Shift where
  /-- `args` were moved to `xs`. -/
  | pass (args xs : List Nat)
  /-- A call bound `args` to `params`. -/
  | enter (args params : List Nat)
  /-- A return bound `args` to `xs`. -/
  | leave (args xs : List Nat)

/-- The new place of a variable, if it is still live. -/
def Shift.slot : Shift → Slot → Option Slot
  | .pass args xs, (0, v) => match args.idxOf? v with
    | some i => xs[i]?.map (0, ·)
    | none => if v ∈ xs then none else some (0, v)
  | .pass .., x => some x
  | .enter args ps, (0, v) => match args.idxOf? v with
    | some i => ps[i]?.map (0, ·)
    | none => some (1, v)
  | .enter .., (d + 1, v) => some (d + 2, v)
  | .leave args xs, (0, v) => (args.idxOf? v).bind fun i => xs[i]?.map (0, ·)
  | .leave _ xs, (1, v) => if v ∈ xs then none else some (0, v)
  | .leave .., (d + 2, v) => some (d + 1, v)

/-- A silent move at a known statement. -/
structure Alone where
  /-- Next statement. -/
  to : Nat
  /-- What it reads. -/
  args : List Nat
  /-- Where the variables go. -/
  shift : Shift
  /-- The open calls afterwards. -/
  held : Opened

/-- Declarations that return their operands. -/
def Decl.passes (n : Nat) : Option Decl → Bool
  | some (.known .keep) => n = 1
  | some (.known .nothing) => n = 0
  | _ => false

/-- The silent move of `p` at statement `i`. -/
def alone (decl : Nat → Option Decl) (p : Listing) (i : Nat) (held : Opened) : Option Alone :=
  match p.rows[i]? with
  | some (.skip t) => some ⟨t, [], .pass [] [], held⟩
  | some (.op lib _ args [(t, xs)]) =>
    if Decl.passes args.length (decl lib) ∧ args.length = xs.length ∧ xs.Nodup
    then some ⟨t, args, .pass args xs, held⟩ else none
  | some (.call entry ps args xs) =>
    if args.length = ps.length ∧ ps.Nodup then some ⟨entry, args, .enter args ps, (i + 1, xs) :: held⟩
    else none
  | some (.ret args) => match held with
    | (pc, xs) :: held => if args.length = xs.length ∧ xs.Nodup
        then some ⟨pc, args, .leave args xs, held⟩ else none
    | [] => none
  | _ => none

/-- The refund of `p` at statement `i`, with its site. The wallet moves, the variables do not. -/
def regains (decl : Nat → Option Decl) (p : Listing) (i : Nat) (held : Opened) :
    Option (Nat × Alone) :=
  match p.rows[i]? with
  | some (.op lib site args [(t, xs)]) =>
    if decl lib = some (.known .refund) ∧ args.length = xs.length ∧ xs.Nodup
    then some (site, ⟨t, args, .pass args xs, held⟩) else none
  | _ => none

/-- The classes of paired operands. -/
def reads (cells : List Cell) : List Nat → List Nat → Option (List Nat)
  | [], [] => some []
  | a :: as, b :: bs => do
    let c ← cells.find? fun c => c.old = (0, a) ∧ c.new = (0, b)
    return c.cls :: (← reads cells as bs)
  | _, _ => none

/-- One fact gives another, where `μ` renames the classes of the second. -/
def Fact.gives (μ : List (Nat × Nat)) : Fact → Fact → Bool
  | .low a b, .low a' b' | .high a b, .high a' b' => a' ≤ a ∧ b ≤ b'
  | .settles c m, .settles c' m' => μ.lookup c' = some c ∧ m ≤ m'
  | _, _ => false

/-- The cells and facts of a state give those that node `n` claims. -/
def Node.fits (n : Node) (cells : List Cell) (held held' : Opened) (facts : Facts) : Bool :=
  let μ := n.cells.filterMap fun t =>
    (cells.find? fun s => s.old = t.old ∧ s.new = t.new).map fun s => (t.cls, s.cls)
  n.held = held ∧ n.held' = held' ∧
    (n.cells.all fun t => cells.any fun s => s.old = t.old ∧ s.new = t.new ∧
      μ.lookup t.cls = some s.cls) ∧
    n.facts.all fun t => match μ.lookup t.1 with
      | some c => facts.any fun s => s.1 = c ∧ s.2.gives μ t.2
      | none => false

/-- A variable that keeps its place while `args` are consumed and `xs` are bound. -/
def stays (args xs : List Nat) (x : Slot) : Bool := x.1 ≠ 0 ∨ (x.2 ∉ args ∧ x.2 ∉ xs)

/-- The cells after both programs bind results of the classes `rs`. -/
def bind (cells : List Cell) (args args' xs xs' rs : List Nat) : List Cell :=
  (xs.zip (xs'.zip rs)).map (fun x => ⟨(0, x.1), (0, x.2.1), x.2.2⟩) ++
    cells.filter fun c => stays args xs c.old && stays args' xs' c.new

/-- The cells at the start of a function. -/
def params (ps ps' : List Nat) : List Cell :=
  (ps.zip ps').zipIdx.map fun x => ⟨(0, x.1.1), (0, x.1.2), x.2⟩

/-- The node of a function entry. Nothing is assumed about its arguments. -/
def Node.enters (n : Node) (entry entry' : Nat) (ps ps' : List Nat) : Bool :=
  n.src = entry ∧ n.tgt = entry' ∧ n.held = [] ∧ n.held' = [] ∧ n.facts = [] ∧
    n.cells = params ps ps' ∧ ps.Nodup ∧ ps'.Nodup ∧ ps.length = ps'.length

/-- All classes that the node names are below `n`. -/
def Node.below (x : Node) (n : Nat) : Bool :=
  x.cells.all (·.cls < n) ∧ x.facts.all fun f => f.1 < n ∧ f.2.below n

/-- The first class that the node does not name. -/
def Node.fresh (x : Node) : Nat :=
  x.facts.foldl (fun m f => max m (match f.2 with
      | .settles c _ => max (f.1 + 1) (c + 1)
      | _ => f.1 + 1)) (x.cells.foldl (fun m c => max m (c.cls + 1)) 0)

/-- Classes and facts after a declaration. -/
def Decl.learn (d : Decl) (cs : List Nat) (fs : Facts) (fresh b n : Nat) : List Nat × Facts :=
  match d with
  | .known op => op.learn cs fs fresh b n
  | _ => ((List.range n).map (fresh + ·), [])

/-- `Act.Ready`. -/
def Decl.ready (args : List Nat) (brs : List (Nat × List Nat)) : Decl → Bool
  | .known .withdraw => match brs with
    | (_, xs) :: (_, ys) :: _ => min 2 args.length = xs.length ∧ min 2 args.length = ys.length
    | _ => false
  | .syscall widths => brs.map (·.2.length) = widths
  | _ => true

/-- `Act.Pays`. -/
def Decl.pays (k k' : Nat) (r : Int) (b : Nat) (r' : Int) : Decl → Bool
  | .known .withdraw => (k' : Int) ≤ k + r ∧ r' ≤ if b = 0 then r + k - k' else r
  | .known .refund => r' ≤ r + k' - k
  | .syscall _ => 0 ≤ r ∧ r' ≤ r
  | _ => r' ≤ r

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
def Node.branch (n : Node) (d : Decl) (s s' : Nat) (args args' cs : List Nat) (b : Nat)
    (br br' : Nat × List Nat) (next : Nat) : Bool :=
  match nodes[next]? with
  | some m =>
    let l := d.learn cs n.facts n.fresh b br.2.length
    m.src = br.1 ∧ m.tgt = br'.1 ∧ br.2.length = br'.2.length ∧ br.2.Nodup ∧ br'.2.Nodup ∧
      n.exit ≤ m.exit ∧ d.pays (t.amount s) (t'.amount s') n.here b m.here ∧
      m.fits (bind n.cells args args' br.2 br'.2 l.1) n.held n.held' (l.2 ++ n.facts)
  | none => false

/-- The node after a call. -/
def Node.resumes (n m : Node) (args args' xs xs' : List Nat) : Bool :=
  m.src = n.src + 1 ∧ m.tgt = n.tgt + 1 ∧ xs.length = xs'.length ∧ xs.Nodup ∧ xs'.Nodup ∧
    n.exit ≤ m.exit ∧ m.fits (bind n.cells args args' xs xs'
      ((List.range xs.length).map (n.fresh + ·))) n.held n.held' n.facts

/-- One node. -/
def Node.ok (n : Node) : Bool :=
  n.below n.fresh &&
  match n.tag with
  | .op next => match p.rows[n.src]?, q.rows[n.tgt]? with
    | some (.op lib s args brs), some (.op lib' s' args' brs') =>
      match decl lib, reads n.cells args args' with
      | some d, some cs => lib = lib' ∧ t.tokens s = t'.tokens s' ∧ brs.length = brs'.length ∧
          next.length = brs.length ∧ d.ready args brs ∧ d.ready args' brs' ∧
          (brs.zip (brs'.zip next)).zipIdx.all fun x =>
            n.branch t t' nodes d s s' args args' cs x.2 x.1.1 x.1.2.1 x.1.2.2
      | _, _ => false
    | _, _ => false
  | .call enter resume => match p.rows[n.src]?, q.rows[n.tgt]?, nodes[enter]?, nodes[resume]? with
    | some (.call entry ps args xs), some (.call entry' ps' args' xs'), some a, some m =>
      (reads n.cells args args').isSome ∧ args.length = ps.length ∧
        a.enters entry entry' ps ps' ∧ n.resumes m args args' xs xs' ∧
        a.here ≤ n.here ∧ m.here ≤ n.here - a.here + a.exit
    | _, _, _, _ => false
  | .swap item resume => match p.rows[n.src]?, q.rows[n.tgt]?, swaps[item]?, nodes[resume]? with
    | some (.call entry ps args xs), some (.call entry' ps' args' xs'), some s, some m =>
      match laws[s.law]?, reads n.cells args args' with
      | some l, some cs => s.entry = entry ∧ s.params = ps ∧ s.entry' = entry' ∧ s.params' = ps' ∧
          args.length = ps.length ∧ args.length = ps'.length ∧ l.results = xs.length ∧
          l.applies cs n.facts ∧ n.resumes m args args' xs xs' ∧ m.here ≤ n.here
      | _, _ => false
    | _, _, _, _ => false
  | .ret => match p.rows[n.src]?, q.rows[n.tgt]? with
    | some (.ret args), some (.ret args') => (reads n.cells args args').isSome ∧ n.held = [] ∧
        n.held' = [] ∧ n.exit ≤ n.here
    | _, _ => false
  | .left next => match alone decl p n.src n.held, nodes[next]? with
    | some a, some m => (a.args.all fun x => n.cells.any fun c => c.old = (0, x)) ∧
        m.src = a.to ∧ m.tgt = n.tgt ∧ m.rank < n.rank ∧ m.here ≤ n.here ∧ n.exit ≤ m.exit ∧
        m.fits (n.cells.filterMap fun c => (a.shift.slot c.old).map fun x => { c with old := x })
          a.held n.held' n.facts
    | _, _ => false
  | .right next => match alone decl q n.tgt n.held', nodes[next]? with
    | some a, some m => (a.args.all fun x => n.cells.any fun c => c.new = (0, x)) ∧
        m.src = n.src ∧ m.tgt = a.to ∧ m.rank' < n.rank' ∧ m.here ≤ n.here ∧ n.exit ≤ m.exit ∧
        m.fits (n.cells.filterMap fun c => (a.shift.slot c.new).map fun x => { c with new := x })
          n.held a.held n.facts
    | _, _ => false
  | .regain next => match regains decl q n.tgt n.held', nodes[next]? with
    | some (s, a), some m => (a.args.all fun x => n.cells.any fun c => c.new = (0, x)) ∧
        m.src = n.src ∧ m.tgt = a.to ∧ m.rank' < n.rank' ∧ m.here ≤ n.here + t'.amount s ∧
        n.exit ≤ m.exit ∧
        m.fits (n.cells.filterMap fun c => (a.shift.slot c.new).map fun x => { c with new := x })
          n.held a.held n.facts
    | _, _ => false

/-- The entry points, by position. -/
def entriesOk (entries : List Nat) : Bool :=
  p.funcs.size = q.funcs.size ∧ (List.range p.funcs.size).all fun j =>
    match p.funcs[j]?, q.funcs[j]?, entries[j]?.bind (nodes[·]?) with
    | some f, some f', some n => n.enters f.1 f'.1 f.2 f'.2 ∧ n.here ≤ 0 ∧ 0 ≤ n.exit
    | _, _, _ => false

/-- **The checker.** `fuel` bounds the explored paths of replaced functions. -/
def accepts (fuel : Nat) (entries : List Nat) : Bool :=
  entriesOk p q nodes entries ∧ swaps.all (Swap.ok decl p q laws fuel) ∧
    nodes.all (Node.ok decl p q t t' laws swaps nodes)

end Check

end HairyCairoSpec.Improve
