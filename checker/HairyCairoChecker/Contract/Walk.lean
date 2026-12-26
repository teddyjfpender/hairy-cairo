import HairyCairoChecker.Contract.Source
import HairyCairoChecker.Starknet.Events

/-!
# An entry point of a class next to its source

`walk` follows every path of the Sierra code of an entry point on symbolic cells, through all functions that
it calls, and moves the source of the entry point next to it. The source moves only when the code makes a
system call or returns, because the facts of the path then decide most of its tests. Each system call of the
code must be the next one of the source, with the same arguments, and the replies open the same input on both
sides. At the end the returned data or the panic data must agree.

There is no cut point: an entry point with a loop or a recursion does not end the walk and is refused. The
only gas withdrawal is the one of the wrapper, before the first system call. The search is untrusted, and
`Contract/WalkSound.lean` proves what an accepted walk says. See docs/spec/24-source-to-sierra.md.
-/

namespace HairyCairoChecker.V1.Contract

open HairyCairoSpec HairyCairoSpec.SourceSierra HairyCairoSpec.Contract
open HairyCairoSpec.Sierra (SystemCall)
open HairyCairoChecker.V1.SourceSierra
open HairyCairoChecker.V1.Starknet (callAt)

/-! ## A path -/

/-- A caller that waits. -/
structure Caller where
  /-- Where it goes on. -/
  pc : Nat
  /-- Its other variables. -/
  store : Refine.Env Cells
  /-- The variables for the results. -/
  outs : List Nat

/-- Two pointers whose cells are a list. -/
structure Region where
  /-- The first pointer. -/
  start : Term
  /-- The end. -/
  stop : Term
  /-- The list. -/
  list : Nat

/-- A pair of positions with what is known there. -/
structure Path where
  /-- The Sierra side. Its field for a source is not used. -/
  s : State
  /-- The source. -/
  src : Src
  /-- The number of lists. -/
  lists : Nat
  /-- Where the lists are in memory. -/
  regions : List Region
  /-- What is known of them. -/
  elems : List Elem
  /-- Callers, innermost first. -/
  callers : List Caller
  /-- The gas counter at the start, until the wrapper withdraws gas. -/
  purse : Option Term

/-- What a walk works on. -/
structure Setup where
  /-- The Sierra program. -/
  p : V1.Sierra
  /-- Gas amounts. -/
  md : Meta
  /-- Pure functions of the source. -/
  P : Cairo.Program
  /-- The amount that the wrapper withdraws. -/
  price : Nat

/-- All variables and lists are in scope. -/
def Path.within (q : Path) : Bool :=
  q.s.within && q.src.within q.s.ints q.lists &&
  (q.regions.all fun r => r.start.below q.s.ints && r.stop.below q.s.ints && decide (r.list < q.lists)) &&
  (q.elems.all fun e => decide (e.list < q.lists) && e.cell.all (Term.below q.s.ints)) &&
  (q.callers.all fun c => c.store.all fun x => x.2.all (Term.below q.s.ints)) &&
  q.purse.all (Term.below q.s.ints)

/-- What one way of a statement adds to a path besides an `Exit`. -/
structure Way where
  /-- The state of the Sierra side. -/
  exit : Exit
  /-- The source. -/
  src : Src
  /-- New lists. -/
  lists : Nat := 0
  /-- Where they are. -/
  regions : List Region := []
  /-- New knowledge of lists. -/
  elems : List Elem := []

/-- The path after it, at the target of a branch. -/
def Path.next (q : Path) (args : List Nat) (x : Way) (t : Nat × List Nat) : Path :=
  { s := q.s.next args none x.exit t, src := x.src, lists := q.lists + x.lists, regions := x.regions ++ q.regions,
    elems := x.elems ++ q.elems, callers := q.callers, purse := none }

/-! ## Content -/

/-- The cells of an array that the code built. -/
def built (fs : List Fact) (hs : List Stored) (a b : Term) : Option (List Term) :=
  (hs.find? fun h => decide (h.cells.length < 2 ^ 64) && vanishes fs (.sub a h.start) &&
    vanishes fs (.sub b (.add h.start (.num (h.cells.length : Nat))))).map (·.cells)

/-- The content of an argument. -/
def asked (fs : List Fact) (hs : List Stored) : Cells → Option (List Term)
  | [a, b] => built fs hs a b
  | v => some v

/-- The content of the data of a panic or of a return. -/
def shown (q : Path) (a b : Term) : Option (List Piece) :=
  match q.regions.find? fun r => Term.same a r.start && Term.same b r.stop with
  | some r => some [.rest r.list 0]
  | none => (built q.s.facts q.s.heap a b).map (·.map .cell)

/-- The pieces are shown to be equal. -/
def samePieces (fs : List Fact) : List Piece → List Piece → Bool
  | [], [] => true
  | .cell a :: as, .cell b :: bs => vanishes fs (.sub a b) && samePieces fs as bs
  | .rest i k :: as, .rest j m :: bs => i == j && k == m && samePieces fs as bs
  | _, _ => false

/-- The arguments of a system call of the source. -/
def symGroups (env : List SV) : List (List Arg) → Option (List Cells)
  | [] => some []
  | g :: gs => do some ((← Src.step.symCells env g) :: (← symGroups env gs))

/-- New variables for a result of these widths, from the variable `n` and the list `m` on. -/
structure Reply where
  /-- Results. -/
  outs : List Cells
  /-- Their content. -/
  data : List Piece
  /-- What holds of them. -/
  facts : List Fact := []
  /-- New integers. -/
  ints : Nat := 0
  /-- New lists. -/
  lists : Nat := 0
  /-- Where they are. -/
  regions : List Region := []

/-- The cell is a canonical integer. -/
def ranged (t : Term) : List Fact := [.nonneg t, .nonneg (.sub (.sub primeTerm t) (.num 1))]

/-- A reply for the widths that the walk knows. -/
def reply (n m : Nat) : List Nat → Option Reply
  | [] => some { outs := [], data := [] }
  | [1] => some { outs := [[.var n]], data := [.cell (.var n)], facts := ranged (.var n), ints := 1 }
  | [2] => some { outs := [[.var n, .var (n + 1)]], data := [.rest m 0], ints := 2, lists := 1
                  regions := [⟨.var n, .var (n + 1), m⟩] }
  | _ => none

/-! ## Steps -/

/-- The result of a step: the next paths, all of which must be followed, or a reason to refuse. -/
abbrev Steps := Except String (List Path)

/-- A step of the source. -/
def Path.source (cx : Setup) (q : Path) : Steps :=
  match q.src.step cx.P q.s.facts q.s.hints q.elems with
  | .go s => .ok [{ q with src := s }]
  | .ask f => .ok [{ q with s := { q.s with facts := novel q.s.facts (f.learn q.s.facts) ++ q.s.facts } },
      { q with s := { q.s with facts := novel q.s.facts (f.neg.learn q.s.facts) ++ q.s.facts } }]
  | .refuse why => .error why

/-- The position of a pointer in a region. -/
def offset (r : Region) (a : Term) : Option Nat :=
  match (Lean.Grind.CommRing.Expr.sub a r.start).toPoly with
  | .num k => if 0 ≤ k ∧ Term.same a (.add r.start (.num (k.toNat : Nat))) then some k.toNat else none
  | _ => none

/-- The list has at least `k` cells. -/
def reaches (es : List Elem) (i k : Nat) : Bool :=
  k == 0 || es.any fun e => e.list == i && e.pos + 1 == k && e.cell.isSome

/-- Both ways of `array_snapshot_pop_front` on a list. -/
def Path.pop (q : Path) : List Cells → Option (List Way)
  | [[a, b]] => do
    let r ← q.regions.find? fun r => Term.same b r.stop && (offset r a).isSome
    let k ← offset r a
    guard (reaches q.elems r.list k && Term.same b r.stop)
    let x : Term := .var q.s.ints
    return [{ exit := { branch := 0, fresh := 1, facts := ranged x, stored := [⟨a, [x]⟩]
                        outs := [[.add a (.num (1 : Nat)), b], [a]] }
              src := q.src, elems := [⟨r.list, k, some x⟩] },
            { exit := { branch := 1, outs := [[a, b]] }, src := q.src, elems := [⟨r.list, k, none⟩] }]
  | _ => none

/-- The way of `unbox` for a cell that is known. -/
def Path.open_ (q : Path) : List Cells → Option (List Way)
  | [[a]] => match q.s.heap.find? fun h => Term.same a h.start && !h.cells.isEmpty with
    | some ⟨_, x :: _⟩ => some [{ exit := { outs := [[x]] }, src := q.src }]
    | _ => none
  | _ => none

/-- Both ways of a system call that is the next one of the source. -/
def Path.call (cx : Setup) (q : Path) (op : SystemCall) : List Cells → Option (List Way)
  | [_] :: [ptr] :: args => match q.src with
    | .act (.ask op' groups next) env _ => do
      guard (op = op' && callAt cx.p cx.md q.s.pc = some op && op.name != "GetExecutionInfo" && q.purse.isNone)
      let theirs ← args.mapM (asked q.s.facts q.s.heap)
      let ours ← symGroups env groups
      guard (sameValues q.s.facts ours theirs)
      let good ← reply (q.s.ints + 1) q.lists op.outputs
      let bad ← reply (q.s.ints + 1) q.lists [2]
      let way (b : Nat) (r : Reply) (src : Src) : Way :=
        { exit := { branch := b, fresh := 1 + r.ints, facts := r.facts
                    outs := [.var q.s.ints] :: [.add ptr (.num (op.cells b : Nat))] :: r.outs }
          src, lists := r.lists, regions := r.regions }
      return [way 0 good (.act next env good.data), way 1 bad (.over false bad.data)]
    | _ => none
  | _ => none

/-- Why a wrapper without gas panics. -/
def noGas : Felt := Starknet.text "Out of gas"

/-- Both ways of the gas withdrawal of the wrapper. -/
def Path.pay (cx : Setup) (q : Path) (k : Nat) (cells : List Cells) : Option (List Way) :=
  match cells, q.purse with
  | [_, [g]], some g' => do
    guard (Term.same g g' && k = cx.price)
    let [a, b] ← exits q.s (.withdrawGas k) cells | none
    guard (a.branch == 0 && b.branch == 1)
    return [{ exit := a, src := q.src }, { exit := b, src := .over false [.word noGas] }]
  | _, _ => none

/-- A step of a library function. -/
def Path.ways (q : Path) (op : Impl) (cells : List Cells) : Option (List Way) :=
  match op with
  | .arrayPopFront 1 false => q.pop cells
  | .unbox 1 => q.open_ cells
  | _ => (exits q.s op cells).map fun es => es.map ({ exit := ·, src := q.src })

/-- The paths after a library function. -/
def Path.after (q : Path) (targets : List (Nat × List Nat)) (args : List Nat) (purse : Option Term)
    (xs : List Way) : List Path :=
  xs.filterMap fun x => (targets[x.exit.branch]?).map fun t => { q.next args x t with purse }

/-- The end of the entry point: the source is over, with the same data. -/
def Path.ends (q : Path) (outs : List Cells) : Bool :=
  match q.src, outs.flatten.drop (outs.flatten.length - 5) with
  | .over ok d, [_, _, flag, a, b] => q.purse.isNone &&
      (if ok then vanishes q.s.facts flag else apart q.s.facts flag) &&
      (shown q a b).any (samePieces q.s.facts d)
  | _, _ => false

/-- **One step of a path.** -/
def Path.step (cx : Setup) (q : Path) : Steps :=
  match cx.p.stmts[q.s.pc]? with
  | none => .error "no such statement"
  | some (.ret args) => match q.s.store.get args with
    | none => .error "a missing variable"
    | some outs => match q.callers with
      | c :: cs => if outs.length = c.outs.length then
          .ok [{ q with s := { q.s with pc := c.pc, store := c.store.setAll c.outs outs }, callers := cs }]
        else .error "another number of results"
      | [] => match q.src with
        | .over .. => if q.ends outs then .ok [] else .error "the results differ from those of the source"
        | _ => q.source cx
  | some (.invoke ..) => match sourceAt cx.p cx.md q.s.pc with
    | some (op, args, brs) => match q.s.store.get args with
      | none => .error "a missing variable"
      | some cells =>
        if !(q.within && cells.all fun c => c.all (Term.below q.s.ints)) then .error "a variable out of scope"
        else if unverified cx.p cx.md q.s.pc op then .error s!"library function {repr op}"
        else match op with
          | .syscallFrame op => match q.src with
            | .act (.ask ..) _ _ => match q.call cx op cells with
              | some xs => .ok (q.after (branchTargets q.s.pc brs) args none xs)
              | none => .error s!"system call `{op.name}` differs from the one of the source"
            | .over .. => .error s!"system call `{op.name}` after the end of the source"
            | _ => q.source cx
          | .withdrawGas k => match q.pay cx k cells with
            | some xs => .ok (q.after (branchTargets q.s.pc brs) args none xs)
            | none => .error "a gas withdrawal that is not the one of the wrapper"
          | op => match q.ways op cells with
            | some xs => .ok (q.after (branchTargets q.s.pc brs) args q.purse xs)
            | none => .error s!"library function {repr op} on these arguments"
    | none => match directCallAt cx.p cx.md q.s.pc with
      | none => .error "a library function without a meaning"
      | some (f, args, xs) => match q.s.store.get args with
        | none => .error "a missing variable"
        | some cells => .ok [{ q with
            s := { q.s with pc := f.entry, store := Refine.Env.ofList (f.params.map (·.1)) cells }
            callers := ⟨q.s.pc + 1, q.s.store.drop args, xs⟩ :: q.callers }]

/-- Follows several paths and leaves out the impossible ones. The only next path is not tested, because a test
costs more than a step. -/
def followAll (f : Path → Except String Nat) (alone : Bool) : List Path → Except String Nat
  | [] => .ok 0
  | q :: qs =>
    if !alone && refuted q.s.facts then followAll f alone qs
    else match f q with
      | .error e => .error e
      | .ok a => match followAll f alone qs with
        | .error e => .error e
        | .ok b => .ok (a + b)

/-- **Follows every path to its end** and counts the steps. -/
def walk (cx : Setup) : Nat → Path → Except String Nat
  | 0, q => .error s!"statement {q.s.pc}: too many steps, so there may be a loop"
  | n + 1, q => match q.step cx with
    | .error e => .error s!"statement {q.s.pc}: {e}"
    | .ok qs => (followAll (walk cx n) (qs.length == 1) qs).map (· + 1)

/-! ## The start -/

/-- The first withdrawal behind an entry. Untrusted: a walk with another amount is refused. -/
def firstPrice (p : V1.Sierra) (md : Meta) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, i => match sourceAt p md i with
    | some (.withdrawGas k, _, _) => k
    | _ => firstPrice p md n (i + 1)

/-- The parameters of an entry point with `n` builtins: their pointers, gas, System and the calldata. -/
def params (n : Nat) : List Cells :=
  (List.range n).map (fun i => [.var i]) ++ [[.var n], [.var (n + 1)], [.var (n + 2), .var (n + 3)]]

/-- The path at the entry of a function with `n` builtins. -/
def start (f : SFunc) (n : Nat) (a : Act) : Path :=
  { s := { ints := n + 4, facts := [], pc := f.entry, store := Refine.Env.ofList (f.params.map (·.1)) (params n)
           src := ⟨.out, [], []⟩ }
    src := .act a [] [.rest 0 0], lists := 1, regions := [⟨.var (n + 2), .var (n + 3), 0⟩], elems := []
    callers := [], purse := some (.var n) }

/-- Compares an entry point of the class with its source. The result is the amount that the wrapper withdraws
and the number of steps. -/
def compare (p : V1.Sierra) (md : Meta) (P : Cairo.Program) (f : SFunc) (a : Act) (fuel : Nat) :
    Except String (Nat × Nat) :=
  let price := firstPrice p md 16 f.entry
  (walk ⟨p, md, P, price⟩ fuel (start f (f.params.length - 3) a)).map (price, ·)

end HairyCairoChecker.V1.Contract
