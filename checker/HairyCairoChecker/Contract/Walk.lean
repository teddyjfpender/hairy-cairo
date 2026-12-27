import HairyCairoChecker.Contract.Source
import HairyCairoChecker.Starknet.Builtins
import HairyCairoChecker.Starknet.Given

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
open HairyCairoChecker.V1.Starknet (callAt segmentAt charged prices)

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

/-- A hash that the code computed: `out` is the Pedersen hash of `left` and `right`. -/
structure Digest where
  /-- The first word. -/
  left : Term
  /-- The second word. -/
  right : Term
  /-- The hash. -/
  out : Term

/-- A storage base address that the code computed from `word`. -/
structure Base where
  /-- The word. -/
  word : Term
  /-- The address. -/
  out : Term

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
  /-- Hashes. -/
  hashes : List Digest := []
  /-- Storage base addresses. -/
  bases : List Base := []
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
  q.purse.all (Term.below q.s.ints) &&
  (q.hashes.all fun d => d.left.below q.s.ints && d.right.below q.s.ints && d.out.below q.s.ints) &&
  (q.bases.all fun b => b.word.below q.s.ints && b.out.below q.s.ints)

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
  /-- A new hash. -/
  hashes : List Digest := []
  /-- A new storage base address. -/
  bases : List Base := []

/-- The path after it, at the target of a branch. -/
def Path.next (q : Path) (args : List Nat) (x : Way) (t : Nat × List Nat) : Path :=
  { s := q.s.next args none x.exit t, src := x.src, lists := q.lists + x.lists, regions := x.regions ++ q.regions,
    elems := x.elems ++ q.elems, hashes := x.hashes ++ q.hashes, bases := x.bases ++ q.bases, callers := q.callers
    purse := none }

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

/-- The hash chain from a word over others, if the code computed each step. -/
def chain (fs : List Fact) (hs : List Digest) : Term → List Term → Option Term
  | t, [] => some t
  | t, x :: xs => (hs.find? fun d => vanishes fs (.sub d.left t) && vanishes fs (.sub d.right x)).bind fun d =>
      chain fs hs d.out xs

/-- The address of a map entry, if the code computed it. -/
def Path.look (q : Path) : Lookup := fun start ts => (chain q.s.facts q.hashes (.num (start.val : Nat)) ts).bind fun t =>
  (q.bases.find? fun b => vanishes q.s.facts (.sub b.word t)).map (·.out)

/-- The arguments of a system call of the source. -/
def symGroups (look : Lookup) (env : List SV) : List (List Arg) → Option (List Cells)
  | [] => some []
  | g :: gs => do some ((← symCells look env g) :: (← symGroups look env gs))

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
  /-- New knowledge of the heap. -/
  stored : List Stored := []

/-- The cell is a canonical integer. -/
def ranged (t : Term) : List Fact := [.nonneg t, .nonneg (.sub (.sub primeTerm t) (.num 1))]

/-- A reply for the widths that the walk knows. -/
def reply (n m : Nat) : List Nat → Option Reply
  | [] => some { outs := [], data := [] }
  | [1] => some { outs := [[.var n]], data := [.cell (.var n)], facts := ranged (.var n), ints := 1 }
  | [2] => some { outs := [[.var n, .var (n + 1)]], data := [.rest m 0], ints := 2, lists := 1
                  regions := [⟨.var n, .var (n + 1), m⟩] }
  | _ => none

/-- Variables in a row. -/
def varsFrom (n k : Nat) : Cells := (List.range k).map fun i => .var (n + i)

/-- One list of the execution information, in the cells from the variable `n` on. The five that have no fixed
length are not known here. -/
def infoPart (n : Nat) : Nat → Option Cells
  | 0 => some (varsFrom (n + 6) 3)
  | 1 => some (varsFrom (n + 9) 3)
  | 3 => some (varsFrom (n + 14) 3)
  | 10 => some (varsFrom (n + 3) 3)
  | _ => none

/-- The reply to `get_execution_info`: a pointer to a struct with pointers to the block and the transaction. The
source reads one of its lists. -/
def info (n : Nat) (part : Option Nat) : Option Reply :=
  (part.bind (infoPart n)).map fun data =>
    { outs := [varsFrom n 1], data := data.map .cell, ints := 28
      stored := [⟨.var n, varsFrom (n + 1) 5⟩, ⟨.var (n + 1), varsFrom (n + 6) 3⟩, ⟨.var (n + 2), varsFrom (n + 9) 19⟩] }

/-- The reply to a system call that did not fail. -/
def replyTo (op : SystemCall) (part : Option Nat) (n m : Nat) : Option Reply :=
  if op.name = "GetExecutionInfo" then info n part else if part.isNone then reply n m op.outputs else none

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

/-- The way of `unbox` for `n` cells that are known. -/
def Path.open_ (q : Path) (n : Nat) : List Cells → Option (List Way)
  | [[a]] => (q.s.heap.find? fun h => Term.same a h.start && decide (n ≤ h.cells.length)).map fun h =>
      [{ exit := { outs := [h.cells.take n] }, src := q.src }]
  | _ => none

/-- The way of `pedersen`. The proof of the class says that the builtin computes the hash there. The hash of two words that the
code hashed before is the same word, so that a map entry has one address however often the code computes it. -/
def Path.digest (cx : Setup) (q : Path) : List Cells → Option (List Way)
  | [[p], [a], [b]] => if segmentAt cx.p cx.md q.s.pc = some .pedersen then
      match q.hashes.find? fun d => vanishes q.s.facts (.sub d.left a) && vanishes q.s.facts (.sub d.right b) with
      | some d => some [{ exit := { outs := [[.add p (.num (3 : Nat))], [d.out]] }, src := q.src }]
      | none =>
        let x : Term := .var q.s.ints
        some [{ exit := { fresh := 1, outs := [[.add p (.num (3 : Nat))], [x]] }, src := q.src, hashes := [⟨a, b, x⟩] }]
    else none
  | _ => none

/-- The way of `storage_base_address_from_felt252`. A word that was reduced before has the same address. -/
def Path.reduce (q : Path) : List Cells → Option (List Way)
  | [[p], [a]] => match q.bases.find? fun b => vanishes q.s.facts (.sub b.word a) with
      | some b => some [{ exit := { outs := [[.add p (.num (3 : Nat))], [b.out]] }, src := q.src }]
      | none =>
        let x : Term := .var q.s.ints
        some [{ exit := { fresh := 1, outs := [[.add p (.num (3 : Nat))], [x]] }, src := q.src, bases := [⟨a, x⟩] }]
  | _ => none

/-- Both ways of a system call that is the next one of the source. -/
def Path.call (cx : Setup) (q : Path) (op : SystemCall) : List Cells → Option (List Way)
  | [_] :: [ptr] :: args => match q.src with
    | .act (.ask op' groups part next) env _ => do
      guard (op = op' && callAt cx.p cx.md q.s.pc = some op && q.purse.isNone)
      let theirs ← args.mapM (asked q.s.facts q.s.heap)
      let ours ← symGroups q.look env groups
      guard (sameValues q.s.facts ours theirs)
      let good ← replyTo op part (q.s.ints + 1) q.lists
      let bad ← reply (q.s.ints + 1) q.lists [2]
      let way (b : Nat) (r : Reply) (src : Src) : Way :=
        { exit := { branch := b, fresh := 1 + r.ints, facts := r.facts, stored := r.stored
                    outs := [.var q.s.ints] :: [.add ptr (.num (op.cells b : Nat))] :: r.outs }
          src, lists := r.lists, regions := r.regions }
      return [way 0 good (.act next env good.data), way 1 bad (.over false bad.data)]
    | _ => none
  | _ => none

/-- The amount with the prices of the builtins, which the class theorem fixes. -/
def amount (k : Nat) (counts : List Nat) : Nat :=
  (Sierra.Price.terms counts).foldl (fun x t => x + prices.getD t.1 0 * t.2) k

/-- The amount that a library function withdraws, if it is a withdrawal. -/
def withdrawn (p : V1.Sierra) (md : Meta) : Impl → Option Nat
  | .withdrawGas k => some k
  | .pricedWithdrawal _ k counts => if charged p md then some (amount k counts) else none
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

/-- The way of `redeposit_gas` in a class that charges for builtins. The source says nothing about gas. -/
def Path.refund (q : Path) : List Cells → Option (List Way)
  | [[_]] => some [{ exit := { fresh := 1, outs := [[.var q.s.ints]] }, src := q.src }]
  | _ => none

/-- A step of a library function. -/
def Path.ways (cx : Setup) (q : Path) (op : Impl) (cells : List Cells) : Option (List Way) :=
  match op with
  | .arrayPopFront 1 false => q.pop cells
  | .unbox n => q.open_ n cells
  | .builtin .pedersen => q.digest cx cells
  | .storageBase => q.reduce cells
  | .pricedRefund false _ _ _ => q.refund cells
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
          | op => match withdrawn cx.p cx.md op with
            | some k => match q.pay cx k cells with
              | some xs => .ok (q.after (branchTargets q.s.pc brs) args none xs)
              | none => .error "a gas withdrawal that is not the one of the wrapper"
            | none => match q.ways cx op cells with
              | some xs => .ok (q.after (branchTargets q.s.pc brs) args q.purse xs)
              | none => .error s!"library function {repr op} on these arguments"
    | none => match directCallAt cx.p cx.md q.s.pc with
      | none => .error "a library function without a meaning"
      | some (f, args, xs) => match q.s.store.get args with
        | none => .error "a missing variable"
        | some cells => .ok [{ q with
            s := { q.s with pc := f.entry, store := Refine.Env.ofList (f.params.map (·.1)) cells }
            callers := ⟨q.s.pc + 1, q.s.store.drop args, xs⟩ :: q.callers }]

/-- No run takes this path. `refuted` works with bounds, but the caller has none, so a residue that is zero by one fact
and not by another is looked for as well. -/
def Path.impossible (q : Path) : Bool :=
  q.s.facts.any (fun | .differ t => sameResidue q.s.facts t | _ => false) || refuted q.s.facts

/-- Follows several paths and leaves out the impossible ones. The only next path is not tested, because a test
costs more than a step. -/
def followAll (f : Path → Except String Nat) (alone : Bool) : List Path → Except String Nat
  | [] => .ok 0
  | q :: qs =>
    if !alone && q.impossible then followAll f alone qs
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
    | some (op, _, _) => (withdrawn p md op).getD (firstPrice p md n (i + 1))
    | none => firstPrice p md n (i + 1)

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
