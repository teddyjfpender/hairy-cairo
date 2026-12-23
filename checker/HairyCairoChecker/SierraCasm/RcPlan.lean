import HairyCairoChecker.SierraCasm.Linear
import HairyCairoSpec.Refine.Calls
import HairyCairoSpec.Refine.RcFlow

/-! # The range-check plan of a whole program (executable stage)

`HairyCairoSpec.Refine.RcSegment` reduces every per-site range-check premise (`RcHyp`) to the
single AIR segment premise, provided the compiled execution follows an `RcChain`: one pointer
that moves monotonically from the pointer a function receives to the pointer it returns, with
each site's window `[P, P + k + rcUses)` below the pointer after the site.

This file computes, from the kernel's own annotation (`annotOfF`: the references at each
statement, the code built there and the frame facts), a *plan*: the Sierra variable that carries
the chain pointer at each statement, and per branch how that pointer moves. From the plan it
builds a certificate (`certOf`: per statement the carrier buffer, the owning function, `ap - fp`
when known; per function the return slot and `ap` change) and runs the proved check
`HairyCairoSpec.Refine.rcValidB` on it. `Annot.rc_of_segment` (`Refine/RcFlow.lean`) proves
that a certificate passing `rcValidB` gives the range-check premise of every reachable
invocation from the AIR's segment premise, whatever the certificate's origin, so nothing in this
file is trusted.

The kernel consumes `certOf` through `rcSegmentB` (`Kernel.lean`), which adds the entry and
ABI conditions and sets `Report.rcSegment`; `V1.check_rc` (`RcSound.lean`) then discharges the
per-site premises from the AIR builtin contract `V1.RcAir`. This file's own report stays a
diagnostic (`"discharges": false`); the stage A/B fields below are the earlier, unproved one.

The plan is purely structural, at the level of reference expressions:

* a function whose parameter list has a `RangeCheck` carries the pointer in that parameter at
  its entry and must return it at the position of its `RangeCheck` return type;
* at an invocation whose arguments include the carrier, every branch must hand the pointer to
  exactly one result whose output reference is the input buffer's cell (shifted by the branch's
  `ap` change) plus an offset no smaller than the input's, or a cell the fragment's straight-line
  prefix wrote from it, as `store_temp` does (`exitFacts`, `Move`). The pointer value then moves
  from `[cell] + k` to `[cell] + n`, which is the `RcChain.invoke` shape with advance `n - k`.
  The base cell of every carrier reference holds an earlier pointer of the same chain, which is
  what `RcChain.invoke`'s floor premise will need;
* a dictionary squash, whose loops the exit walk refuses, hands the pointer on in its own output
  cell (`squashResult`), by an advance that depends on the data (`squash_pointer`);
* at a range-check site (`rcUses.upper > 0`) the carrier's reference must be exactly the code's
  `rcBase` buffer and every branch must advance past the cells it relies on (stage A,
  `rcStmtB`);
* at a call, the carrier must be the argument at the callee's `RangeCheck` parameter and comes
  back in the result at the callee's `RangeCheck` return position;
* every statement reached is reached with one carrier (joins agree), and no site lies outside a
  function that carries the pointer (stage B, `rcFlowB`).

Stage A is local to each site; stage B is the whole-program flow, reported only together
with stage A. The count is per path (`RcUses`, `usesOn`): `RcHyp` asks only for the cells the
executed path relies on, and each libfunc's refinement theorem is proved from those cells alone.
A branch that relied on a cell past the pointer it hands on fails stage A, because nothing would
oblige the builtin to have checked that cell (`RcChain.not_short`).
-/

namespace HairyCairoChecker.V1.RcPlan

open Lean (Json)
open HairyCairoSpec HairyCairoSpec.Casm HairyCairoSpec.Refine

/-- The position of the unique `RangeCheck` type in a list of type ids, if exactly one. -/
def rcIndex (p : Sierra) (tys : List Nat) : Option Nat :=
  let hits := (tys.zipIdx).filter fun (ty, _) =>
    (p.types.lookup ty).any (·.generic == "RangeCheck")
  match hits with
  | [(_, j)] => some j
  | _ => none

/-- The function whose entry statement is `entry`. -/
def funcAt (p : Sierra) (entry : Nat) : Option SFunc := p.funcs.find? (·.entry == entry)

/-- The `RangeCheck` parameter and return positions of a function, when it has exactly one of
each. -/
def summary (p : Sierra) (f : SFunc) : Option (Nat × Nat) := do
  let a ← rcIndex p (f.params.map Prod.snd)
  let r ← rcIndex p f.rets
  pure (a, r)

/-- A code fragment that reads range-checked cells, or names a pointer for them. -/
def isSite (c : Compiled) : Bool := c.rcBase.isSome || 0 < c.rcUses.upper

/-- How the chain pointer leaves one branch: through result `r`, whose output is the input
buffer's cell plus `n`, so the pointer advances by `n - k`. -/
structure Move where
  /-- The result position that carries the pointer. -/
  result : Nat
  /-- The output buffer's offset from the same cell. -/
  offset : Nat
  deriving DecidableEq, Repr

/-- A cell at a state whose `ap` is `d` above the entry's, named in the entry's frame. -/
def toEntryI (d : Int) (c : CellRef) : CellRef :=
  match c.register with
  | .ap => ⟨.ap, c.offset + d⟩
  | .fp => c

/-- A pointer fact at the entry frame: cell `dst` holds `[src] + n`. -/
abbrev PFact := CellRef × CellRef × Nat

/-- **The exit walker.** Facts established by the straight-line prefix of a fragment, before
its first control-flow instruction: every path through the fragment executes that prefix, and
memory is write-once, so each fact holds at every exit. A copy of a copy resolves to the
original cell. A relative call resumes after it two cells of `ap` higher when its target is a bare
return (`callW` in the proved walk decides that). The walk stops at any other `ap` update it
cannot follow. -/
def exitFacts (code : List Instr) : List PFact := Id.run do
  let mut d : Int := 0
  let mut facts : List PFact := []
  for ins in code do
    match ins.body with
    | .assertEq dst res =>
      let src : Option (CellRef × Nat) := match res with
        | .deref c => some (toEntryI d c, 0)
        | .binOp .add c (.imm n) => if 0 ≤ n then some (toEntryI d c, n.toNat) else none
        | _ => none
      if let some (c, n) := src then
        let resolved := match facts.find? (·.1 == c) with
          | some (_, c₀, m) => (c₀, m + n)
          | none => (c, n)
        facts := (toEntryI d dst, resolved) :: facts
    | .addAp (.imm n) => if 0 ≤ n then d := d + n else return facts
    | .call (.imm _) true => d := d + 2
    | .addAp _ | .qm31 .. | .blake .. | .call .. | .jump .. | .jnz .. | .ret => return facts
    if ins.incAp then d := d + 1
  return facts

/-- The value of output `r` at the exit of a branch with `ap` change `d`, as the input cell plus
an offset, when the output is that cell's buffer or a cell the prefix wrote from it. -/
def outOffset (facts : List PFact) (cell : CellRef) (d : Nat) (r : RefExpr) : Option Nat := do
  let (c', m) ← r.asBuffer
  let ce := toEntryI (d : Int) c'
  if ce == cell then some m
  else match facts.find? (·.1 == ce) with
    | some (_, src, n) => if src == cell then some (n + m) else none
    | none => none

/-- The unique result of branch `br` whose output is the input cell plus `n ≥ k`. -/
def move (facts : List PFact) (cell : CellRef) (k : Nat) (br : BranchImpl) : Option Move :=
  let hits := (br.outs.zipIdx).filterMap fun (r, j) =>
    match outOffset facts cell br.apChange r with
    | some n => if k ≤ n then some ⟨j, n⟩ else none
    | none => none
  match hits with
  | [m] => some m
  | _ => none

/-- Why a statement fails the plan. -/
inductive Gap where
  /-- A site whose function does not carry a chain pointer, or reached without one. -/
  | noCarrier
  /-- The carrier is not an argument of a site. -/
  | notPassed
  /-- The carrier's reference is not the code's `rcBase` buffer. -/
  | baseMismatch
  /-- A branch hands the pointer to no single result of the input cell's form. -/
  | unmatchedBranch (b : Nat)
  /-- A branch advances by less than the cells it relies on. -/
  | shortBranch (b : Nat) (adv uses : Nat)
  /-- The carrier is returned at the wrong position, or not at all. -/
  | badReturn
  /-- A call passes the carrier where the callee has no `RangeCheck` parameter. -/
  | badCall
  /-- Two paths reach a statement with different carriers. -/
  | join
  /-- The kernel annotation has no environment or code here. -/
  | missing
  deriving DecidableEq, Repr

/-- Public spelling of a gap. -/
def Gap.label : Gap → String
  | .noCarrier => "no-carrier"
  | .notPassed => "not-passed"
  | .baseMismatch => "base-mismatch"
  | .unmatchedBranch b => s!"unmatched-branch-{b}"
  | .shortBranch b adv uses => s!"short-branch-{b}-{adv}<{uses}"
  | .badReturn => "bad-return"
  | .badCall => "bad-call"
  | .join => "join"
  | .missing => "missing"

/-- The range-check cells branch `br` relies on: the most over the walked paths that leave where
`br` does, each counted from the zero tests it went through. Without a walk, or without such a
path, the maximum over all paths. -/
def branchUses (c : Compiled) (br : BranchImpl) : Nat :=
  let o : Int := match br.exit with
    | .fallthrough => c.size
    | .jump j v => j + v
  match (exitsOf c.code).map (·.filter fun x => (x.1 : Int) == o) with
  | some (x :: xs) => ((x :: xs).map fun y => usesOn y.2.2 c.rcUses).foldl max 0
  | _ => c.rcUses.upper

/-- The result that carries the pointer out of a dictionary squash entered with buffer `buf`: the
output in the squash's own pointer cell (`squashOut`). Its advance depends on the data, so no
offset from the input is computed. -/
def squashResult (c : Compiled) (buf : CellRef × Nat) (br : BranchImpl) : Option Nat := do
  let x ← squashOf c.code
  if x.rc == buf then br.outs.findIdx? (·.asBuffer == some squashOut) else none

/-- The carrier's buffer at statement `i`. -/
def carrierBuffer (A : Annot) (i x : Nat) : Option (CellRef × Nat) :=
  (A.env i).bind fun E => (Env.find? E x).bind RefExpr.asBuffer

/-- **Stage A, one invocation.** The successor carriers of invocation `i` entered with
carrier `x`, one per branch, or the gap. A site must read exactly the carrier's buffer and
every branch must advance past the cells it relies on (`branchUses`). -/
def invokeMoves (A : Annot) (i x : Nat) (args : List Nat) (brs : List (Nat × List Nat)) :
    Except Gap (List (Nat × Nat)) := do
  let some c := A.comp i | throw .missing
  unless args.contains x do
    if isSite c then throw .notPassed
    return brs.map fun (t, _) => (t, x)
  let some (cell, k) := carrierBuffer A i x | throw .missing
  if isSite c then
    unless c.rcBase == some (cell, k) do throw .baseMismatch
  unless c.branches.length == brs.length do throw .missing
  let mut out := []
  for ((br, t, xs), b) in (c.branches.zip brs).zipIdx do
    if let some y := (squashResult c (cell, k) br).bind (xs[·]?) then
      out := (t, y) :: out
      continue
    let some m := move (exitFacts c.code) cell k br | throw (.unmatchedBranch b)
    let uses := branchUses c br
    if isSite c && m.offset < k + uses then
      throw (.shortBranch b (m.offset - k) uses)
    let some y := xs[m.result]? | throw (.unmatchedBranch b)
    out := (t, y) :: out
  return out.reverse

/-- The successors of statement `i` entered with carrier `x`, under function summaries. -/
def successors (p : Sierra) (A : Annot) (i x : Nat) : Except Gap (List (Nat × Nat)) :=
  match A.stmt i with
  | none => throw .missing
  | some (.ret _) => pure []
  | some (.invoke _ args brs) => invokeMoves A i x args brs
  | some (.call entry _ args xs) =>
    match args.idxOf? x with
    | none =>
      -- A callee that expects a pointer must receive the caller's.
      if ((funcAt p entry).bind (summary p)).isSome then throw .badCall
      else pure [(i + 1, x)]
    | some j =>
      match (funcAt p entry).bind (summary p) with
      | some (a, r) =>
        if a == j then
          match xs[r]? with
          | some y => pure [(i + 1, y)]
          | none => throw .badCall
        else throw .badCall
      | none => throw .badCall

/-- The walk's result: per statement the carrier and the function it belongs to. -/
structure Plan where
  /-- The carrier at each statement, if one reached it. -/
  carrier : Array (Option Nat)
  /-- The function entry each reached statement was reached from. -/
  owner : Array (Option Nat)
  /-- Gaps found during the walk, by statement. -/
  gaps : List (Nat × Gap)

/-- **The walk.** From each function that carries a pointer, follow every branch and call
continuation, assigning carriers; a join that disagrees and a statement whose successors are
not determined are gaps. A statement is queued only when it first gets a carrier, so the
fuel bounds the worklist. -/
def rcPlan (p : Sierra) (A : Annot) : Plan := Id.run do
  let n := A.n
  let mut carrier : Array (Option Nat) := Array.replicate n none
  let mut owner : Array (Option Nat) := Array.replicate n none
  let mut gaps : List (Nat × Gap) := []
  let mut work : List Nat := []
  for f in p.funcs do
    if f.entry < n then
      owner := owner.set! f.entry (some f.entry)
      match summary p f with
      | some (a, _) =>
        match f.params[a]? with
        | some (x, _) => carrier := carrier.set! f.entry (some x); work := f.entry :: work
        | none => pure ()
      | none => pure ()
  let mut fuel := 4 * n + 4
  while fuel > 0 do
    fuel := fuel - 1
    match work with
    | [] => fuel := 0
    | i :: rest =>
      work := rest
      let some x := carrier[i]! | continue
      match successors p A i x with
      | .error g => gaps := (i, g) :: gaps
      | .ok succ =>
        for (t, y) in succ do
          if t < n then
            match carrier[t]! with
            | none =>
              carrier := carrier.set! t (some y)
              owner := owner.set! t owner[i]!
              work := t :: work
            | some y' => if y' != y then gaps := (t, .join) :: gaps
  -- Each statement is queued at most once, so the fuel suffices; anything left is a gap.
  for i in work do gaps := (i, .missing) :: gaps
  return ⟨carrier, owner, gaps⟩

/-- **Stage A, all sites.** Each range-check site, entered with the carrier its own
arguments determine, has the local shape: its pointer argument is the code's buffer and each
branch advances past the cells it relies on. The carrier is taken to be the argument whose reference
is the code's `rcBase` buffer; the flow (stage B) decides whether it is the chain's. -/
def rcStmtB (A : Annot) (i : Nat) : Except Gap Unit :=
  match A.stmt i, A.comp i, A.env i with
  | some (.invoke _ args brs), some c, some E =>
    if 0 < c.rcUses.upper then
      match c.rcBase with
      | none => throw .baseMismatch
      | some buf =>
        match args.find? (fun x => (Env.find? E x).bind RefExpr.asBuffer == some buf) with
        | none => throw .baseMismatch
        | some x => (invokeMoves A i x args brs).map fun _ => ()
    else pure ()
  | _, _, _ => pure ()

/-- The return positions the walk checks: at a `return` entered with carrier `x`, `x` must be
the returned value at the owner's `RangeCheck` return position. -/
def returnGap (p : Sierra) (A : Annot) (plan : Plan) (i : Nat) : Option Gap :=
  match A.stmt i, plan.carrier[i]?.join with
  | some (.ret args), some x =>
    match (plan.owner[i]?.join).bind (funcAt p) |>.bind (summary p) with
    | some (_, r) => if args[r]? == some x then none else some .badReturn
    | none => some .badReturn
  | _, _ => none

/-- Every site that the walk did not reach, or reached in a function without a carrier. -/
def unreachedSites (A : Annot) (plan : Plan) : List Nat :=
  (List.range A.n).filter fun i =>
    (A.comp i).any (fun c => 0 < c.rcUses.upper) && (plan.carrier[i]?.join).isNone

/-- **Stage B.** The whole-program flow: the walk has no gap, every return hands the carrier
back at its function's position, and every site was reached with a carrier. -/
def rcFlowB (p : Sierra) (A : Annot) : Bool :=
  let plan := rcPlan p A
  plan.gaps.isEmpty && (List.range A.n).all (fun i => (returnGap p A plan i).isNone) &&
    (unreachedSites A plan).isEmpty

/-- The range-check sites of the annotation: invocations whose code reads checked cells. -/
def sites (A : Annot) : List Nat := (List.range A.n).filter fun i => (A.comp i).any (0 < ·.rcUses.upper)

/-- The function a statement belongs to: the last function entry at or before it. -/
def ownerOf (p : Sierra) (i : Nat) : Nat :=
  (p.funcs.map (·.entry)).foldl (fun acc e => if e ≤ i && acc ≤ e then e else acc) 0

/-- The return slot of each carrying function: the stack offset at which its first `return`
reached with a carrier hands the carrier back. -/
def slotsOf (p : Sierra) (A : Annot) (plan : Plan) : List (Nat × Nat) :=
  (List.range A.n).filterMap fun i =>
    match A.stmt i, (plan.carrier[i]?.join).bind (carrierBuffer A i) with
    | some (.ret _), some (⟨.ap, o⟩, 0) => if o < 0 then some (ownerOf p i, (-o).toNat) else none
    | _, _ => none

/-- **The certificate.** The carrier buffers the walk assigned, the function ranges, the
return slots, and whether the artifact calls the runner's `ret` after the bytecode (`tail`).
Nothing about how it is computed is trusted: `rcValidB` checks it, and
`Annot.rc_of_segment` is proved for every certificate that passes. -/
def certOf (p : Sierra) (A : Annot) (tail : Bool) : RcCert :=
  let plan := rcPlan p A
  let slots := slotsOf p A plan
  { car := fun i => (plan.carrier[i]?.join).bind (carrierBuffer A i)
    owner := ownerOf p
    slot := fun e => slots.lookup e
    off := fun i => (A.frm i).bind (·.apOff)
    ret := fun e => (A.frm e).bind (·.apRet)
    tail }

/-- The statements where the proved check fails, for diagnosis. -/
def checkGaps (p : Sierra) (A : Annot) (tail : Bool) : List Nat :=
  let R := certOf p A tail
  (List.range A.n).filter fun i => !rcStmtOkB A R i

/-- Why one exit fails the proved check, for diagnosis. -/
def exitReason (A : Annot) (R : RcCert) (i : Nat) (c : Compiled) (brs : List (Nat × List Nat))
    (x : Nat × Nat × List ExitFact) : Option String :=
  if rcExitOk A R i c brs x then none else
  match rcTarget A i x.1 brs with
  | none => some s!"no-target@{x.1}"
  | some t =>
    if R.owner t != R.owner i then some s!"owner->{t}" else
    if !rcOffOk (R.off i) (R.off t) x.2.1 then some s!"off->{t}:{repr (R.off i)}+{x.2.1}=>{repr (R.off t)}" else
    match R.car i, R.car t with
    | some (cell, k), some b =>
      match rcMove x.2.2 cell x.2.1 b with
      | none => some s!"move->{t}:{repr cell}+{k}=>{repr b.1}+{b.2}@d{x.2.1}"
      | some k' => some s!"bounds->{t}:k{k},k'{k'},uses{usesOn x.2.2 c.rcUses},size{c.size}"
    | none, some _ => some s!"gain->{t}"
    | some _, none => some s!"lose->{t}"
    | none, none => some "?"

/-- Why the proved check fails at statement `i`, for diagnosis. -/
def checkReason (p : Sierra) (A : Annot) (tail : Bool) (i : Nat) : String :=
  let R := certOf p A tail
  match A.stmt i, A.comp i with
  | some (.invoke _ _ brs), some c =>
    if !rcSiteOk A R i c then s!"site:car={repr (R.car i)},base={repr c.rcBase}" else
    match exitsOf c.code (rcArea A R i c.code) with
    | none =>
      match squashOf c.code with
      | none => "unwalkable"
      | some x => if rcSquashOk A R i c brs then "?" else
          s!"squash:car={repr (R.car i)},base={repr x.rc}"
    | some exits => String.intercalate ";" (exits.filterMap (exitReason A R i c brs))
  | some (.call entry _ _ _), _ =>
    s!"call:car={repr (R.car i)},entry={repr (R.car entry)},next={repr (R.car (i + 1))},slot={repr (R.slot entry)},own={R.owner (i+1)}/{R.owner i}/{R.owner entry},off={repr (R.off i)}/{repr (R.off (i+1))}/{repr (R.off entry)},ret={repr (R.ret entry)},offok={rcCallOffOk R i entry}"
  | some (.ret _), _ => s!"ret:car={repr (R.car i)},slot={repr (R.slot (R.owner i))},off={repr (R.off i)},ret={repr (R.ret (R.owner i))}"
  | _, _ => "missing"

/-- The sites whose count depends on the path, for comparison with the emitted bytecode:
statement, libfunc, pc, code size, carrier register, cell offset and consumed offset, then per
walked exit its word offset, the cells its path relies on and the cells it hands on, both counted
from the site's pointer. -/
def pathSites (p : Sierra) (A : Annot) (tail : Bool) (generic : Nat → String) : List Json :=
  let R := certOf p A tail
  (List.range A.n).filterMap fun i => do
    let .invoke _ _ brs ← A.stmt i | none
    let c ← A.comp i
    let .test .. := c.rcUses | none
    let (cell, k) ← c.rcBase
    let exits ← exitsOf c.code
    let rows := exits.map fun (o, d, fs) =>
      let moved := (rcTarget A i o brs).bind (R.car ·) |>.bind (rcMove fs cell d)
      Json.arr #[.num o, .num (usesOn fs c.rcUses),
        (moved.map fun (n : Nat) => (.num (n - k : Nat) : Json)).getD .null]
    some (.arr #[.num i, .str (generic i), .num (A.pcOf i), .num c.size,
      .str (if cell.register == .ap then "ap" else "fp"), .num cell.offset, .num k,
      .arr rows.toArray])

/-- A diagnostic summary of both stages, for measurement only. `segment` is the kernel's own
verdict (`Report.rcSegment`, `rcSegmentB`), reported for comparison, and `tail` whether it rests on
the runner's `ret` after the bytecode (`Report.rcTail`); this report itself discharges nothing. -/
def report (p : Sierra) (A : Annot) (tail : Bool) (generic : Nat → String) (segment : Bool) : Json :=
  let plan := rcPlan p A
  let ss := sites A
  let stageA := ss.filterMap fun i =>
    match rcStmtB A i with
    | .ok () => none
    | .error g => some (i, g)
  let rets := (List.range A.n).filterMap fun i => (returnGap p A plan i).map (i, ·)
  let flow := plan.gaps.reverse ++ rets ++ (unreachedSites A plan).map (·, Gap.noCarrier)
  let row := fun ((i, g) : Nat × Gap) =>
    Json.arr #[.num i, .str (generic i), .str g.label]
  Json.mkObj [("format", .str "hc-check/rc-plan/v0"), ("production", .bool false),
    ("discharges", .bool false), ("sites", .num ss.length),
    ("stage_a", .bool stageA.isEmpty), ("stage_b", .bool (stageA.isEmpty && flow.isEmpty)),
    ("local_gaps", .arr (stageA.map row).toArray), ("flow_gaps", .arr (flow.map row).toArray),
    ("checked", .bool (rcValidB A (certOf p A tail))),
    ("range_segment", .bool segment), ("runtime_return", .bool tail),
    ("path_sites", .arr (pathSites p A tail generic).toArray),
    ("check_gaps", .arr ((checkGaps p A tail).map fun (i : Nat) =>
      Json.arr #[.num i, .str (generic i), .str (checkReason p A tail i)]).toArray)]

end HairyCairoChecker.V1.RcPlan
