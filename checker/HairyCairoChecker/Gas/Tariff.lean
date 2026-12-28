import HairyCairoChecker.Gas.Pointers
import HairyCairoChecker.SierraCasm.Kernel

/-! # The modelled tariff covers the machine's resources (OBL-LF-COST)

`Gas.Compose` proves that the solver's *modelled* costs are paid for: the ledger fees of the
branches an execution takes are covered by the counter and the wallet. This module checks that the
model does not understate the machine, and composes the two into one statement, `Tariffed.total`:

`100 · steps + 70 · range checks + Σ_j price_j · records_j + 800 · dictionaries + out ≤
  g0 + credit(entry) + priced wallet(entry)`

for every returning execution from a function entry, summed over the branches it takes. (The credit
is zero for a function without dictionary parameters.)

**Per branch.** The CASM fragment the kernel actually checked (`compAt`, the registry build from
the certificate's references) fits the solver's constant for that branch:
`100 · steps + 70 · range checks + 10 · holes ≤ the branch's constant`.

* `steps` is the branch's worst-case VM step count (`StepCount.upper`), including a helper's
  `call` and `ret` where the fragment has one. It is not trusted: `Impl.build_sound` and
  `Compiled.Realizes.outcome` prove that every run leaving the fragment through branch `b`
  takes exactly `br.steps.eval` steps, at most `br.steps.upper` (`Tariffed.within`).
* `range checks` is the branch's advance of the range-check pointer, read off the branch's
  output reference against the fragment's declared base (`Compiled.rcBase`), and it must equal the
  number of cells by which the statement's *Sierra relation* advances the function's range-check
  pointer (`Gas.Pointers`). A fragment without a base must have no range-check uses, and then
  this equality says it is not handed the pointer at all: nothing is assumed about it.
* `holes` is the model's memory-hole term, derived here from Sierra, never from the tariff:
  `alloc_local` reserves its type's cells (`+size`), `store_local` fills them (`-size`) and
  `branch_align` pads `ap` (`+ap`); every other libfunc has none. Holes are memory, not steps
  or builtin instances: the term moves the model's charge for a local cell from the `store_local`
  that writes it to the `alloc_local` that reserved it. The check tracks the cells reserved and not
  yet stored in each frame (`HeldOk`), so the terms of an execution sum to at least zero
  (`Tariffed.locals`) and `Tariffed.total` has no hole credit in it.

The weights `100`, `70` and `10` are upstream's `ConstCost::cost` (`HairyCairoSpec.Gas.constCost`).

**Calls and returns.** `function_call` and `return` are glue, not registry fragments. The check
decides that their code is `call rel (entry - here)` and `ret` in the artifact (`GlueCode`) and that
the call's row charges both steps. `Tariffed.call` proves what they do: one machine step enters the
callee, one machine step from a `return` in that frame resumes the caller at the next statement.

**Builtin records.** The composition's priced fee of a branch adds `Σ_j price_j · tokFee(i, b, j)`
(`Compose.tokFee`). The check requires that fee, times the record's width, to be the advance of the
corresponding builtin pointer (`RecordsAgree`). Since the pointers are followed from the function
parameters of the builtin's declared type through every statement, a libfunc that wrote records
without being charged for them would have to be handed the pointer, and would be refused.

**Dictionary squashes.** `felt252_dict_squash` has no fixed step count: its fragment carries an
account of its own steps (`Impl.account`). `Tariffed.squashed` proves that every machine run of it
takes at most `squashStepsAt` steps, a function of the dictionary's records and of the refund seen
in its results, and that those steps and its range checks fit the solver's constant plus the
statement's value-dependent cost (`Credits.dynAt`), which the ledger pays out of the prepaid credit
(`Gas.squash_spends`). `Tariffed.total` counts the squash with those value-dependent steps and range
checks. An access must fit its price less the deposit. An allocation must fit its price less `800`:
that part is what upstream prepays for the runner's own finalization of the segment arena, which
runs outside the program; the bound shows it is never spent inside.

**What is not covered.** `Tariffed.total` is about returning Sierra executions under
`strictMeaning`: it sums each branch's worst-case step count over the branches taken (a squash's on its values). It says
nothing about a run that never returns, and there is no Lean statement that the number of steps of
one whole CASM run is at most that sum; the per-branch and per-call facts (`Tariffed.within`,
`Tariffed.call`) are what ties the summands to the machine. Both limits are named in `scope`.

Refused (the receipt then stays open with an `OBL-LF-COST` reason): a statement with no kernel
fragment, a fragment with a dynamic trace account other than the squash's, a branch
count that differs from the solver's row, a range-check base without a matching output, a builtin
pointer handed to an implementation outside the pointer table or hidden in another type, a local
stored without a reservation, and any program that declares a builtin whose tokens this check does
not price (RangeCheck96, AddMod, MulMod, System unless the composition relies on the syscall host
contract, and SegmentArena unless it relies on the segment-arena contract).

**SegmentArena.** The arena segment is written only by `felt252_dict_new` and
`felt252_dict_squash`; its pointer is followed like the others (three cells each). A program
declaring it is admitted only when the composition already depends on SEGMENT-ARENA-VALIDATED
(`Composed.arena`), so its receipt names the assumption.

**System.** The System segment is written only by syscall frames. The caller's side of a
syscall (its CASM steps) is measured here like any fragment; the OS's side is paid out of the
gas the caller hands over, which is exactly the named host contract STARKNET-SYSCALL-GAS-HOST
(`HairyCairoSpec.Gas.SyscallGasHost`). A program declaring `System` is therefore admitted only
when the composition already depends on that contract (`Composed.host`), so its receipt names
the assumption; otherwise it is refused as before.
-/

namespace HairyCairoChecker.Gas.Tariff

open HairyCairoSpec HairyCairoSpec.Refine HairyCairoSpec.Casm
open HairyCairoChecker.V1
open HairyCairoChecker.Gas.Compose
open HairyCairoChecker.Gas.Credits
open HairyCairoChecker.Gas.Pointers
open HairyCairoSpec.Gas

/-- `Const` gas of the machine resources of one branch: steps and range-check cells
(`ConstCost::cost` without holes). -/
def realCost (steps rc : Nat) : Int := 100 * (steps : Int) + 70 * (rc : Int)

/-- Builtins priced by cost tokens this check does not measure. A program declaring none of them
cannot hold a pointer to one, so no fragment can consume one. -/
def foreignBuiltins : List String :=
  ["RangeCheck96", "AddMod", "MulMod", "SegmentArena", "System"]

/-- The builtins refused for a composition; `System` is admitted when the composition relies on
the syscall host contract (`host`), `SegmentArena` when it relies on the segment-arena contract
(`arena`). -/
def refusedBuiltins (host arena : Bool) : List String :=
  foreignBuiltins.filter fun b => !(host && b == "System") && !(arena && b == "SegmentArena")

/-- The program declares only builtins whose tokens are priced here (`Const`, and the builtin
record tokens Pedersen, Poseidon, Bitwise, EcOp), or, under their contracts, `System` and
`SegmentArena`. -/
def constOnly (p : V1.Sierra) (host arena : Bool) : Bool :=
  p.types.all fun (_, d) => !(refusedBuiltins host arena).contains d.generic

/-- The composition's token fee at statement `i` is the token fee of the checked implementation,
on each of its `n` branches (and branch `0` in any case). Both sides are `Compose.tokFee` of an
implementation, read once through the composition's source (`sourceAt`) and once through the
kernel's instance (`instAt`); the check only rules out the two disagreeing, it does not
measure builtin pointers itself. -/
def TokAgree (p : V1.Sierra) (md : Meta) (i : Nat) (impl : Impl) (n : Nat) : Bool :=
  (List.range (n + 1)).all fun b => (List.range tokenCount).all fun j => tokFeeAt p md i b j == tokFee impl b j

/-- The advance of a range-check pointer based at `[cell] + k`, if `r` is that pointer after
`ap` moved by `d`. -/
def advanceOf (cell : CellRef) (k d : Nat) (r : RefExpr) : Option Nat :=
  match r with
  | [.binOp .add c (.imm v)] => if c = cell.shift d ∧ (k : Int) ≤ v then some (v.toNat - k) else none
  | [.deref c] => if c = cell.shift d ∧ k = 0 then some 0 else none
  | _ => none

/-- Range-check instances branch `br` consumes: the advance of the declared pointer. -/
def rcAdvance (comp : Compiled) (br : BranchImpl) : Option Nat :=
  match comp.rcBase with
  | none => if comp.rcUses = 0 then some 0 else none
  | some (cell, k) => br.outs.findSome? (advanceOf cell k br.apChange)

/-- The cells of the type a `store_local` writes. -/
def storedSize (p : V1.Sierra) (i : Nat) : Option Nat :=
  match p.stmts[i]? with
  | some (.invoke lf _ _) => do
    let d ← p.libfuncs.lookup lf
    let ty ← d.args.head? >>= typeArg
    p.typeSize ty
  | _ => none

/-- The model's hole term of an implementation, derived from Sierra. -/
def holeTerm (p : V1.Sierra) (i : Nat) : Impl → Option Int
  | .allocLocal _ n => some n
  | .branchAlign k => some k
  | .storeLocal => (storedSize p i).map fun n => -(n : Int)
  | _ => some 0

/-- The hole term of statement `i` (zero for a call or a return). -/
def holeAt (p : V1.Sierra) (cs : Casm) (cert : Cert) (md : Meta) (i : Nat) : Int :=
  ((instAt p cs cert md i).bind fun s => holeTerm p i s.1).getD 0

/-- Local cells statement `i` reserves (positive) or stores (negative). -/
def localAt (p : V1.Sierra) (cs : Casm) (cert : Cert) (md : Meta) (i : Nat) : Int :=
  match instAt p cs cert md i with
  | some (.allocLocal _ n, _, _) => n
  | some (.storeLocal, _, _) => -(((storedSize p i).getD 0 : Nat) : Int)
  | _ => 0

/-- Machine steps of branch `b` of statement `i`, at most: the fragment's worst case, or the two
steps (`call rel` and the callee's `ret`) of a `function_call`. -/
def stepsAt (p : V1.Sierra) (cs : Casm) (cert : Cert) (md : Meta) (envs : Array (Option Env))
    (i b : Nat) : Nat :=
  match compAt p cs cert md envs i with
  | some comp => ((comp.branches[b]?).map (·.steps.upper)).getD 0
  | none => 2

/-- Machine steps of a branch taken, at most: a squash's on the values it related, `stepsAt`
otherwise. -/
def stepsTook (p : V1.Sierra) (cs : Casm) (cert : Cert) (md : Meta) (envs : Array (Option Env))
    (A : Arena) (H : Sierra.RunContext) (q : Took) : Nat :=
  if squashAt p md q.stmt then squashStepsAt A H.heap q.vals q.outs
  else stepsAt p cs cert md envs q.stmt q.branch

/-- Upstream's price of the runner's finalization of one dictionary segment, charged by
`felt252_dict_new`: eight steps. -/
def arenaPrice : Int := 800

/-- Dictionaries allocated by statement `i`. -/
def newsAt (p : V1.Sierra) (md : Meta) (i : Nat) : Int := if newAt p md i then 1 else 0

/-- What the solver's constant at statement `i` pays besides the machine: an access's deposit, an
allocation's prepaid finalization. -/
def asideAt (p : V1.Sierra) (md : Meta) (i : Nat) : Int :=
  depositAt p md i + arenaPrice * newsAt p md i

/-- What the check follows through the program, proposed by `propose` and `reserve` and decided by
`Tariffed`. -/
structure Flow where
  /-- The pointer of each priced builtin (`Pointers.kinds` order). -/
  ptr : Array Track
  /-- Local cells reserved in the frame and not stored yet, at each statement. -/
  held : Array Nat

/-- The pointer positions of builtin `k`. -/
def Flow.track (F : Flow) (k : Nat) : Track := F.ptr[k]?.getD ⟨#[], #[]⟩

/-- Cells of builtin `k` consumed by branch `b` of statement `i`. -/
abbrev Flow.cells (F : Flow) (p : V1.Sierra) (md : Meta) (k i b : Nat) : Cells :=
  cellsAt p md (F.track k) k i b

/-- Cells of builtin `k` consumed by a branch taken. -/
def Flow.took (F : Flow) (p : V1.Sierra) (md : Meta) (k : Nat) (q : Took) : Nat :=
  (F.cells p md k q.stmt q.branch).at q.vals q.outs

/-- The local cells, for `HairyCairoSpec.Gas.Holes.Sound.balance`. -/
def Flow.holes (F : Flow) (p : V1.Sierra) (cs : Casm) (cert : Cert) (md : Meta) : Holes where
  held i := F.held[i]?.getD 0
  term := localAt p cs cert md

/-- Branch `b` of a fragment, with hole term `h`, is within the solver's branch cost less `x`, and
the range checks read off its CASM output are the cells `n` its Sierra relation advances the
function's range-check pointer by. A fragment without a range-check base has `n = 0`: it is not
handed the pointer. -/
def branchWithin (comp : Compiled) (h x : Int) (n : Cells) (b : Nat) (k : BCost) : Bool :=
  match comp.branches[b]? with
  | some br =>
    match rcAdvance comp br with
    | some a => !isCall k && n == .fixed a && decide (realCost br.steps.upper a + 10 * h + x ≤ base k)
    | none => false
  | none => false

/-- The builtin records charged on branch `b` are the cells its pointers advance by, for each
builtin record token. -/
def RecordsAgree (p : V1.Sierra) (md : Meta) (F : Flow) (i b : Nat) : Prop :=
  ∀ j, j < 4 → match F.cells p md (j + 1) i b with
    | .fixed n => (n : Int) = width (j + 1) * tokFeeAt p md i b j
    | .squash => False

instance (p : V1.Sierra) (md : Meta) (F : Flow) (i b : Nat) : Decidable (RecordsAgree p md F i b) := by
  unfold RecordsAgree
  have : ∀ j, Decidable (match F.cells p md (j + 1) i b with
      | .fixed n => (n : Int) = width (j + 1) * tokFeeAt p md i b j
      | .squash => False) := fun j => by split <;> infer_instance
  infer_instance

/-- The row of a dictionary squash: one branch whose constant covers the squash's fixed cost, whose
range checks are the squash's, and whose fragment is the accounted one. -/
def SquashWithin (p : V1.Sierra) (md : Meta) (F : Flow) (i : Nat) (impl : Impl) (comp : Compiled)
    (bs : List (Nat × BCost)) : Prop :=
  match bs with
  | [(_, k)] => squashAt p md i = true ∧ impl = .dictSquash ∧ comp.branches.length = 1 ∧
      isCall k = false ∧ (HairyCairoSpec.Gas.squashFixed : Int) ≤ base k ∧
      F.cells p md 0 i 0 = .squash ∧ RecordsAgree p md F i 0 ∧ TokAgree p md i impl 1 = true
  | _ => False

instance (p : V1.Sierra) (md : Meta) (F : Flow) (i : Nat) (impl : Impl) (comp : Compiled)
    (bs : List (Nat × BCost)) : Decidable (SquashWithin p md F i impl comp bs) := by
  unfold SquashWithin; split <;> infer_instance

/-- The real resources of a statement are within its row of the solver's graph. -/
def StmtWithin (p : V1.Sierra) (cs : Casm) (cert : Cert) (md : Meta) (envs : Array (Option Env))
    (G : Array GStmt) (F : Flow) (i : Nat) : Prop :=
  match G[i]? with
  | some none => (instAt p cs cert md i).isNone = true
  | some (some [(_, .call _ c add)]) =>
    (instAt p cs cert md i).isNone = true ∧ add = false ∧ realCost 2 0 ≤ c ∧
      F.cells p md 0 i 0 = .fixed 0 ∧ RecordsAgree p md F i 0 ∧ squashAt p md i = false ∧
      newsAt p md i = 0
  | some (some bs) =>
    match instAt p cs cert md i, compAt p cs cert md envs i with
    | some (impl, _, _), some comp =>
      if impl.account.isSome then SquashWithin p md F i impl comp bs else
      match holeTerm p i impl with
      | some h =>
        squashAt p md i = false ∧ comp.branches.length = bs.length ∧
          TokAgree p md i impl bs.length = true ∧
          ∀ b, b < bs.length → RecordsAgree p md F i b ∧
            ∀ q, bs[b]? = some q → branchWithin comp h (asideAt p md i) (F.cells p md 0 i b) b q.2 = true
      | none => False
    | _, _ => False
  | none => False

instance (p : V1.Sierra) (cs : Casm) (cert : Cert) (md : Meta) (envs : Array (Option Env))
    (G : Array GStmt) (F : Flow) (i : Nat) : Decidable (StmtWithin p cs cert md envs G F i) := by
  unfold StmtWithin
  split
  · infer_instance
  · infer_instance
  · split
    · split
      · infer_instance
      · split <;> infer_instance
    · infer_instance
  · infer_instance

/-- The two instructions a call and a return row stand for are the ones in the artifact:
`call rel (entry - here)` at a call, `ret` at a return. -/
def GlueCode (p : V1.Sierra) (cs : Casm) (cert : Cert) (md : Meta) (i : Nat) : Prop :=
  match strictMeaning p md i with
  | some (.ret _) => sliceB cs.bytecode (pcOfCert cert i) retInstr.words = true
  | some (.call e _ _ _) =>
    let k : Int := (pcOfCert cert e : Int) - pcOfCert cert i
    (callInstr k).valid = true ∧ sliceB cs.bytecode (pcOfCert cert i) (callInstr k).words = true ∧
      pcOfCert cert (i + 1) = pcOfCert cert i + 2 ∧ pcOfCert cert e ≤ cs.bytecode.size
  | _ => True

instance (p : V1.Sierra) (cs : Casm) (cert : Cert) (md : Meta) (i : Nat) :
    Decidable (GlueCode p cs cert md i) := by
  unfold GlueCode; split <;> infer_instance

/-- A statement stores no more local cells than its frame holds; a callee's frame starts with
none. -/
def HeldOk (p : V1.Sierra) (cs : Casm) (cert : Cert) (md : Meta) (F : Flow) (i : Nat) : Prop :=
  let h := F.holes p cs cert md
  match strictMeaning p md i with
  | some (.invoke _ _ brs) => ∀ q ∈ brs, (h.held q.1 : Int) ≤ h.held i + h.term i
  | some (.call e _ _ _) => h.held e = 0 ∧ (h.held (i + 1) : Int) ≤ h.held i + h.term i
  | _ => True

instance (p : V1.Sierra) (cs : Casm) (cert : Cert) (md : Meta) (F : Flow) (i : Nat) :
    Decidable (HeldOk p cs cert md F i) := by
  unfold HeldOk; dsimp only; split <;> infer_instance

/-- The conditions on a function entry: each pointer is the parameter of its builtin's type, and
no local cell is held. -/
def EntryFlow (p : V1.Sierra) (F : Flow) (f : SFunc) : Prop :=
  F.held[f.entry]?.getD 0 = 0 ∧ ∀ k, k < kinds.length → EntryPtr p (F.track k) k f

instance (p : V1.Sierra) (F : Flow) (f : SFunc) : Decidable (EntryFlow p F f) := by
  unfold EntryFlow; infer_instance

/-- **The decided tariff check** over the composition domain. -/
structure Tariffed (p : V1.Sierra) (cs : Casm) (cert : Cert) (md : Meta) (r : Report)
    (C : Composed p md r) where
  /-- The positions of the builtin pointers and the local cells held. -/
  flow : Flow
  /-- No resource is priced outside `Const` and the builtin record tokens. -/
  const : constOnly p C.host C.arena = true
  /-- No other type can carry a builtin pointer. -/
  bare : barePointers p = true
  /-- Every statement of the domain is within its row. -/
  stmts : ∀ i, i < C.graph.size → inDom C.own i = true →
    StmtWithin p cs cert md r.envs C.graph flow i
  /-- Calls and returns are the artifact's `call rel` and `ret`. -/
  glue : ∀ i, i < C.graph.size → inDom C.own i = true → GlueCode p cs cert md i
  /-- Every builtin pointer is followed through every statement. -/
  ptrs : ∀ k, k < kinds.length → ∀ i, i < C.graph.size → inDom C.own i = true →
    PtrOk p md (flow.track k) k i
  /-- Every stored local cell was reserved in its frame. -/
  held : ∀ i, i < C.graph.size → inDom C.own i = true → HeldOk p cs cert md flow i
  /-- Every function entry holds its declared pointers and no local cell. -/
  entries : ∀ f ∈ p.funcs, EntryFlow p flow f

/-- The theorem a receipt cites for `lf_cost = "ok"`. -/
def theoremName : String := "HairyCairoChecker.Gas.Tariff.Tariffed.total"

/-- What `lf_cost = "ok"` covers, recorded in the receipt: `Tariffed.total` bounds, for every
returning Sierra execution from a function entry, the machine steps (each `function_call`'s `call`
and `ret` included), range checks and builtin records summed over the branches it takes. -/
def scope : String :=
  "returning executions: sum over branches taken of steps (call+ret included), range checks and builtin records = the builtin pointers' advances, a dictionary squash's by its records and refund; 800 per dictionary set aside for the runner's arena finalization; holes balanced; prefixes and one whole-run VM step count not covered"

theorem compAt_build {p : V1.Sierra} {cs : Casm} {cert : Cert} {md : Meta}
    {envs : Array (Option Env)} {i : Nat} {impl : Impl} {args : List Nat} {brs : List SBranch}
    {comp : Compiled} (hi : instAt p cs cert md i = some (impl, args, brs))
    (hc : compAt p cs cert md envs i = some comp) :
    ∃ ins, impl.build (jumpOffset cert i brs) ins = some comp := by
  unfold compAt at hc
  rw [hi] at hc
  simp only [Option.bind_eq_bind, Option.bind_some] at hc
  cases he : envAt envs i with
  | none => rw [he] at hc; cases hc
  | some E =>
    rw [he] at hc
    simp only [Option.bind_some] at hc
    cases hg : Refine.Env.get E args with
    | none => rw [hg] at hc; cases hc
    | some ins => rw [hg] at hc; exact ⟨ins, hc⟩

theorem mem_evalRefs {mem : Memory} {t : Registers} :
    ∀ {rs : List RefExpr} {vs : List Value} {r : RefExpr}, evalRefs mem t rs = some vs → r ∈ rs →
      ∃ v, r.eval mem t = some v ∧ v ∈ vs
  | [], _, _, _, h => by cases h
  | r' :: rs, vs, r, he, hm => by
    obtain ⟨v, vs', hv, hvs, rfl⟩ := evalRefs_cons.mp he
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨v, hv, List.mem_cons_self⟩
    · obtain ⟨w, hw, hw'⟩ := mem_evalRefs hvs hm
      exact ⟨w, hw, List.mem_cons_of_mem _ hw'⟩

/-- The advance read off a branch is the run's actual pointer advance. -/
theorem rcAdvance_value {comp : Compiled} {br : BranchImpl} {a : Nat} {cell : CellRef} {k : Nat}
    {mem : Memory} {s t : Registers} {outs : List Value} {x : Felt}
    (adv : rcAdvance comp br = some a) (base : comp.rcBase = some (cell, k))
    (ap : t.ap = s.ap + br.apChange) (fp : t.fp = s.fp) (ev : evalRefs mem t br.outs = some outs)
    (hx : cell.read mem s = some x) :
    [x + Felt.ofInt ((k + a : Nat) : Int)] ∈ outs := by
  unfold rcAdvance at adv
  rw [base] at adv
  obtain ⟨r, hr, hra⟩ := List.exists_of_findSome?_eq_some adv
  obtain ⟨v, hv, hmem⟩ := mem_evalRefs ev hr
  have rd : (cell.shift br.apChange).read mem t = some x := by
    rw [CellRef.read_shift ap fp]; exact hx
  unfold advanceOf at hra
  split at hra
  · rename_i c w
    split at hra
    · rename_i hc
      obtain ⟨rfl, hk⟩ := hc
      cases hra
      have e := evalRefs_buffer (k := w) rd
      rw [hv] at e
      cases e
      have hw : (((k + (w.toNat - k) : Nat)) : Int) = w := by omega
      rw [hw]; exact hmem
    · cases hra
  · rename_i c
    split at hra
    · rename_i hc
      obtain ⟨rfl, rfl⟩ := hc
      cases hra
      simp only [RefExpr.eval, List.mapM_cons, List.mapM_nil, CellExpr.eval, rd, Option.bind_eq_bind,
        Option.bind_some, Option.pure_def, Option.some.injEq] at hv
      subst hv
      have z : Felt.ofInt (((0 + 0 : Nat)) : Int) = 0 := by decide
      rw [z, Fin.add_zero]; exact hmem
    · cases hra
  · cases hra

/-! ## The row of a statement -/

/-- What `StmtWithin` says, by the kind of the row. The conditions on the constants stay as the check
states them, so that the theorem that needs one reads it off the check. -/
inductive Row (p : V1.Sierra) (cs : Casm) (cert : Cert) (md : Meta) (envs : Array (Option Env))
    (G : Array GStmt) (F : Flow) (i : Nat) : Prop
  /-- A return has no fragment. -/
  | ret : G[i]? = some none → instAt p cs cert md i = none → Row p cs cert md envs G F i
  /-- A call pays for its two steps. -/
  | call {t e : Nat} {c : Int} {add : Bool} : G[i]? = some (some [(t, .call e c add)]) →
      instAt p cs cert md i = none → StmtWithin p cs cert md envs G F i → Row p cs cert md envs G F i
  /-- A dictionary squash pays its fixed cost. -/
  | squash {t : Nat} {k : BCost} {args : List Nat} {brs : List SBranch} {comp : Compiled} :
      G[i]? = some (some [(t, k)]) → instAt p cs cert md i = some (.dictSquash, args, brs) →
      SquashWithin p md F i .dictSquash comp [(t, k)] → Row p cs cert md envs G F i
  /-- Each branch of another fragment pays for its steps, range checks and holes. -/
  | plain {impl : Impl} {args : List Nat} {brs : List SBranch} {comp : Compiled}
      {bs : List (Nat × BCost)} {h : Int} : G[i]? = some (some bs) →
      instAt p cs cert md i = some (impl, args, brs) → compAt p cs cert md envs i = some comp →
      impl.account = none → holeTerm p i impl = some h → squashAt p md i = false →
      comp.branches.length = bs.length → TokAgree p md i impl bs.length = true →
      (∀ b (q : Nat × BCost), bs[b]? = some q → RecordsAgree p md F i b ∧ ∃ br a, comp.branches[b]? = some br ∧
        rcAdvance comp br = some a ∧
        branchWithin comp h (asideAt p md i) (F.cells p md 0 i b) b q.2 = true) → Row p cs cert md envs G F i

theorem StmtWithin.row {p : V1.Sierra} {cs : Casm} {cert : Cert} {md : Meta}
    {envs : Array (Option Env)} {G : Array GStmt} {F : Flow} {i : Nat}
    (ok : StmtWithin p cs cert md envs G F i) : Row p cs cert md envs G F i := by
  have whole := ok
  unfold StmtWithin at ok
  split at ok
  · rename_i hrow; exact .ret hrow (Option.isNone_iff_eq_none.mp ok)
  · rename_i hrow; exact .call hrow (Option.isNone_iff_eq_none.mp ok.1) whole
  · rename_i bs _ hrow
    split at ok
    case h_2 => exact ok.elim
    rename_i impl args brs comp hi hc
    split at ok
    · have row := ok
      unfold SquashWithin at ok
      split at ok
      · obtain ⟨-, rfl, -⟩ := ok
        exact .squash hrow hi row
      · exact ok.elim
    · rename_i fixed
      split at ok
      case h_2 => exact ok.elim
      rename_i h hh
      obtain ⟨nsq, len, tok, all⟩ := ok
      refine .plain hrow hi hc (by simpa using fixed) hh nsq len tok fun b q hq => ?_
      obtain ⟨recs, w⟩ := all b (List.getElem?_eq_some_iff.mp hq).choose
      have within := w q hq
      have w := within
      unfold branchWithin at w
      split at w
      case h_2 => cases w
      rename_i br hbr
      split at w
      case h_2 => cases w
      rename_i a adv
      exact ⟨recs, br, a, hbr, adv, within⟩
  · exact ok.elim

private theorem inGraph {p : V1.Sierra} {md : Meta} {r : Report} {C : Composed p md r} {i : Nat}
    (d : inDom C.own i = true) : i < C.graph.size := C.size ▸ inDom_lt d

theorem Tariffed.at {p : V1.Sierra} {cs : Casm} {cert : Cert} {md : Meta} {r : Report}
    {C : Composed p md r} (T : Tariffed p cs cert md r C) {i : Nat} (d : inDom C.own i = true) :
    Row p cs cert md r.envs C.graph T.flow i := (T.stmts i (inGraph d) d).row

/-- A squash sets nothing aside. -/
private theorem squash_aside {p : V1.Sierra} {md : Meta} {i : Nat} (sq : squashAt p md i = true) :
    depositAt p md i = 0 ∧ newsAt p md i = 0 := by
  obtain ⟨_, _, src⟩ := squash_source sq
  simp [depositAt, newsAt, newAt, src]

/-- **The machine does not outrun the model.** At every statement of the composition domain
whose kernel fragment is `comp`, with a fixed step count (every fragment but the dictionary
squash's, for which see `Tariffed.squashed`), every run of that fragment (in any memory and from any entry
its refinement covers) that leaves it does so through some branch `b` after `n` steps and
advancing the range-check pointer by `a` (the output holds the entry pointer plus `a`; `a` is
also the advance of the tracked Sierra pointer), with
`100 · n + 70 · a + 10 · h` at most the ledger fee of branch `b`: the amount
`Composed.discharges` sums into the modelled cost. `h` is the model's hole term (`holeTerm`). An
access's fee is what is left after its deposit, and an allocation's fee has `800` to spare. -/
theorem Tariffed.within {p : V1.Sierra} {cs : Casm} {cert : Cert} {md : Meta} {r : Report}
    {C : Composed p md r} (T : Tariffed p cs cert md r C) {i : Nat} (dom : inDom C.own i = true)
    {impl : Impl} {args : List Nat} {brs : List SBranch} {comp : Compiled}
    (hi : instAt p cs cert md i = some (impl, args, brs))
    (hc : compAt p cs cert md r.envs i = some comp) (fixed : impl.account = none) (A : Arena) :
    ∃ ins h, impl.build (jumpOffset cert i brs) ins = some comp ∧ holeTerm p i impl = some h ∧
      ∀ {mem s t n vals origin size offset ws enabled},
        impl.helper.all (fun r => r.placed size offset ws) = true →
        s.pc = origin + offset → Loaded mem origin ws → origin + ws.length < 2 ^ 64 →
        comp.Setting (impl.sem ⟨mem, origin + ws.length⟩) ins mem s vals → s.fp < 2 ^ 64 →
        (0 < comp.size → ∀ v, Step mem s v → v.ap < 2 ^ 64) →
        RunIn mem (fun pc => fragmentPc impl.helper s.pc comp.size pc ∧
          programPc mem enabled origin size (origin + ws.length) pc) n s t →
        ¬ fragmentPc impl.helper s.pc comp.size t.pc →
        ∃ b outs a, comp.Outcome (impl.sem ⟨mem, origin + ws.length⟩) mem s t n vals b outs ∧
          n ≤ stepsAt p cs cert md r.envs i b ∧ T.flow.cells p md 0 i b = .fixed a ∧
          realCost n a + 10 * h + arenaPrice * newsAt p md i +
              tokenSum (Sierra.RunContext.prices ⟨mem, origin + ws.length⟩) (tokFeeAt p md i b) ≤
            (C.L ⟨mem, origin + ws.length⟩ A).fee i b ∧
          ∀ cell k x, comp.rcBase = some (cell, k) → cell.read mem s = some x →
            [x + Felt.ofInt ((k + a : Nat) : Int)] ∈ outs := by
  obtain ⟨ins, hb⟩ := compAt_build hi hc
  cases T.at dom with
  | ret _ no | call _ no => cases hi.symm.trans no
  | squash _ hi' => cases hi.symm.trans hi'; cases fixed
  | @plain _ _ _ _ bs h hrow hi' hc' _ hh _ len _ all =>
    cases hi.symm.trans hi'
    cases hc.symm.trans hc'
    refine ⟨ins, h, hb, hh, ?_⟩
    intro mem s t n vals origin size offset ws enabled place start load bounded setting frame after
      run exit
    have proof := Impl.build_sound hb
    rw [fixed] at proof
    obtain ⟨b, outs, out⟩ := Compiled.Realizes.outcome (proof : comp.Realizes impl.helper impl.sem ins)
      place start load bounded setting frame after run exit
    obtain ⟨br, hbr, _, hap, hfp, steps, ev, _⟩ := id out
    have lt : b < bs.length := len ▸ (List.getElem?_eq_some_iff.mp hbr).choose
    obtain ⟨q, hq⟩ : ∃ q, bs[b]? = some q := ⟨_, List.getElem?_eq_getElem lt⟩
    obtain ⟨-, br', a, hbr', adv, w⟩ := all b _ hq
    cases hbr.symm.trans hbr'
    simp only [branchWithin, hbr, adv, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq] at w
    obtain ⟨⟨nc, same⟩, w⟩ := w
    have le := StepCount.eval_le_upper br.steps mem s
    have at_ : stepsAt p cs cert md r.envs i b = br.steps.upper := by simp [stepsAt, hc, hbr]
    refine ⟨b, outs, a, out, by omega, same, ?_, fun cell k x hbase hx => rcAdvance_value adv hbase hap hfp ev hx⟩
    show _ ≤ feeOf C.graph C.w i b - _ + _
    rw [feeOf_of hrow hq nc]
    unfold realCost asideAt at w
    unfold realCost
    omega

/-- **The machine cost of a dictionary squash.** At every squash of the composition domain, every run
of the kernel's fragment that leaves it does so by the squash relation, after `n` steps with `n` at
most `squashStepsAt` of the values related, and, when the squash finalizes a row of the validated
segment arena `A`, `100 · n + 70 · range checks` is at most the ledger's cost of the statement on
those values: its fee and its value-dependent cost. -/
theorem Tariffed.squashed {p : V1.Sierra} {cs : Casm} {cert : Cert} {md : Meta} {r : Report}
    {C : Composed p md r} (T : Tariffed p cs cert md r C) {i : Nat} (dom : inDom C.own i = true)
    {args : List Nat} {brs : List SBranch} {comp : Compiled}
    (hi : instAt p cs cert md i = some (.dictSquash, args, brs))
    (hc : compAt p cs cert md r.envs i = some comp) (A : Arena) :
    ∃ ins, Impl.dictSquash.build (jumpOffset cert i brs) ins = some comp ∧
      ∀ {limit mem s t n vals}, A.Valid mem → SquashBound A mem vals →
        comp.Setting (Impl.dictSquash.sem ⟨mem, limit⟩) ins mem s vals →
        s.pc + comp.size < 2 ^ 64 → s.fp < 2 ^ 64 →
        RunS mem (fun u => InRange s.pc comp.size u.pc ∧ u.ap < 2 ^ 64) n s t →
        ¬ InRange s.pc comp.size t.pc →
        ∃ outs, (Impl.dictSquash.sem ⟨mem, limit⟩).rel 0 vals outs ∧
          n ≤ squashStepsAt A mem vals outs ∧
          realCost n (squashChecks vals outs) +
              tokenSum (Sierra.RunContext.prices ⟨mem, limit⟩) (tokFeeAt p md i 0) ≤
            (C.L ⟨mem, limit⟩ A).fee i 0 + (C.L ⟨mem, limit⟩ A).dyn i 0 vals outs := by
  obtain ⟨ins, hb⟩ := compAt_build hi hc
  refine ⟨ins, hb, ?_⟩
  intro limit mem s t n vals valid bound setting fit frame run exit
  obtain ⟨-, dynamic⟩ := Impl.build_sound hb
  obtain ⟨b, outs, br, d, -, -, -, -, -, rel, acc⟩ :=
    dynamic limit mem s t n vals setting fit frame run exit
  obtain ⟨rfl, r, g, a, e, r', g', a', q, q', u, hv, ho, tr, hn, -⟩ := acc
  have steps := squash_steps (H := ⟨mem, limit⟩) valid bound hv ho tr
  have spends := (HairyCairoSpec.Gas.squash_spends (H := ⟨mem, limit⟩) valid bound rel).2
  dsimp only at steps spends
  refine ⟨outs, rel, by omega, ?_⟩
  cases T.at dom with
  | ret _ no | call _ no => cases hi.symm.trans no
  | plain _ hi' _ fixed => cases hi.symm.trans hi'; cases fixed
  | squash hrow _ ok =>
    obtain ⟨sq, -, -, nc, le, -⟩ := ok
    show _ ≤ feeOf C.graph C.w i 0 - depositAt p md i + _ + dynAt p md A ⟨mem, limit⟩ i vals outs
    rw [feeOf_of hrow rfl nc]
    simp only [dynAt, sq, ↓reduceIte, (squash_aside sq).1]
    unfold realCost
    omega

/-- **One builtin record per builtin record libfunc.** At a statement of the composition domain
whose checked implementation is a builtin record libfunc, the composition charges one instance
of its token on its (single) branch, and every run of its relation (which its CASM refines,
`Tariffed.within`) leaves through branch `0` advancing the builtin pointer by exactly one
record of `op.width` cells. -/
theorem Tariffed.records {p : V1.Sierra} {cs : Casm} {cert : Cert} {md : Meta} {r : Report}
    {C : Composed p md r} (T : Tariffed p cs cert md r C) {i : Nat} (dom : inDom C.own i = true)
    {op : Sierra.Builtin} {args : List Nat} {brs : List SBranch}
    (hi : instAt p cs cert md i = some (.builtin op, args, brs)) :
    tokFeeAt p md i 0 (builtinToken op) = 1 ∧
      ∀ H b vals outs, ((Impl.builtin op).sem H).rel b vals outs →
        b = 0 ∧ ∃ ptr rest rest', vals = [ptr] :: rest ∧
          outs = [ptr + Felt.ofNat' op.width] :: rest' := by
  refine ⟨?_, ?_⟩
  · cases T.at dom with
    | ret _ no | call _ no => cases hi.symm.trans no
    | squash _ hi' => cases hi.symm.trans hi'
    | plain _ hi' _ _ _ _ _ agree _ =>
      cases hi.symm.trans hi'
      unfold TokAgree at agree
      have := List.all_eq_true.mp agree 0 (List.mem_range.mpr (Nat.succ_pos _))
      have := List.all_eq_true.mp this (builtinToken op)
        (List.mem_range.mpr (by cases op <;> decide))
      simp only [beq_iff_eq] at this
      rw [this]
      simp [tokFee, tokRecords]
  · rintro H b vals outs ⟨rfl, ptr, xs, ys, rfl, rfl, -⟩
    exact ⟨rfl, ptr, _, _, rfl, rfl⟩

/-! ## Whole executions -/

section Whole

variable {p : V1.Sierra} {cs : Casm} {cert : Cert} {md : Meta} {r : Report} {C : Composed p md r}

/-- One row: the machine resources of a branch taken at a state of `R` are within its ledger cost. -/
theorem Tariffed.row (T : Tariffed p cs cert md r C) (H : Sierra.RunContext) (A : Arena)
    {R : Nat → Env Value → Prop}
    (arena : C.arena = true → ArenaBound (strictMeaning p md) H R A) {q : Took}
    (d : inDom C.own q.stmt = true) (tk : Taken (strictMeaning p md) H R q) :
    100 * (stepsTook p cs cert md r.envs A H q : Int) + 70 * (T.flow.took p md 0 q : Int) +
        10 * holeAt p cs cert md q.stmt + arenaPrice * newsAt p md q.stmt +
        tokenSum H.prices (tokFeeAt p md q.stmt q.branch) ≤ (C.L H A).cost q ∧
      RecordsAgree p md T.flow q.stmt q.branch := by
  obtain ⟨i, b, vals, outs⟩ := q
  dsimp only at d ⊢
  have comp := (C.stmtAt d).2
  have fits : ∀ bs, C.graph[i]? = some (some bs) → b < bs.length := by
    intro bs hrow
    rcases tk with ⟨sem, args, brs, hp, lt, -⟩ | ⟨e, ps, args, xs, hp, rfl, -⟩
    · simp only at hp lt
      simp only [hp, InvokeCheck, hrow] at comp
      omega
    · simp only at hp
      simp only [hp, CallCheck, hrow] at comp
      split at comp
      · rename_i eq; cases eq; exact Nat.zero_lt_one
      · exact comp.elim
  show _ ≤ feeOf C.graph C.w i b - depositAt p md i + _ + dynAt p md A H i vals outs ∧ _
  unfold stepsTook Flow.took
  dsimp only
  cases T.at d with
  | ret hrow _ =>
    rcases tk with ⟨sem, args, brs, hp, -⟩ | ⟨e, ps, args, xs, hp, -⟩
    · simp only at hp; simp only [hp, InvokeCheck, hrow] at comp
    · simp only at hp; simp only [hp, CallCheck, hrow] at comp
  | @call t e c _ hrow no ok =>
    simp only [StmtWithin, hrow] at ok
    obtain ⟨-, rfl, le, zero, recs, nsq, nnew⟩ := ok
    have lt := fits _ hrow
    obtain rfl : b = 0 := by simpa using lt
    have steps : stepsAt p cs cert md r.envs i 0 = 2 := by simp [stepsAt, compAt, no]
    have holes : holeAt p cs cert md i = 0 := by simp [holeAt, no]
    have fee : feeOf C.graph C.w i 0 = c := by simp [feeOf, hrow]
    have dep : depositAt p md i = 0 := by
      rcases tk with ⟨sem, args, brs, hp, -⟩ | ⟨e, ps, args, xs, hp, -⟩
      · simp only at hp
        simp only [hp, InvokeCheck, hrow] at comp
        have := comp.2 0 (by omega)
        unfold BranchAt at this
        split at this
        · rename_i e1 e2; cases e2; cases this.2.1
        · exact this.elim
      · simp only at hp
        simp only [hp, CallCheck, hrow] at comp
        exact comp.2.2.2.2.2.2.2.2.2.2.2.2
    refine ⟨?_, recs⟩
    simp only [nsq, dynAt, Bool.false_eq_true, ↓reduceIte]
    rw [steps, holes, fee, zero, nnew, dep]
    show 100 * _ + 70 * ((0 : Nat) : Int) + _ + _ + _ ≤ _
    unfold realCost at le
    omega
  | squash hrow hi ok =>
    obtain ⟨sq, -, -, nc, le, cells, recs, -⟩ := ok
    obtain rfl : b = 0 := by simpa using fits _ hrow
    refine ⟨?_, recs⟩
    have holes : holeAt p cs cert md i = 0 := by simp [holeAt, hi, holeTerm]
    have spends : 100 * (squashStepsAt A H.heap vals outs : Int) +
        70 * (squashChecks vals outs : Int) ≤
        squashFixed + squashDyn A H.heap vals outs := by
      rcases tk with ⟨sem, args, brs, hp, -, rel, V, rv, hv⟩ | ⟨e, ps, args, xs, hp, -⟩
      · exact (C.squash_spends H A arena d sq hp rv hv rel).2
      · simp only at hp
        simp only [hp, CallCheck, hrow] at comp
        split at comp
        · rename_i eq; cases eq; cases nc
        · exact comp.elim
    simp only [sq, dynAt, ↓reduceIte]
    rw [cells, feeOf_of hrow rfl nc, holes, (squash_aside sq).1, (squash_aside sq).2]
    show _ + 70 * ((squashChecks vals outs : Nat) : Int) + _ + _ + _ ≤ _
    omega
  | @plain _ _ _ _ bs h hrow hi hc _ hh nsq _ _ all =>
    obtain ⟨q, hq⟩ : ∃ q, bs[b]? = some q := ⟨_, List.getElem?_eq_getElem (fits _ hrow)⟩
    obtain ⟨recs, br, a, hbr, adv, w⟩ := all b _ hq
    simp only [branchWithin, hbr, adv, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq] at w
    obtain ⟨⟨nc, same⟩, w⟩ := w
    refine ⟨?_, recs⟩
    have steps : stepsAt p cs cert md r.envs i b = br.steps.upper := by simp [stepsAt, hc, hbr]
    have holes : holeAt p cs cert md i = h := by simp [holeAt, hi, hh]
    simp only [nsq, dynAt, Bool.false_eq_true, ↓reduceIte]
    rw [steps, holes, feeOf_of hrow hq nc, same]
    show _ + 70 * ((a : Nat) : Int) + _ + _ + _ ≤ _
    unfold realCost asideAt at w
    omega

theorem local_le_hole (i : Nat) : localAt p cs cert md i ≤ holeAt p cs cert md i := by
  unfold localAt holeAt
  split
  · rename_i h; simp [h, holeTerm]
  · rename_i h; rw [h]; cases e : storedSize p i <;> simp [holeTerm, e]
  · rename_i no
    cases h : instAt p cs cert md i with
    | none => simp
    | some s =>
      obtain ⟨impl, args, brs⟩ := s
      simp only [Option.bind_some]
      unfold holeTerm
      split
      · simp
      · simp
      · exact (no _ _ h).elim
      · simp

/-- The pointer of each priced builtin is accounted for. -/
theorem Tariffed.cursors (T : Tariffed p cs cert md r C) {k : Nat} (hk : k < kinds.length)
    (H : Sierra.RunContext) :
    ((T.flow.track k).cursors p md k).Sound (strictMeaning p md) (fun i => inDom C.own i = true) H :=
  cursors_sound (fun i d => T.ptrs k hk i (inGraph d) d) H

/-- The local cells are accounted for. -/
theorem Tariffed.locals (T : Tariffed p cs cert md r C) :
    (T.flow.holes p cs cert md).Sound (strictMeaning p md) (fun i => inDom C.own i = true) where
  invoke := by
    intro i sem args brs d hp b t xs br
    have ok := T.held i (inGraph d) d
    unfold HeldOk at ok
    simp only [hp] at ok
    exact ok _ (List.mem_of_getElem? br)
  call := by
    intro i e ps args xs d hp
    have ok := T.held i (inGraph d) d
    unfold HeldOk at ok
    simp only [hp] at ok
    exact ok

/-- Cells of builtin `k` consumed along a trace. -/
def Tariffed.uses (T : Tariffed p cs cert md r C) (k : Nat) (π : List Took) : Nat :=
  ((T.flow.track k).cursors p md k).uses π

private theorem total_tokenSum (ps : Nat → Int) (f : Nat → Nat → Nat → Int) (π : List Took) :
    total (fun i b => tokenSum ps (f i b)) π = tokenSum ps fun j => total (fun i b => f i b j) π := by
  induction π with
  | nil => exact (tokenSum_zero ps).symm
  | cons q π ih =>
    simp only [total_cons, ih, ← tokenSum_add]

/-- The modelled cost of a given returning execution is paid for: the second half of
`Composed.discharges`, for the cost along its trace. -/
theorem paid (C : Composed p md r) {f : SFunc} (hf : f ∈ p.funcs) {H : Sierra.RunContext}
    {A : Arena} {V : Env Value} {g0 : Int} (lv : level (C.L H A) f.entry V = some g0)
    (pins : PinsHold (C.L H A) f.entry V) (widths : WidthsHold (C.credits.widAt f.entry) V)
    (budget : g0 + (C.L H A).cred f.entry V + (C.L H A).w f.entry < 2^64)
    (host : C.host = true → SyscallGasHost (strictMeaning p md) H f.entry V)
    (arena : C.arena = true → ArenaHost (strictMeaning p md) H f.entry V A)
    {vs : List Value} {π : List Took} (tr : Traced (strictMeaning p md) H f.entry V vs π) :
    ∃ out, outLevel (C.L H A) f.entry vs = some out ∧ 0 ≤ out ∧
      out + (C.L H A).credOut f.entry vs + amount (C.L H A).cost π ≤
        g0 + (C.L H A).cred f.entry V + (C.L H A).w f.entry := by
  have S := C.sound_from hf widths host arena
  have entry := C.entries f hf
  have we := C.wallet_nonneg H A entry.1
  have r0 : resVal (C.L H A) f.entry V = 0 :=
    resVal_none entry.2.2.2
  obtain ⟨-, out, ol, pos, le⟩ := S.costed closed_prefix
    (Traced.costed (L := C.L H A) tr (dynAt_call p md A H)) entry.1 lv (by rw [r0]; omega) we pins .here
  exact ⟨out, ol, pos, by omega⟩

/-- **Machine cost of a whole execution.** For every function of the program and every returning
execution from its entry, under the hypotheses of `Composed.discharges`, there is a list `π` of
the branches the execution takes (callees included) such that:

* `100 · steps + 70 · range checks + Σ_j price_j · records_j + 800 · dictionaries + out +
  returned credit ≤ g0 + credit(entry) + priced wallet(entry)`, with `out` the returned counter.
  `steps` sums `stepsTook` over `π`: each fragment branch's worst-case step count, which bounds the
  steps of every machine run of it (`Tariffed.within`; a dictionary squash's, on the values it
  relates, `Tariffed.squashed`), and two steps for each call (`Tariffed.call`). `dictionaries`
  counts the allocations. Both credits are those of dictionaries passed in and out, never negative
  and zero for a function without them (`Composed.entry_credit`);
* **range checks and records are pointer advances**: for each of the six builtins, a function
  that takes its pointer returns that pointer advanced by exactly the cells counted, one per range
  check and `width` per record, and the count is zero in a function whose signature has none.

No memory-hole credit is left in the bound: the hole terms of `π` sum to at least zero because
every stored local cell was reserved in its frame (`Tariffed.locals`). -/
theorem Tariffed.total (T : Tariffed p cs cert md r C) {f : SFunc} (hf : f ∈ p.funcs)
    {H : Sierra.RunContext} {A : Arena} {V : Env Value} {g0 : Int} (lv : level (C.L H A) f.entry V = some g0)
    (pins : PinsHold (C.L H A) f.entry V) (widths : WidthsHold (C.credits.widAt f.entry) V)
    (budget : g0 + (C.L H A).cred f.entry V + (C.L H A).w f.entry < 2^64)
    (host : C.host = true → SyscallGasHost (strictMeaning p md) H f.entry V)
    (arena : C.arena = true → ArenaHost (strictMeaning p md) H f.entry V A)
    {vs : List Value} (ret : Returns (strictMeaning p md) H f.entry V vs) :
    ∃ π out, Traced (strictMeaning p md) H f.entry V vs π ∧
      outLevel (C.L H A) f.entry vs = some out ∧ 0 ≤ out ∧
      100 * amount (fun q => (stepsTook p cs cert md r.envs A H q : Int)) π + 70 * (T.uses 0 π : Int) +
          tokenSum H.prices (fun j => total (fun i b => tokFeeAt p md i b j) π) +
          arenaPrice * total (fun i _ => newsAt p md i) π + out + (C.L H A).credOut f.entry vs ≤
        g0 + (C.L H A).cred f.entry V + (C.L H A).w f.entry ∧
      (∀ j, j < 4 → (T.uses (j + 1) π : Int) = width (j + 1) * total (fun i b => tokFeeAt p md i b j) π) ∧
      ∀ k, k < kinds.length →
        (f.params.filter (fun q => isKind p k q.2) = [] → T.uses k π = 0) ∧
        ∀ x (ptr : Felt), (f.params.filter fun q => isKind p k q.2).map (·.1) = [x] →
          V.find? x = some [ptr] →
          vs[f.rets.findIdx (isKind p k)]? = some [ptr + Felt.ofNat' (T.uses k π)] := by
  obtain ⟨π, tr⟩ := Traced.of_returns ret
  obtain ⟨out, ol, pos, le⟩ := paid C hf lv pins widths budget host arena tr
  have d : inDom C.own f.entry = true := (C.entries f hf).1
  have mem := tr.mem C.edges (closed_prefix (P := strictMeaning p md) (H := H)
    (i0 := f.entry) (V0 := V)) d .here
  have flow := T.entries f hf
  refine ⟨π, out, tr, ol, pos, ?_, fun j hj => ?_, fun k hk => ?_⟩
  · have rows := amount_le (π := π)
      (F := fun q => 100 * (stepsTook p cs cert md r.envs A H q : Int) +
        70 * (T.flow.took p md 0 q : Int) + 10 * holeAt p cs cert md q.stmt +
          arenaPrice * newsAt p md q.stmt + tokenSum H.prices (tokFeeAt p md q.stmt q.branch))
      (G := (C.L H A).cost) fun q hq => (T.row H A arena (mem q hq).1 (mem q hq).2).1
    simp only [amount_add, amount_mul] at rows
    have toks := total_tokenSum H.prices (fun i b j => tokFeeAt p md i b j) π
    change amount (fun q => tokenSum H.prices (tokFeeAt p md q.stmt q.branch)) π = _ at toks
    rw [toks] at rows
    change _ + 10 * HairyCairoSpec.Gas.total (fun i _ => holeAt p cs cert md i) π +
      arenaPrice * HairyCairoSpec.Gas.total (fun i _ => newsAt p md i) π + _ ≤ _ at rows
    have bal := T.locals.balance C.edges tr d
    have zero : (T.flow.holes p cs cert md).held f.entry = 0 := flow.1
    have holes : HairyCairoSpec.Gas.total (fun i _ => localAt p cs cert md i) π ≤ HairyCairoSpec.Gas.total (fun i _ => holeAt p cs cert md i) π :=
      total_le fun q _ => local_le_hole q.1
    have uses := Cursors.uses_total ((T.flow.track 0).cursors p md 0) π
    rw [zero] at bal
    change 0 ≤ ((0 : Nat) : Int) + HairyCairoSpec.Gas.total (fun i _ => localAt p cs cert md i) π at bal
    change ((T.uses 0 π : Nat) : Int) = amount (fun q => (T.flow.took p md 0 q : Int)) π at uses
    omega
  · have uses := Cursors.uses_total ((T.flow.track (j + 1)).cursors p md (j + 1)) π
    change ((T.uses (j + 1) π : Nat) : Int) = amount (fun q => (T.flow.took p md (j + 1) q : Int)) π at uses
    have each : ∀ q ∈ π, (T.flow.took p md (j + 1) q : Int) =
        width (j + 1) * tokFeeAt p md q.stmt q.branch j := by
      intro q hq
      have recs := (T.row H A arena (mem q hq).1 (mem q hq).2).2 j hj
      unfold Flow.took
      split at recs
      · rename_i n hn; rw [hn]; exact recs
      · exact recs.elim
    rw [uses, ← total_mul]
    exact Int.le_antisymm (amount_le fun q hq => Int.le_of_eq (each q hq))
      (amount_le fun q hq => Int.le_of_eq (each q hq).symm)
  · obtain ⟨none_, some_⟩ := (T.cursors hk H).advance C.edges tr d
    have e := flow.2 k hk
    unfold EntryPtr at e
    refine ⟨fun no => none_ ?_, fun x ptr hx hv => ?_⟩
    · show ownerOf (T.flow.track k).own f.entry = none
      split at e
      · rw [no] at e; cases e.1
      · assumption
    · split at e
      · rename_i y hy
        rw [hx] at e
        obtain ⟨same, -, hr⟩ := e
        cases same
        obtain ⟨o, ho, res⟩ := some_ x ptr hy hv
        have ho : ((T.flow.track k).ret[f.entry]?).join = some o := ho
        rw [hr] at ho
        cases ho
        exact res
      · rw [e.1] at hx; cases hx

/-- **The two steps of a `function_call`.** At a call statement `i` of the domain, one machine step
from `i` enters the callee at its entry in a fresh frame; one machine step from any `return`
statement of the domain in that frame resumes the caller at `i + 1` with its own frame. The row of
the call charges both, `100` each. -/
theorem Tariffed.call (T : Tariffed p cs cert md r C) {i e : Nat} {ps args xs : List Nat}
    (d : inDom C.own i = true) (hp : strictMeaning p md i = some (.call e ps args xs)) :
    (∀ H A, 2 * 100 ≤ (C.L H A).fee i 0) ∧
    ∀ {mem : Memory} {origin : Nat} {s t : Registers}, Loaded mem origin cs.bytecode.toList →
      origin + cs.bytecode.size < 2 ^ 64 → s.pc = origin + pcOfCert cert i → s.fp < 2 ^ 64 →
      Step mem s t →
      t.pc = origin + pcOfCert cert e ∧ t.fp = s.ap + 2 ∧
      ∀ {j : Nat} {res : List Nat} {u v : Registers}, inDom C.own j = true →
        strictMeaning p md j = some (.ret res) → u.pc = origin + pcOfCert cert j → u.fp = t.fp →
        Step mem u v → v.pc = origin + pcOfCert cert (i + 1) ∧ v.fp = s.fp ∧ v.ap = u.ap := by
  have code := T.glue i (inGraph d) d
  unfold GlueCode at code
  simp only [hp] at code
  obtain ⟨valid, slice, next, inside⟩ := code
  have words := sliceB_slice slice
  refine ⟨fun H A => ?_, ?_⟩
  · have ok := (C.stmtAt d).2
    simp only [hp] at ok
    unfold CallCheck at ok
    split at ok
    case h_2 => exact ok.elim
    rename_i t' e' c hrow
    have := Composed.tokenFee_nonneg (p := p) (md := md) H i 0
    show _ ≤ feeOf C.graph C.w i 0 - _ + _
    rw [show feeOf C.graph C.w i 0 = c by simp [feeOf, hrow],
      show depositAt p md i = 0 from ok.2.2.2.2.2.2.2.2.2.2.2.2]
    cases T.at d with
    | ret row => cases hrow.symm.trans row
    | call row _ ok =>
      cases hrow.symm.trans row
      simp only [StmtWithin, row] at ok
      have le := ok.2.2.1
      unfold realCost at le
      omega
    | squash row _ ok => cases hrow.symm.trans row; cases ok.2.2.2.1
    | plain row _ _ _ _ _ _ _ all =>
      cases hrow.symm.trans row
      obtain ⟨-, _, _, hbr, adv, w⟩ := all 0 _ rfl
      simp only [branchWithin, hbr, adv, Bool.and_eq_true] at w
      cases w.1.1
  intro mem origin s t load bound pc fp step
  have at_i : Loaded mem s.pc (callInstr ((pcOfCert cert e : Int) - pcOfCert cert i)).words := by
    rw [pc]; exact Loaded.slice load words
  have len : pcOfCert cert i ≤ cs.bytecode.size := by
    have := words.1; simp only [Array.length_toList] at this; omega
  obtain ⟨-, -, tpc, -, tfp⟩ := call_step valid at_i step
  refine ⟨?_, tfp, ?_⟩
  · rw [tpc]
    exact exit_jump_pc (by omega) (by omega) (by rw [pc]; push_cast; omega)
  · intro j res u v dj hr upc ufp back
    have code := T.glue j (inGraph dj) dj
    unfold GlueCode at code
    simp only [hr] at code
    have at_j : Loaded mem u.pc retInstr.words := by
      rw [upc]; exact Loaded.slice load (sliceB_slice code)
    obtain ⟨vpc, vfp, vap⟩ := call_ret valid at_i step (by omega) fp ufp at_j back
    exact ⟨by rw [vpc, pc, next]; omega, vfp, vap⟩

end Whole

/-! ## Deciding the check (untrusted diagnostics, decided acceptance) -/

private def nameAt (p : V1.Sierra) (i : Nat) : String :=
  match p.stmts[i]? with
  | some (.invoke lf _ _) => ((p.libfuncs.lookup lf).map (·.generic)).getD "undeclared"
  | _ => "return"

/-- Why statement `i` is outside its row, for the receipt's reason. -/
def explain (p : V1.Sierra) (cs : Casm) (cert : Cert) (md : Meta) (envs : Array (Option Env))
    (G : Array GStmt) (F : Flow) (i : Nat) : String :=
  let here := s!"statement {i} ({nameAt p i})"
  match G[i]? with
  | some none => s!"{here}: a return with a kernel fragment"
  | some (some [(_, .call _ c add)]) =>
    if add then s!"{here}: coupon refund" else s!"{here}: call charges {c} < {realCost 2 0}"
  | some (some bs) =>
    match instAt p cs cert md i, compAt p cs cert md envs i with
    | some (impl, _, _), some comp =>
      let h := (holeTerm p i impl).getD 0
      if (holeTerm p i impl).isNone then s!"{here}: no type size for the hole term"
      else if impl.account.isSome then
        s!"{here}: the dictionary squash's row or range-check pointer does not match its account"
      else if !TokAgree p md i impl bs.length then s!"{here}: token fee differs from the checked implementation"
      else if comp.branches.length != bs.length then s!"{here}: branch count differs from the solver"
      else
        let bad := (List.range bs.length).filterMap fun b =>
          match comp.branches[b]?, bs[b]? with
          | some br, some (_, k) =>
            match rcAdvance comp br with
            | none => some s!"branch {b}: no output for the range-check pointer"
            | some a =>
              if isCall k then some s!"branch {b} is a call"
              else if F.cells p md 0 i b != .fixed a then
                let sierra := match F.cells p md 0 i b with
                  | .fixed n => toString n
                  | .squash => "a value-dependent number"
                some s!"branch {b}: {a} range checks in the CASM, {sierra} by the Sierra pointer"
              else if !decide (RecordsAgree p md F i b) then
                some s!"branch {b}: builtin records differ from the pointer advance"
              else if realCost br.steps.upper a + 10 * h + asideAt p md i ≤ base k then none
              else some s!"branch {b}: machine {realCost br.steps.upper a} ({br.steps.upper} \
                steps, {a} range checks){if h != 0 then s!" + holes {10 * h}" else ""}\
                {if asideAt p md i != 0 then s!" + set aside {asideAt p md i}" else ""} > tariff {base k}"
          | _, _ => some s!"branch {b} missing"
        s!"{here}: {", ".intercalate bad}"
    | _, _ => s!"{here}: no kernel fragment"
  | none => s!"{here}: outside the solver's graph"

/-- The least local cells held at every statement on any path, by relaxation from the function
entries (proposed, then decided by `HeldOk`). -/
def reserve (p : V1.Sierra) (cs : Casm) (cert : Cert) (md : Meta) (own : Array Slot) :
    Array Nat := Id.run do
  let n := own.size
  let mut held : Array (Option Nat) := Array.replicate n none
  for f in p.funcs do held := held.setIfInBounds f.entry (some 0)
  let mut stable := false
  for _ in [0:n + 1] do
    unless stable do
      stable := true
      for i in [0:n] do
        if let some h := held[i]?.join then
          let after := ((h : Int) + localAt p cs cert md i).toNat
          let next : List Nat := match strictMeaning p md i with
            | some (.invoke _ _ brs) => brs.map (·.1)
            | some (.call _ _ _ _) => [i + 1]
            | _ => []
          for t in next do
            if t < n then
              if (held[t]?.join).all (after < ·) then
                held := held.set! t (some after)
                stable := false
  return held.map (·.getD 0)

/-- **Decide the tariff check** for an accepted composition. -/
def check (p : V1.Sierra) (cs : Casm) (cert : Cert) (md : Meta) (r : Report)
    (C : Composed p md r) : Except String (Tariffed p cs cert md r C) := do
  let n := C.graph.size
  let first (bad : Nat → Bool) (what : Nat → String) : String :=
    let sites := (List.range n).filter fun i => inDom C.own i && bad i
    let more := if sites.length > 1 then s!" ({sites.length - 1} more statements)" else ""
    s!"OBL-LF-COST: {what (sites.headD 0)}{more}"
  if hk : constOnly p C.host C.arena = true then
    if hb : barePointers p = true then
      let ptr ← ((List.range kinds.length).mapM (propose p md n)).mapError (s!"OBL-LF-COST: {·}")
      let F : Flow := ⟨ptr.toArray, reserve p cs cert md C.own⟩
      if hs : ∀ i, i < n → inDom C.own i = true → StmtWithin p cs cert md r.envs C.graph F i then
        if hg : ∀ i, i < n → inDom C.own i = true → GlueCode p cs cert md i then
          if hp : ∀ k, k < kinds.length → ∀ i, i < n → inDom C.own i = true →
              PtrOk p md (F.track k) k i then
            if hh : ∀ i, i < n → inDom C.own i = true → HeldOk p cs cert md F i then
              if he : ∀ f ∈ p.funcs, EntryFlow p F f then
                return ⟨F, hk, hb, hs, hg, hp, hh, he⟩
              else throw "OBL-LF-COST: a function signature does not carry its builtin pointers"
            else throw (first (fun i => !decide (HeldOk p cs cert md F i)) fun i =>
              s!"statement {i} ({nameAt p i}): stores a local cell its frame did not reserve")
          else throw (first (fun i => (List.range kinds.length).any fun k =>
              !decide (PtrOk p md (F.track k) k i)) fun i =>
            s!"statement {i} ({nameAt p i}): a builtin pointer is not accounted for")
        else throw (first (fun i => !decide (GlueCode p cs cert md i)) fun i =>
          s!"statement {i}: the call or return is not the artifact's instruction")
      else throw (first (fun i => !decide (StmtWithin p cs cert md r.envs C.graph F i))
        (explain p cs cert md r.envs C.graph F))
    else throw "OBL-LF-COST: a declared type contains a builtin pointer"
  else
    let names := p.types.filterMap fun (_, d) =>
      if (refusedBuiltins C.host C.arena).contains d.generic then some d.generic else none
    throw s!"OBL-LF-COST: builtins with unpriced tokens: {", ".intercalate names.eraseDups}"

end HairyCairoChecker.Gas.Tariff
