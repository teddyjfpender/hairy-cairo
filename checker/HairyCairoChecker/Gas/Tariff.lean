import HairyCairoChecker.Gas.Pointers
import HairyCairoChecker.SierraCasm.Kernel

/-! # The modelled tariff covers the machine's resources (OBL-LF-COST)

`Gas.Compose` proves that the solver's *modelled* costs are paid for: the ledger fees of the
branches an execution takes are covered by the counter and the wallet. This module checks that the
model does not understate the machine, and composes the two into one statement, `Tariffed.total`:

`100 · steps + 70 · range checks + Σ_j price_j · records_j + out ≤ g0 + priced wallet(entry)`

for every returning execution from a function entry, summed over the branches it takes.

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

**What is not covered.** `Tariffed.total` is about returning Sierra executions under
`strictMeaning`: it sums each branch's worst-case step count over the branches taken. It says
nothing about a run that never returns, and there is no Lean statement that the number of steps of
one whole CASM run is at most that sum; the per-branch and per-call facts (`Tariffed.within`,
`Tariffed.call`) are what ties the summands to the machine. Both limits are named in `scope`.

Refused (the receipt then stays open with an `OBL-LF-COST` reason): a statement with no kernel
fragment, a fragment with a dynamic trace account (its steps are not a fixed bound), a branch
count that differs from the solver's row, a range-check base without a matching output, a builtin
pointer handed to an implementation outside the pointer table or hidden in another type, a local
stored without a reservation, and any program that declares a builtin whose tokens this check does
not price (RangeCheck96, AddMod, MulMod, SegmentArena, and System unless the composition relies on
the syscall host contract).

**System.** The System segment is written only by syscall frames. The caller's side of a
syscall (its CASM steps) is measured here like any fragment; the OS's side is paid out of the
gas the caller hands over, which is exactly the named host contract STARKNET-SYSCALL-GAS-HOST
(`HairyCairoSpec.Gas.SyscallGasHost`). A program declaring `System` is therefore admitted only
when the composition already depends on that contract (`Composed.host`), so its receipt names
the assumption; otherwise it is refused as before.
-/

namespace HairyCairoChecker.Gas.Tariff

open HairyCairoSpec HairyCairoSpec.Refine HairyCairoSpec.Casm
open HairyCairoSpec.Gas (BCost GStmt tokenSum tokenCount)
open HairyCairoChecker.V1
open HairyCairoChecker.Gas.Compose
open HairyCairoChecker.Gas.Pointers
open HairyCairoSpec.Gas (Cursors Edges Holes Layout PinsHold Taken Traced level outLevel total)

/-- `Const` gas of the machine resources of one branch: steps and range-check cells
(`ConstCost::cost` without holes). -/
def realCost (steps rc : Nat) : Int := 100 * (steps : Int) + 70 * (rc : Int)

/-- Builtins priced by cost tokens this check does not measure. A program declaring none of them
cannot hold a pointer to one, so no fragment can consume one. -/
def foreignBuiltins : List String :=
  ["RangeCheck96", "AddMod", "MulMod", "SegmentArena", "System"]

/-- The builtins refused for a composition; `System` is admitted when the composition relies on
the syscall host contract (`host`). -/
def refusedBuiltins (host : Bool) : List String :=
  if host then foreignBuiltins.erase "System" else foreignBuiltins

/-- The program declares only builtins whose tokens are priced here (`Const`, and the builtin
record tokens Pedersen, Poseidon, Bitwise, EcOp), or, under the host contract, `System`. -/
def constOnly (p : V1.Sierra) (host : Bool) : Bool :=
  p.types.all fun (_, d) => !(refusedBuiltins host).contains d.generic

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
abbrev Flow.adv (F : Flow) (p : V1.Sierra) (md : Meta) (k i b : Nat) : Nat :=
  advAt p md (F.track k) k i b

/-- The local cells, for `HairyCairoSpec.Gas.Holes.Sound.balance`. -/
def Flow.holes (F : Flow) (p : V1.Sierra) (cs : Casm) (cert : Cert) (md : Meta) : Holes where
  held i := F.held[i]?.getD 0
  term := localAt p cs cert md

/-- Branch `b` of a fragment, with hole term `h`, is within the solver's branch cost, and the
range checks read off its CASM output are the cells `n` its Sierra relation advances the
function's range-check pointer by. A fragment without a range-check base has `n = 0`: it is not
handed the pointer. -/
def branchWithin (comp : Compiled) (h : Int) (n b : Nat) (k : BCost) : Bool :=
  match comp.branches[b]? with
  | some br =>
    match rcAdvance comp br with
    | some a => !isCall k && a == n && decide (realCost br.steps.upper a + 10 * h ≤ base k)
    | none => false
  | none => false

/-- The builtin records charged on branch `b` are the cells its pointers advance by, for each
builtin record token. -/
def RecordsAgree (p : V1.Sierra) (md : Meta) (F : Flow) (i b : Nat) : Prop :=
  ∀ j, j < 4 → (F.adv p md (j + 1) i b : Int) = width (j + 1) * tokFeeAt p md i b j

instance (p : V1.Sierra) (md : Meta) (F : Flow) (i b : Nat) : Decidable (RecordsAgree p md F i b) := by
  unfold RecordsAgree; infer_instance

/-- The real resources of a statement are within its row of the solver's graph. -/
def StmtWithin (p : V1.Sierra) (cs : Casm) (cert : Cert) (md : Meta) (envs : Array (Option Env))
    (G : Array GStmt) (F : Flow) (i : Nat) : Prop :=
  match G[i]? with
  | some none => (instAt p cs cert md i).isNone = true
  | some (some [(_, .call _ c add)]) =>
    (instAt p cs cert md i).isNone = true ∧ add = false ∧ realCost 2 0 ≤ c ∧
      F.adv p md 0 i 0 = 0 ∧ RecordsAgree p md F i 0
  | some (some bs) =>
    match instAt p cs cert md i, compAt p cs cert md envs i with
    | some (impl, _, _), some comp =>
      match holeTerm p i impl with
      | some h =>
        impl.account.isNone = true ∧ comp.branches.length = bs.length ∧
          TokAgree p md i impl bs.length = true ∧
          ∀ b, b < bs.length → RecordsAgree p md F i b ∧
            ∀ q, bs[b]? = some q → branchWithin comp h (F.adv p md 0 i b) b q.2 = true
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
  const : constOnly p C.host = true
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
  "returning executions: sum over branches taken of steps (call+ret included), range checks and builtin records = the builtin pointers' advances; holes balanced; prefixes and one whole-run VM step count not covered"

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

/-- **The machine does not outrun the model.** At every statement of the composition domain
whose kernel fragment is `comp`, every run of that fragment (in any memory and from any entry
its refinement covers) that leaves it does so through some branch `b` after `n` steps and
advancing the range-check pointer by `a` (the output holds the entry pointer plus `a`; `a` is
also the advance of the tracked Sierra pointer), with
`100 · n + 70 · a + 10 · h` at most the ledger fee of branch `b`: the amount
`Composed.discharges` sums into the modelled cost. `h` is the model's hole term (`holeTerm`). -/
theorem Tariffed.within {p : V1.Sierra} {cs : Casm} {cert : Cert} {md : Meta} {r : Report}
    {C : Composed p md r} (T : Tariffed p cs cert md r C) {i : Nat} (dom : inDom C.own i = true)
    {impl : Impl} {args : List Nat} {brs : List SBranch} {comp : Compiled}
    (hi : instAt p cs cert md i = some (impl, args, brs))
    (hc : compAt p cs cert md r.envs i = some comp) :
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
          n ≤ stepsAt p cs cert md r.envs i b ∧ a = T.flow.adv p md 0 i b ∧
          realCost n a + 10 * h +
              tokenSum (Sierra.RunContext.prices ⟨mem, origin + ws.length⟩) (tokFeeAt p md i b) ≤
            (C.L ⟨mem, origin + ws.length⟩).fee i b ∧
          ∀ cell k x, comp.rcBase = some (cell, k) → cell.read mem s = some x →
            [x + Felt.ofInt ((k + a : Nat) : Int)] ∈ outs := by
  obtain ⟨ins, hb⟩ := compAt_build hi hc
  have lt : i < C.graph.size := C.size ▸ inDom_lt dom
  have ok := T.stmts i lt dom
  unfold StmtWithin at ok
  split at ok
  · rw [hi] at ok; cases ok
  · rw [hi] at ok; cases ok.1
  · rename_i bs _ hrow
    rw [hi, hc] at ok
    dsimp only at ok
    cases hh : holeTerm p i impl with
    | none => rw [hh] at ok; exact ok.elim
    | some h =>
    rw [hh] at ok
    refine ⟨ins, h, hb, rfl, ?_⟩
    intro mem s t n vals origin size offset ws enabled place start load bounded setting frame after
      run exit
    obtain ⟨account, len, -, all⟩ := ok
    have proof := Impl.build_sound hb
    have hacc : impl.account = none := Option.isNone_iff_eq_none.mp account
    rw [hacc] at proof
    obtain ⟨b, outs, out⟩ := Compiled.Realizes.outcome (proof : comp.Realizes impl.helper impl.sem ins)
      place start load bounded setting frame after run exit
    obtain ⟨br, hbr, _, hap, hfp, steps, ev, _⟩ := id out
    have blt : b < bs.length := len ▸ (List.getElem?_eq_some_iff.mp hbr).choose
    obtain ⟨q, hq⟩ : ∃ q, bs[b]? = some q := ⟨_, List.getElem?_eq_getElem blt⟩
    have w := (all b blt).2 q hq
    unfold branchWithin at w
    rw [hbr] at w
    dsimp only at w
    split at w
    case h_2 => cases w
    rename_i a adv
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at w
    obtain ⟨⟨nc, same⟩, w⟩ := w
    have same : a = T.flow.adv p md 0 i b := by simpa using same
    have le := StepCount.eval_le_upper br.steps mem s
    have at_ : stepsAt p cs cert md r.envs i b = br.steps.upper := by
      unfold stepsAt; rw [hc]; simp [hbr]
    refine ⟨b, outs, a, out, by omega, same, ?_, fun cell k x hbase hx => rcAdvance_value adv hbase hap hfp ev hx⟩
    have fee : feeOf C.graph C.w i b = base q.2 := feeOf_of hrow (by rw [hq]) nc
    show _ ≤ feeOf C.graph C.w i b + _
    rw [fee]
    unfold realCost at w ⊢
    omega
  · exact ok.elim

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
  · have lt : i < C.graph.size := C.size ▸ inDom_lt dom
    have ok := T.stmts i lt dom
    unfold StmtWithin at ok
    split at ok
    · rw [hi] at ok; cases ok
    · rw [hi] at ok; cases ok.1
    · rename_i bs _ hrow
      split at ok
      case h_2 => exact ok.elim
      rename_i impl args' brs' comp hi' hc
      rw [hi] at hi'
      cases hi'
      split at ok
      case h_2 => exact ok.elim
      obtain ⟨-, -, agree, -⟩ := ok
      unfold TokAgree at agree
      have := List.all_eq_true.mp agree 0 (List.mem_range.mpr (Nat.succ_pos _))
      have := List.all_eq_true.mp this (builtinToken op)
        (List.mem_range.mpr (by cases op <;> decide))
      simp only [beq_iff_eq] at this
      rw [this]
      simp [tokFee, tokRecords]
    · exact ok.elim
  · rintro H b vals outs ⟨rfl, ptr, xs, ys, rfl, rfl, -⟩
    exact ⟨rfl, ptr, _, _, rfl, rfl⟩

/-! ## Whole executions -/

section Whole

variable {p : V1.Sierra} {cs : Casm} {cert : Cert} {md : Meta} {r : Report} {C : Composed p md r}

private theorem inGraph {i : Nat} (d : inDom C.own i = true) : i < C.graph.size :=
  C.size ▸ inDom_lt d

/-- One row: the machine resources of a branch that can be taken are within its ledger fee. -/
theorem Tariffed.row (T : Tariffed p cs cert md r C) (H : Sierra.RunContext) {i b : Nat}
    (d : inDom C.own i = true) (tk : Taken (strictMeaning p md) i b) :
    100 * (stepsAt p cs cert md r.envs i b : Int) + 70 * (T.flow.adv p md 0 i b : Int) +
        10 * holeAt p cs cert md i + tokenSum H.prices (tokFeeAt p md i b) ≤ (C.L H).fee i b ∧
      RecordsAgree p md T.flow i b := by
  have ok := T.stmts i (inGraph d) d
  have comp := (C.stmtAt d).2
  have fits : ∀ bs, C.graph[i]? = some (some bs) → b < bs.length := by
    intro bs hrow
    rcases tk with ⟨sem, args, brs, hp, lt⟩ | ⟨e, ps, args, xs, hp, rfl⟩
    · simp only [hp, InvokeCheck, hrow] at comp
      omega
    · simp only [hp, CallCheck, hrow] at comp
      split at comp
      · rename_i eq; cases eq; exact Nat.zero_lt_one
      · exact comp.elim
  show _ ≤ feeOf C.graph C.w i b + _ ∧ _
  unfold StmtWithin at ok
  split at ok
  · rename_i hrow
    rcases tk with ⟨sem, args, brs, hp, lt⟩ | ⟨e, ps, args, xs, hp, rfl⟩
    · simp only [hp, InvokeCheck, hrow] at comp
    · simp only [hp, CallCheck, hrow] at comp
  · rename_i t e c add hrow
    have lt := fits _ hrow
    have b0 : b = 0 := by simpa using lt
    subst b0
    obtain ⟨no, -, le, zero, recs⟩ := ok
    have no := Option.isNone_iff_eq_none.mp no
    have steps : stepsAt p cs cert md r.envs i 0 = 2 := by simp [stepsAt, compAt, no]
    have holes : holeAt p cs cert md i = 0 := by simp [holeAt, no]
    have fee : feeOf C.graph C.w i 0 = c := by simp [feeOf, hrow]
    refine ⟨?_, recs⟩
    rw [steps, holes, fee, zero]
    unfold realCost at le
    omega
  · rename_i bs _ hrow
    have lt := fits _ hrow
    split at ok
    case h_2 => exact ok.elim
    rename_i impl args brs comp' hi hc
    split at ok
    case h_2 => exact ok.elim
    rename_i h hh
    obtain ⟨-, -, -, all⟩ := ok
    obtain ⟨recs, w⟩ := all b lt
    refine ⟨?_, recs⟩
    have w := w bs[b] (List.getElem?_eq_getElem lt)
    unfold branchWithin at w
    split at w
    case h_2 => cases w
    rename_i br hbr
    split at w
    case h_2 => cases w
    rename_i a adv
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq] at w
    obtain ⟨⟨nc, same⟩, w⟩ := w
    have steps : stepsAt p cs cert md r.envs i b = br.steps.upper := by simp [stepsAt, hc, hbr]
    have holes : holeAt p cs cert md i = h := by simp [holeAt, hi, hh]
    have fee : feeOf C.graph C.w i b = base bs[b].2 :=
      feeOf_of hrow (List.getElem?_eq_getElem lt) nc
    rw [steps, holes, fee, ← same]
    unfold realCost at w
    omega
  · exact ok.elim

theorem local_le_hole (i : Nat) : localAt p cs cert md i ≤ holeAt p cs cert md i := by
  unfold localAt holeAt
  split
  · rename_i h; simp [h, holeTerm]
  · rename_i h; rw [h]; cases e : storedSize p i <;> simp [holeTerm, e]
  · cases h : instAt p cs cert md i with
    | none => simp
    | some s =>
      obtain ⟨impl, args, brs⟩ := s
      cases impl <;> simp_all [holeTerm]

/-- The composition domain is closed under the program's edges. -/
theorem edges (C : Composed p md r) : Edges (strictMeaning p md) (fun i => inDom C.own i = true) where
  invoke := by
    intro i sem args brs d hp b t xs br
    have ok := (C.stmtAt d).2
    simp only [hp] at ok
    unfold InvokeCheck at ok
    split at ok
    case h_2 => exact ok.elim
    have := ok.2 b (List.getElem?_eq_some_iff.mp br).choose
    unfold BranchAt at this
    rw [br] at this
    split at this
    · rename_i e _; cases e; exact this.2.2.2.1
    · exact this.elim
  call := by
    intro i e ps args xs d hp
    have ok := (C.stmtAt d).2
    simp only [hp] at ok
    unfold CallCheck at ok
    split at ok
    case h_2 => exact ok.elim
    exact ⟨ok.2.2.2.2.1, ok.2.2.2.2.2.1⟩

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
def Tariffed.uses (T : Tariffed p cs cert md r C) (k : Nat) (π : List (Nat × Nat)) : Nat :=
  ((T.flow.track k).cursors p md k).uses π

private theorem total_tokenSum (ps : Nat → Int) (f : Nat → Nat → Nat → Int) (π : List (Nat × Nat)) :
    total (fun i b => tokenSum ps (f i b)) π = tokenSum ps fun j => total (fun i b => f i b j) π := by
  induction π with
  | nil => exact (HairyCairoSpec.Gas.tokenSum_zero ps).symm
  | cons q π ih =>
    simp only [HairyCairoSpec.Gas.total_cons, ih, ← HairyCairoSpec.Gas.tokenSum_add]

/-- The modelled cost of a given returning execution is paid for: the second half of
`Composed.discharges`, for the cost along its trace. -/
theorem paid (C : Composed p md r) {f : SFunc} (hf : f ∈ p.funcs) {H : Sierra.RunContext}
    {V : Env Value} {g0 : Int} (lv : level (C.L H) f.entry V = some g0)
    (pins : PinsHold (C.L H) f.entry V) (budget : g0 + (C.L H).w f.entry < 2^64)
    (host : C.host = true → HairyCairoSpec.Gas.SyscallGasHost (strictMeaning p md) H f.entry V)
    {vs : List Value} {π : List (Nat × Nat)} (tr : Traced (strictMeaning p md) H f.entry V vs π) :
    ∃ out, outLevel (C.L H) f.entry vs = some out ∧ 0 ≤ out ∧
      out + total (C.L H).fee π ≤ g0 + (C.L H).w f.entry := by
  have S := C.sound H (fun j W => Prefix (strictMeaning p md) H f.entry V j W)
    (fun hh i W op args brs vals rch hp hv => host hh i W op args brs vals rch hp hv)
  have entry := C.entries f hf
  have we : 0 ≤ (C.L H).w f.entry := by
    have := HairyCairoSpec.Gas.funded.statement C.funded (C.size ▸ inDom_lt entry.1)
    have := C.tokenWallet_nonneg H entry.1
    show 0 ≤ C.w f.entry + _
    omega
  have r0 : HairyCairoSpec.Gas.resVal (C.L H) f.entry V = 0 :=
    HairyCairoSpec.Gas.resVal_none entry.2.2.2
  obtain ⟨-, out, ol, pos, le⟩ := S.costed HairyCairoSpec.Gas.closed_prefix
    (Traced.costed (L := C.L H) tr) entry.1 lv (by rw [r0]; omega) we pins .here
  exact ⟨out, ol, pos, by omega⟩

/-- **Machine cost of a whole execution.** For every function of the program and every returning
execution from its entry, under the hypotheses of `Composed.discharges`, there is a list `π` of
the branches the execution takes (callees included) such that:

* `100 · steps + 70 · range checks + Σ_j price_j · records_j + out ≤ g0 + priced wallet(entry)`,
  with `out` the returned counter. `steps` sums `stepsAt` over `π`: each fragment branch's
  worst-case step count, which bounds the steps of every machine run of it (`Tariffed.within`),
  and two steps for each call (`Tariffed.call`);
* **range checks and records are pointer advances**: for each of the five builtins, a function
  that takes its pointer returns that pointer advanced by exactly the cells counted, one per range
  check and `width` per record, and the count is zero in a function whose signature has none.

No memory-hole credit is left in the bound: the hole terms of `π` sum to at least zero because
every stored local cell was reserved in its frame (`Tariffed.locals`). -/
theorem Tariffed.total (T : Tariffed p cs cert md r C) {f : SFunc} (hf : f ∈ p.funcs)
    {H : Sierra.RunContext} {V : Env Value} {g0 : Int} (lv : level (C.L H) f.entry V = some g0)
    (pins : PinsHold (C.L H) f.entry V) (budget : g0 + (C.L H).w f.entry < 2^64)
    (host : C.host = true → HairyCairoSpec.Gas.SyscallGasHost (strictMeaning p md) H f.entry V)
    {vs : List Value} (ret : Returns (strictMeaning p md) H f.entry V vs) :
    ∃ π out, Traced (strictMeaning p md) H f.entry V vs π ∧
      outLevel (C.L H) f.entry vs = some out ∧ 0 ≤ out ∧
      100 * total (fun i b => (stepsAt p cs cert md r.envs i b : Int)) π + 70 * (T.uses 0 π : Int) +
          tokenSum H.prices (fun j => total (fun i b => tokFeeAt p md i b j) π) + out ≤
        g0 + (C.L H).w f.entry ∧
      (∀ j, j < 4 → (T.uses (j + 1) π : Int) = width (j + 1) * total (fun i b => tokFeeAt p md i b j) π) ∧
      ∀ k, k < kinds.length →
        (f.params.filter (fun q => isKind p k q.2) = [] → T.uses k π = 0) ∧
        ∀ x (ptr : Felt), (f.params.filter fun q => isKind p k q.2).map (·.1) = [x] →
          V.find? x = some [ptr] →
          vs[f.rets.findIdx (isKind p k)]? = some [ptr + Felt.ofNat' (T.uses k π)] := by
  obtain ⟨π, tr⟩ := Traced.of_returns ret
  obtain ⟨out, ol, pos, le⟩ := paid C hf lv pins budget host tr
  have d : inDom C.own f.entry = true := (C.entries f hf).1
  have mem := tr.mem (edges C) d
  have flow := T.entries f hf
  refine ⟨π, out, tr, ol, pos, ?_, fun j hj => ?_, fun k hk => ?_⟩
  · have rows := HairyCairoSpec.Gas.total_le (π := π)
      (f := fun i b => 100 * (stepsAt p cs cert md r.envs i b : Int) +
        70 * (T.flow.adv p md 0 i b : Int) + 10 * holeAt p cs cert md i +
          tokenSum H.prices (tokFeeAt p md i b))
      (g := (C.L H).fee) fun q hq => (T.row H (mem q hq).1 (mem q hq).2).1
    simp only [HairyCairoSpec.Gas.total_add, HairyCairoSpec.Gas.total_mul, total_tokenSum] at rows
    have bal := T.locals.balance (edges C) tr d
    have zero : (T.flow.holes p cs cert md).held f.entry = 0 := flow.1
    have holes : HairyCairoSpec.Gas.total (fun i _ => localAt p cs cert md i) π ≤ HairyCairoSpec.Gas.total (fun i _ => holeAt p cs cert md i) π :=
      HairyCairoSpec.Gas.total_le fun q _ => local_le_hole q.1
    have uses := Cursors.uses_total ((T.flow.track 0).cursors p md 0) π
    rw [zero] at bal
    change 0 ≤ ((0 : Nat) : Int) + HairyCairoSpec.Gas.total (fun i _ => localAt p cs cert md i) π at bal
    change ((T.uses 0 π : Nat) : Int) = HairyCairoSpec.Gas.total (fun i b => (T.flow.adv p md 0 i b : Int)) π at uses
    omega
  · have uses := Cursors.uses_total ((T.flow.track (j + 1)).cursors p md (j + 1)) π
    change ((T.uses (j + 1) π : Nat) : Int) = HairyCairoSpec.Gas.total (fun i b => (T.flow.adv p md (j + 1) i b : Int)) π at uses
    rw [uses, ← HairyCairoSpec.Gas.total_mul]
    refine Int.le_antisymm (HairyCairoSpec.Gas.total_le fun q hq => ?_)
      (HairyCairoSpec.Gas.total_le fun q hq => ?_)
    · exact Int.le_of_eq ((T.row H (mem q hq).1 (mem q hq).2).2 j hj)
    · exact Int.le_of_eq ((T.row H (mem q hq).1 (mem q hq).2).2 j hj).symm
  · obtain ⟨none_, some_⟩ := (T.cursors hk H).advance (edges C) tr d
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
    (∀ H, 2 * 100 ≤ (C.L H).fee i 0) ∧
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
  refine ⟨fun H => ?_, ?_⟩
  · have ok := (C.stmtAt d).2
    simp only [hp] at ok
    unfold CallCheck at ok
    have w := T.stmts i (inGraph d) d
    unfold StmtWithin at w
    split at ok
    case h_2 => exact ok.elim
    rename_i t' e' c hrow
    simp only [hrow] at w
    have fee : feeOf C.graph C.w i 0 = c := by simp [feeOf, hrow]
    have := Composed.tokenFee_nonneg (p := p) (md := md) H i 0
    show _ ≤ feeOf C.graph C.w i 0 + _
    rw [fee]
    have := w.2.2.1
    unfold realCost at this
    omega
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
      else if impl.account.isSome then s!"{here}: fragment with a dynamic step account"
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
              else if a != F.adv p md 0 i b then
                some s!"branch {b}: {a} range checks in the CASM, {F.adv p md 0 i b} by the Sierra pointer"
              else if !decide (RecordsAgree p md F i b) then
                some s!"branch {b}: builtin records differ from the pointer advance"
              else if realCost br.steps.upper a + 10 * h ≤ base k then none
              else some s!"branch {b}: machine {realCost br.steps.upper a} ({br.steps.upper} \
                steps, {a} range checks){if h != 0 then s!" + holes {10 * h}" else ""} > tariff {base k}"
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
  if hk : constOnly p C.host = true then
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
      if (refusedBuiltins C.host).contains d.generic then some d.generic else none
    throw s!"OBL-LF-COST: builtins with unpriced tokens: {", ".intercalate names.eraseDups}"

end HairyCairoChecker.Gas.Tariff
