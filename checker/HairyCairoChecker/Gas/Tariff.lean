import HairyCairoChecker.Gas.Compose
import HairyCairoChecker.SierraCasm.Kernel

/-! # The modelled tariff covers the machine's branch resources (OBL-LF-COST)

`Gas.Compose` proves that the solver's *modelled* costs are paid for: the ledger fee of every
branch taken is covered by the counter and the wallet. This module checks that the model does
not understate the machine. For every statement of the composition domain and every branch of
it, the CASM fragment the kernel actually checked (`compAt`, the registry build from the
certificate's references) fits the solver's constant for that branch:

`100 · steps + 70 · range checks + 10 · holes ≤ the branch's constant`

* `steps` is the branch's worst-case VM step count (`StepCount.upper`), including a helper's
  `call` and `ret` where the fragment has one. It is not trusted: `Impl.build_sound` and
  `Compiled.Realizes.outcome` prove that every run leaving the fragment through branch `b`
  takes exactly `br.steps.eval` steps, at most `br.steps.upper` (`Tariffed.within`).
* `range checks` is the branch's advance of the range-check pointer, read off the branch's
  output reference against the fragment's declared range-check base (`Compiled.rcBase`).
  `Tariffed.within` proves that the run's output holds the entry pointer plus that advance. A
  fragment without a range-check base must declare no range-check uses (`rcUses = 0`) and is
  counted as consuming none. That such a fragment advances no range-check pointer it receives
  as an argument is **not** proved here: it is a named residual of the receipt's
  `lf_cost_scope` ("no range-check base: 0 assumed"). Every fragment that relies on range-check
  cells for its soundness declares a base (its proof needs `RcValid` at that base).
* `holes` is the model's memory-hole term, derived here from Sierra, never from the tariff:
  `alloc_local` reserves its type's cells (`+size`), `store_local` fills them (`-size`) and
  `branch_align` pads `ap` (`+ap`); every other libfunc has none. Holes are memory, not steps
  or builtin instances: the term only moves the model's charge for a local cell from the
  `store_local` that writes it to the `alloc_local` that reserved it. That every stored local
  was reserved in the same frame (so the hole terms of an execution sum to at least zero) is
  a property of the cost model and of Sierra's linear `Uninitialized` type, and is not part of
  this theorem.

The weights `100`, `70` and `10` are upstream's `ConstCost::cost` (`HairyCairoSpec.Gas.constCost`).

`function_call` is glue, not a registry fragment: its row must charge at least the two steps of
`call rel` and the callee's `ret` (the kernel checks both instructions). A `return` row costs
nothing; its `ret` is the call's second step. This is a decided condition on the solver's row
(`StmtWithin`), not a consequence of `Tariffed.within`, which covers registry fragments only.

**What is and is not one theorem.** `Tariffed.within` (machine cost of a fragment branch ≤ its
ledger fee) and `Compose.Composed.discharges` (the ledger fees of an execution are paid from the
entry counter plus the wallet) are separate kernel-checked theorems, and the receipt cites them
side by side. No Lean statement composes them into "total machine cost of an execution ≤ entry
counter plus wallet"; that composition is the reading of the two together, with the residuals
named in `scope`.

**Builtin tokens.** The composition's priced fee of a branch adds `Σ_j price_j · tokFee(i, b, j)`
(`Compose.tokFee`): one instance of its token for a `builtin` record libfunc (`pedersen`,
`hades_permutation`, `bitwise`, `u*_bitwise`, `ec_op`), nothing for any other libfunc. Here the
check requires the composition's token fee to be the token fee of the implementation the kernel
checked (`TokAgree`), and `Tariffed.records` proves that a builtin record libfunc's relation (the
one its CASM refines) advances the builtin pointer by exactly one record (`op.width` cells). That
every *other* implementation writes no Pedersen, Poseidon, Bitwise or EcOp records is an
assumption about the registry's classification of libfuncs by upstream signature, named in the
receipt's `lf_cost_scope` and in `docs/spec/02-trust-base.md`; the two registry implementations
known to write such records outside the model (`u128_byte_reverse`, `ec_state_add_mul`) are
refused.

Refused (the receipt then stays open with an `OBL-LF-COST` reason): a statement with no kernel
fragment, a fragment with a dynamic trace account (its steps are not a fixed bound), a branch
count that differs from the solver's row, a range-check base without a matching output,
`u128_byte_reverse` and `ec_state_add_mul`, and any program that declares a builtin whose tokens
this check does not price (RangeCheck96, AddMod, MulMod, SegmentArena, and System unless the
composition relies on the syscall host contract).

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

/-- Registry implementations that write builtin records the token model does not price. This is a
fixed denylist of the implementations known to do so, not a generic check of which builtin
pointers a fragment advances; that no other implementation writes such records is the token
classification residual named in `scope`. -/
def unpricedRecords : Impl → Bool
  | .byteReverse | .ecAddMul => true
  | _ => false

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

/-- Branch `b` of a fragment, with hole term `h`, is within the solver's branch cost. -/
def branchWithin (comp : Compiled) (h : Int) (b : Nat) (k : BCost) : Bool :=
  match comp.branches[b]? with
  | some br =>
    match rcAdvance comp br with
    | some a => !isCall k && decide (realCost br.steps.upper a + 10 * h ≤ base k)
    | none => false
  | none => false

/-- The real resources of a statement are within its row of the solver's graph. -/
def StmtWithin (p : V1.Sierra) (cs : Casm) (cert : Cert) (md : Meta) (envs : Array (Option Env))
    (G : Array GStmt) (i : Nat) : Prop :=
  match G[i]? with
  | some none => (instAt p cs cert md i).isNone = true
  | some (some [(_, .call _ c add)]) =>
    (instAt p cs cert md i).isNone = true ∧ add = false ∧ realCost 2 0 ≤ c
  | some (some bs) =>
    match instAt p cs cert md i, compAt p cs cert md envs i with
    | some (impl, _, _), some comp =>
      match holeTerm p i impl with
      | some h =>
        impl.account.isNone = true ∧ comp.branches.length = bs.length ∧
          unpricedRecords impl = false ∧ TokAgree p md i impl bs.length = true ∧
          ∀ b, b < bs.length → ∀ q, bs[b]? = some q → branchWithin comp h b q.2 = true
      | none => False
    | _, _ => False
  | none => False

instance (p : V1.Sierra) (cs : Casm) (cert : Cert) (md : Meta) (envs : Array (Option Env))
    (G : Array GStmt) (i : Nat) : Decidable (StmtWithin p cs cert md envs G i) := by
  unfold StmtWithin
  split
  · infer_instance
  · infer_instance
  · split
    · split <;> infer_instance
    · infer_instance
  · infer_instance

/-- **The decided tariff check** over the composition domain. -/
structure Tariffed (p : V1.Sierra) (cs : Casm) (cert : Cert) (md : Meta) (r : Report)
    (C : Composed p md r) : Prop where
  /-- No resource is priced outside `Const`. -/
  const : constOnly p C.host = true
  /-- Every statement of the domain is within its row. -/
  stmts : ∀ i, i < C.graph.size → inDom C.own i = true → StmtWithin p cs cert md r.envs C.graph i

/-- The theorem a receipt cites for `lf_cost = "ok"`. -/
def theoremName : String := "HairyCairoChecker.Gas.Tariff.Tariffed.within"

/-- What `lf_cost = "ok"` covers, recorded in the receipt: machine steps and range checks per
branch, with a fragment that declares no range-check base assumed to consume none; one builtin
record per builtin record libfunc, priced by its token, with other libfuncs assumed to write none;
the model's hole term as derived here, whose balance over an execution is assumed. -/
def scope : String :=
  "steps+range_checks per branch; no range-check base: 0 assumed; builtin records one per builtin libfunc, none elsewhere assumed; holes alloc_local+size store_local-size branch_align+ap, balance assumed"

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
advancing the range-check pointer by `a` (the output holds the entry pointer plus `a`), with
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
    obtain ⟨account, len, -, -, all⟩ := ok
    have proof := Impl.build_sound hb
    have hacc : impl.account = none := Option.isNone_iff_eq_none.mp account
    rw [hacc] at proof
    obtain ⟨b, outs, out⟩ := Compiled.Realizes.outcome (proof : comp.Realizes impl.helper impl.sem ins)
      place start load bounded setting frame after run exit
    obtain ⟨br, hbr, _, hap, hfp, steps, ev, _⟩ := id out
    have blt : b < bs.length := len ▸ (List.getElem?_eq_some_iff.mp hbr).choose
    obtain ⟨q, hq⟩ : ∃ q, bs[b]? = some q := ⟨_, List.getElem?_eq_getElem blt⟩
    have w := all b blt q hq
    unfold branchWithin at w
    rw [hbr] at w
    dsimp only at w
    split at w
    case h_2 => cases w
    rename_i a adv
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at w
    obtain ⟨nc, w⟩ := w
    refine ⟨b, outs, a, out, ?_, fun cell k x hbase hx => rcAdvance_value adv hbase hap hfp ev hx⟩
    have fee : feeOf C.graph C.w i b = base q.2 := feeOf_of hrow (by rw [hq]) nc
    show _ ≤ feeOf C.graph C.w i b + _
    rw [fee]
    have le := StepCount.eval_le_upper br.steps mem s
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
      obtain ⟨-, -, -, agree, -⟩ := ok
      unfold TokAgree at agree
      have := List.all_eq_true.mp agree 0 (List.mem_range.mpr (Nat.succ_pos _))
      have := List.all_eq_true.mp this (builtinToken op)
        (List.mem_range.mpr (by cases op <;> decide))
      simp only [beq_iff_eq] at this
      rw [this]
      simp [tokFee]
    · exact ok.elim
  · rintro H b vals outs ⟨rfl, ptr, xs, ys, rfl, rfl, -⟩
    exact ⟨rfl, ptr, _, _, rfl, rfl⟩

/-! ## Deciding the check (untrusted diagnostics, decided acceptance) -/

private def nameAt (p : V1.Sierra) (i : Nat) : String :=
  match p.stmts[i]? with
  | some (.invoke lf _ _) => ((p.libfuncs.lookup lf).map (·.generic)).getD "undeclared"
  | _ => "return"

/-- Why statement `i` is outside its row, for the receipt's reason. -/
def explain (p : V1.Sierra) (cs : Casm) (cert : Cert) (md : Meta) (envs : Array (Option Env))
    (G : Array GStmt) (i : Nat) : String :=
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
      else if unpricedRecords impl then s!"{here}: writes builtin records the token model does not price"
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
              else if realCost br.steps.upper a + 10 * h ≤ base k then none
              else some s!"branch {b}: machine {realCost br.steps.upper a} ({br.steps.upper} \
                steps, {a} range checks){if h != 0 then s!" + holes {10 * h}" else ""} > tariff {base k}"
          | _, _ => some s!"branch {b} missing"
        s!"{here}: {", ".intercalate bad}"
    | _, _ => s!"{here}: no kernel fragment"
  | none => s!"{here}: outside the solver's graph"

/-- **Decide the tariff check** for an accepted composition. -/
def check (p : V1.Sierra) (cs : Casm) (cert : Cert) (md : Meta) (r : Report)
    (C : Composed p md r) : Except String (PLift (Tariffed p cs cert md r C)) :=
  if hk : constOnly p C.host = true then
    if hs : ∀ i, i < C.graph.size → inDom C.own i = true →
        StmtWithin p cs cert md r.envs C.graph i then
      .ok ⟨⟨hk, hs⟩⟩
    else
      let bad := (List.range C.graph.size).filter fun i =>
        inDom C.own i && !decide (StmtWithin p cs cert md r.envs C.graph i)
      let first := explain p cs cert md r.envs C.graph (bad.headD 0)
      let more := if bad.length > 1 then s!" ({bad.length - 1} more statements)" else ""
      .error s!"OBL-LF-COST: {first}{more}"
  else
    let names := p.types.filterMap fun (_, d) =>
      if (refusedBuiltins C.host).contains d.generic then some d.generic else none
    .error s!"OBL-LF-COST: builtins with unpriced tokens: {", ".intercalate names.eraseDups}"

end HairyCairoChecker.Gas.Tariff
