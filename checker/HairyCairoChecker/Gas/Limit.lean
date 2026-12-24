import HairyCairoChecker.Gas.Compose
import HairyCairoSpec.Gas.Limit

/-! # Checked upper limits for the gas of a call

`HairyCairoSpec.Gas.Limit` proves how much the gas counter can fall at most when a proposal of
limits meets local conditions. This module decides those conditions for a whole Sierra program, on
top of an accepted composition (`Gas.Compose.Composed`), which says who owns the counter at every
statement. `Capped.sound` is the result for each function.

The proposal (`hc-cert/gas-limit/v1`) comes from `hc bound` and is not trusted. It names

* `cap`, the limit from each statement to the return of its function;
* `counted`, call statements with a price, which the limit adds for each run of the statement.
  Every cycle of calls needs one. The repetition of a loop is such a call;
* `prices`, the builtin prices, in the order of `iter_precost`. The theorem holds for a run whose
  price table has exactly these prices;
* `syscalls`, what each system call takes at least. Everything above that is counted by the
  execution itself (`Metered`), so a wrong number cannot make the theorem false.

Gas reserves are refused: the amount that they set aside is not static.

The theorem is about the Sierra meaning `strictMeaning p md` with the gas amounts of the checked
solver. It says nothing about the entry charge, about the price of a system call, or about how often
a loop runs.
-/

namespace HairyCairoChecker.Gas.Limit

open HairyCairoSpec HairyCairoSpec.Refine
open HairyCairoSpec.Gas (Arena Layout level outLevel tokenSum tokenCount PinsHold WidthsHold Limits
  Limited Metered over runs cellAt cellVal)
open HairyCairoChecker.V1
open HairyCairoChecker.Gas.Compose
open HairyCairoChecker.Gas.Credits
open Lean (Json)

/-- An untrusted proposal. -/
structure Proposal where
  /-- The limit at each statement. -/
  cap : Array Int
  /-- The counted call statements, with their prices. -/
  counted : List (Nat × Int)
  /-- Builtin prices, in the order of `iter_precost`. -/
  prices : List Int
  /-- The listed price of each system call, by the name in its selector. -/
  syscalls : List (String × Int)

/-- The limit at a statement. -/
def Proposal.at (q : Proposal) (i : Nat) : Int := (q.cap[i]?).getD 0

/-- The counted call statements. -/
def Proposal.sites (q : Proposal) : List Nat := q.counted.map (·.1)

/-- What a run of a counted call statement adds. -/
def Proposal.repeat (q : Proposal) (i : Nat) : Int := (q.counted.lookup i).getD 0

/-- The price of builtin `j`. -/
def Proposal.price (q : Proposal) (j : Nat) : Int := q.prices.getD j 0

/-- The listed price of a system call. -/
def Proposal.host (q : Proposal) (op : Sierra.SystemCall) : Int := (q.syscalls.lookup op.name).getD 0

/-- The amount of a gas statement under the listed builtin prices. -/
def Proposal.charge (q : Proposal) (k : Nat) (counts : List Nat) : Int :=
  k + tokenSum q.price (fun j => (counts.getD j 0 : Int))

/-- How much branch `b` lowers the counter at most. A refund counts below zero. -/
def fall (q : Proposal) : Impl → Nat → Option Int
  | .withdrawGas n, 0 => some n
  | .withdrawGas _, _ => some 0
  | .pricedWithdrawal _ n cs, 0 | .withdrawGasAll n cs, 0 =>
    if shaped cs then some (q.charge n cs) else none
  | .pricedWithdrawal _ _ _, _ | .withdrawGasAll _ _, _ => some 0
  | .redepositGas n, _ => if n < 2 ^ 64 then some (-n) else none
  | .pricedRefund false _ n cs, _ =>
    if shaped cs ∧ q.charge n cs < 2 ^ 64 then some (-q.charge n cs) else none
  | .pricedRefund true _ _ _, _ | .unspentGas _, _ | .rename, _ | .storeTemp, _ | .dup, _
  | .storeLocal, _ | .dictSquash, _ => some 0
  | .syscallFrame op, _ => some (q.host op)
  | _, _ => none

/-- The listed price of an operation, if it is a system call. -/
def listed (q : Proposal) : Impl → Option Int
  | .syscallFrame op => some (q.host op)
  | _ => none

/-- The listed price at a statement. -/
def baseAt (p : V1.Sierra) (md : Meta) (q : Proposal) (i : Nat) : Option Int :=
  match sourceAt p md i with
  | some (impl, _, _) => listed q impl
  | none => none

/-- The proposal as the theorem reads it. -/
def limits (p : V1.Sierra) (md : Meta) (q : Proposal) : Limits :=
  ⟨q.at, q.sites, q.repeat, baseAt p md q⟩

section Checks

variable (p : V1.Sierra) (md : Meta) (own : Array Slot) (q : Proposal)

/-- How much branch `b` of statement `i` lowers the counter at most. -/
def fallAt (i : Nat) (args : List Nat) (b : Nat) : Option Int :=
  match ownerOf own i with
  | none => some 0
  | some x =>
    if x ∈ args then
      match sourceAt p md i with
      | some (impl, _, _) => fall q impl b
      | none => none
    else some 0

/-- One branch of an invocation. -/
def BranchFits (i : Nat) (args : List Nat) (brs : List (Nat × List Nat)) (b : Nat) : Prop :=
  match brs[b]?, fallAt p md own q i args b with
  | some (t, _), some d => d + q.at t ≤ q.at i
  | _, _ => False

instance (i : Nat) (args : List Nat) (brs : List (Nat × List Nat)) (b : Nat) :
    Decidable (BranchFits p md own q i args brs b) := by
  unfold BranchFits; split <;> infer_instance

/-- The local condition at statement `i`. -/
def StmtFits (i : Nat) : Prop :=
  match strictMeaning p md i with
  | some (.ret _) => 0 ≤ q.at i
  | some (.invoke _ args brs) => ∀ b, b < brs.length → BranchFits p md own q i args brs b
  | some (.call e _ _ _) => q.at e + q.at (i + 1) ≤ q.at i + if i ∈ q.sites then q.repeat i else 0
  | none => False

instance (i : Nat) : Decidable (StmtFits p md own q i) := by
  unfold StmtFits; split <;> infer_instance

end Checks

/-- A composition with accepted limits. -/
structure Capped (p : V1.Sierra) (md : Meta) (r : Report) where
  /-- Who owns the counter, and the conditions that keep it in range. -/
  composed : Composed p md r
  /-- The accepted proposal. -/
  proposal : Proposal
  /-- No function is counted twice. -/
  once : proposal.sites.Nodup
  /-- The local conditions hold at every statement of the domain. -/
  fits : ∀ i, i < composed.own.size → inDom composed.own i = true →
    StmtFits p md composed.own proposal i

/-! ## Soundness -/

section Proofs

variable {p : V1.Sierra} {md : Meta}

/-- Under the listed builtin prices the runtime charge is the static one. -/
theorem charge_listed {q : Proposal} {H : Sierra.RunContext} {k : Nat} {cs : List Nat}
    (prices : ∀ j, j < tokenCount → H.prices j = q.price j) (len : shaped cs = true) :
    (H.charge k cs : Int) = q.charge k cs := by
  rw [HairyCairoSpec.Gas.charge_eq H k (shaped_sound len)]
  unfold Proposal.charge tokenSum
  congr 2
  apply List.map_congr_left
  intro j hj
  rw [prices j (List.mem_range.mp hj)]

private theorem add_small {g : Felt} {k : Nat} (hg : g.val < 2 ^ 64) (hk : k < 2 ^ 64) :
    (g + Felt.ofNat' k).val = g.val + k := by
  have prime := PRIME_eq
  rw [Felt.val_add, Felt.val_ofNat', Nat.mod_eq_of_lt (show k < PRIME by omega),
    Nat.mod_eq_of_lt (by omega)]

private theorem withdraw_fall {k b : Nat} {vals outs : List Value} {g g' : Felt}
    (rel : (Sierra.withdrawGas k).rel b vals outs) (at_a : vals[1]? = some [g])
    (at_o : outs[1]? = some [g']) :
    (b = 0 → (g.val : Int) = g'.val + k) ∧ (b ≠ 0 → g'.val = g.val) := by
  obtain ⟨rc, g0, r, rfl, rfl, h⟩ := rel
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
    List.cons.injEq, and_true] at at_a at_o
  subst at_a
  subst at_o
  rcases h with ⟨rfl, le, hr⟩ | ⟨rfl, -, rfl⟩
  · exact ⟨fun _ => by omega, fun h => absurd rfl h⟩
  · exact ⟨fun h => (nomatch h), fun _ => rfl⟩

/-- A squash gives gas back and takes none: its refund is below the credit that was in range. -/
private theorem squash_rises {A : Arena} {H : Sierra.RunContext} {r g a d r' g' a' x y : Felt}
    {u : Sierra.Dictionary.Usage} (valid : A.Valid H.heap)
    (bound : HairyCairoSpec.Gas.SquashBound A H.heap [[r], [g], [a], [d]])
    (low : HairyCairoSpec.Gas.squashDraw (A.credit H.heap) [[r], [g], [a], [d]] < 2 ^ 64)
    (small : g.val < 2 ^ 64) (h : Sierra.Dictionary.Trace H.heap r g a d r' g' a' x y u) :
    (g.val : Int) ≤ g'.val := by
  obtain ⟨k, le, refund, -⟩ := HairyCairoSpec.Gas.squash_paid valid h (by
    rintro start ⟨info, count, closed, idx, gap, pos, hi, -, -, -, -, -, hr, -, -, hs, he, -⟩
    obtain ⟨rfl, lt⟩ := bound r g a d info idx rfl pos hi hr
    have e : Felt.ofNat' idx.val = idx := by
      apply Fin.ext; rw [Felt.val_ofNat', Nat.mod_eq_of_lt idx.isLt]
    exact ⟨idx.val, lt, by unfold Arena.row; rw [e]; exact hs,
      by unfold Arena.row; rw [e]; exact he⟩)
  have prime := PRIME_eq
  simp only [HairyCairoSpec.Gas.squashDraw, Arena.credit, HairyCairoSpec.Gas.recordCredit] at low
  have e : g' = g + (g' - g) := by grind
  have v : g'.val = g.val + (g' - g).val := by
    conv => lhs; rw [e]
    rw [Felt.val_add, Nat.mod_eq_of_lt (by omega)]
  omega

/-- **Each gas statement lowers the counter by at most `fall`** and what a system call takes above
its listed price. -/
theorem fall_sound {q : Proposal} {impl : Impl} {a o b : Nat} {d : Int} {H : Sierra.RunContext}
    {A : Arena} {vals outs : List Value} {g g' : Felt}
    (prices : ∀ j, j < tokenCount → H.prices j = q.price j)
    (mv : gasMove impl = some (a, o)) (hd : fall q impl b = some d)
    (rel : (impl.sem H).rel b vals outs) (at_a : vals[a]? = some [g]) (at_o : outs[o]? = some [g'])
    (small : g.val < 2 ^ 64)
    (tbl : ∀ n cs, impl = .withdrawGasAll n cs → HairyCairoSpec.Gas.TableArg H vals)
    (squash : impl = .dictSquash → A.Valid H.heap ∧ HairyCairoSpec.Gas.SquashBound A H.heap vals ∧
      HairyCairoSpec.Gas.squashDraw (A.credit H.heap) vals < 2 ^ 64) :
    (g.val : Int) ≤ g'.val + d + over (listed q impl) vals outs := by
  have copy : ∀ {sem : Sierra.ExecSem}, HairyCairoSpec.Gas.Copies sem a o →
      (sem H).rel b vals outs → g' = g := fun c r => by
    have := c H b vals outs [g] r at_a
    rw [at_o] at this
    simpa using this
  cases impl <;> simp only [gasMove, moveOf, resMove, squashMove, reduceCtorEq, Option.some.injEq,
    Prod.mk.injEq] at mv <;> simp only [listed, over, Int.add_zero]
  all_goals try (obtain ⟨rfl, rfl⟩ := mv)
  case rename =>
    cases hd; rw [copy HairyCairoSpec.Gas.copies_identity rel]; omega
  case storeTemp =>
    cases hd; rw [copy HairyCairoSpec.Gas.copies_identity rel]; omega
  case dup =>
    cases hd; rw [copy HairyCairoSpec.Gas.copies_duplicate rel]; omega
  case storeLocal =>
    cases hd; rw [copy HairyCairoSpec.Gas.copies_storeLocal rel]; omega
  case unspentGas n =>
    cases hd; rw [copy (HairyCairoSpec.Gas.copies_unspent n) rel]; omega
  case redepositGas n =>
    simp only [fall] at hd
    split at hd <;> cases hd
    rename_i lt
    obtain ⟨-, g0, rfl, rfl⟩ := rel
    simp only [List.getElem?_cons_zero, Option.some.injEq, List.cons.injEq, and_true] at at_a at_o
    subst at_a
    subst at_o
    rw [add_small small lt]
    omega
  case withdrawGas n =>
    obtain ⟨paid, kept⟩ := withdraw_fall rel at_a at_o
    match b, hd with
    | 0, hd => cases hd; have := paid rfl; omega
    | b + 1, hd => cases hd; have := kept (by omega); omega
  case pricedWithdrawal c n cs =>
    obtain ⟨paid, kept⟩ := withdraw_fall (k := H.charge n cs) rel at_a at_o
    match b, hd with
    | 0, hd =>
      simp only [fall] at hd
      split at hd <;> cases hd
      rename_i len
      have := paid rfl
      rw [charge_listed prices len] at this
      omega
    | b + 1, hd => cases hd; have := kept (by omega); omega
  case withdrawGasAll n cs =>
    obtain ⟨rc, g0, tb, rfl, rel⟩ := rel
    have at_a : [[rc], [g0]][1]? = some [g] := by simpa using at_a
    match b, hd with
    | 0, hd =>
      simp only [fall] at hd
      split at hd <;> cases hd
      rename_i len
      have table := tbl n cs rfl
      simp only [HairyCairoSpec.Gas.TableArg, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq, List.cons.injEq, and_true] at table
      subst table
      have := (withdraw_fall (k := H.charge n cs) rel at_a at_o).1 rfl
      rw [charge_listed prices len] at this
      omega
    | b + 1, hd =>
      cases hd
      have := (withdraw_fall rel at_a at_o).2 (by omega)
      omega
  case pricedRefund query c n cs =>
    cases query with
    | true => cases hd; rw [copy (HairyCairoSpec.Gas.copies_query n cs) rel]; omega
    | false =>
      simp only [fall] at hd
      split at hd <;> cases hd
      rename_i ok
      obtain ⟨len, lt⟩ := ok
      rw [← charge_listed prices len] at lt ⊢
      obtain ⟨-, g0, rfl, h⟩ := rel
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      subst h
      simp only [List.getElem?_cons_zero, Option.some.injEq, List.cons.injEq, and_true] at at_a at_o
      subst at_a
      subst at_o
      rw [add_small small (by omega)]
      omega
  case syscallFrame op =>
    cases hd
    have e1 : cellAt vals (some 0) = g.val := by simp [cellAt, at_a, cellVal]
    have e2 : cellAt outs (some 0) = g'.val := by simp [cellAt, at_o, cellVal]
    rw [e1, e2]
    omega
  case dictSquash =>
    cases hd
    obtain ⟨valid, bound, low⟩ := squash rfl
    obtain ⟨-, r, g0, a, d, r', g1, a', p, q, u, rfl, rfl, tr⟩ := rel
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      List.cons.injEq, and_true] at at_a at_o
    subst at_a
    subst at_o
    have := squash_rises valid bound low small tr
    omega
  case gasReserveCreate => cases hd
  case feltBinOp op => cases op <;> cases hd

/-- What the composition decided about a branch, for the variable `x` that owns the counter. -/
theorem owner_step {r : Report} (c : Composed p md r) {i b t x : Nat} {sem : Sierra.ExecSem}
    {args xs : List Nat} {brs : List (Nat × List Nat)} (dom : inDom c.own i = true)
    (hp : strictMeaning p md i = some (.invoke sem args brs)) (br : brs[b]? = some (t, xs))
    (ho : ownerOf c.own i = some x) :
    (x ∉ args ∧ x ∉ xs ∧ ownerOf c.own t = some x) ∨
    (x ∈ args ∧ ∃ impl sbrs a o y, sourceAt p md i = some (impl, args, sbrs) ∧ sem = impl.sem ∧
      gasMove impl = some (a, o) ∧ args[a]? = some x ∧ xs[o]? = some y ∧
      (∀ j : Nat, xs[j]? = some y → j = o) ∧ ownerOf c.own t = some y ∧ TableOk c.pin impl args i) := by
  have ok := (c.stmtAt dom).2
  simp only [hp] at ok
  unfold InvokeCheck at ok
  split at ok
  case h_2 => exact ok.elim
  rename_i bs row
  have bl : b < brs.length := (List.getElem?_eq_some_iff.mp br).choose
  have at_b := ok.2 b bl
  unfold BranchAt at at_b
  rw [br] at at_b
  split at at_b
  case h_2 => exact at_b.elim
  rename_i e _
  cases e
  have owner := at_b.2.2.2.2.2.1
  unfold OwnerOk at owner
  rw [ho] at owner
  simp only at owner
  split at owner
  · rename_i mem
    right
    refine ⟨mem, ?_⟩
    unfold MoveOk at owner
    split at owner
    case h_2 => exact owner.elim
    rename_i impl args' sbrs src
    split at owner
    case h_2 => exact owner.elim
    rename_i a o mv
    obtain ⟨at_a, -, tbl, -, -, rest⟩ := owner
    split at rest
    case h_2 => exact rest.elim
    rename_i y at_o
    have strict := strict_of_plain src (plain_of_gasMove mv)
    rw [hp] at strict
    simp only [Option.some.injEq, PStmt.invoke.injEq] at strict
    obtain ⟨rfl, rfl, -⟩ := strict
    exact ⟨impl, sbrs, a, o, y, src, rfl, mv, at_a, at_o, fun j hj => rest.1 j
      (List.getElem?_eq_some_iff.mp hj).choose hj, rest.2, tbl⟩
  · rename_i mem
    exact Or.inl ⟨mem, owner.1, owner.2.1⟩

end Proofs

namespace Capped

variable {p : V1.Sierra} {md : Meta} {r : Report}

/-- What the theorem assumes about the builtin prices of the run. -/
def Priced (c : Capped p md r) (H : Sierra.RunContext) : Prop :=
  ∀ j, j < tokenCount → H.prices j = c.proposal.price j

/-- **The decided conditions are the local conditions of `Gas.Limit`.** -/
theorem limited (c : Capped p md r) {H : Sierra.RunContext} {A : Arena}
    {R : Nat → Env Value → Prop} (S : HairyCairoSpec.Gas.Sound (c.composed.L H A) H R)
    (prices : c.Priced H)
    (arena : c.composed.arena = true → HairyCairoSpec.Gas.ArenaBound (strictMeaning p md) H R A) :
    Limited (c.composed.L H A) H R (limits p md c.proposal) := by
  have fit : ∀ {i}, inDom c.composed.own i = true →
      StmtFits p md c.composed.own c.proposal i := fun d => c.fits _ (inDom_lt d) d
  refine ⟨c.once, ?_, ?_, ?_⟩
  · intro i sem args brs dom hp b t xs br
    have ok := fit dom
    unfold StmtFits at ok
    rw [show strictMeaning p md i = _ from hp] at ok
    have ok := ok b (List.getElem?_eq_some_iff.mp br).choose
    unfold BranchFits at ok
    rw [br] at ok
    split at ok
    case h_2 => exact ok.elim
    rename_i t' xs' d e hd
    cases e
    refine ⟨d, ?_, ok⟩
    intro V vals outs g g' rv pins hv rel len lv room lt
    have extra := HairyCairoSpec.Gas.over_nonneg ((limits p md c.proposal).base i) vals outs
    have low' := HairyCairoSpec.Gas.level_nonneg lt
    unfold fallAt at hd
    cases ho : ownerOf c.composed.own i with
    | none =>
      rw [ho] at hd
      cases hd
      rw [HairyCairoSpec.Gas.level_none (L := c.composed.L H A) ho] at lv
      cases lv
      omega
    | some x =>
      rw [ho] at hd
      simp only at hd
      rcases owner_step c.composed dom hp br ho with ⟨na, nx, ht⟩ |
        ⟨mem, impl, sbrs, a, o, y, src, rfl, mv, at_a, at_o, only, ht, tbl⟩
      · rw [ite_eq_right na] at hd
        cases hd
        rw [HairyCairoSpec.Gas.level_silent (L := c.composed.L H A) ho ht na nx, lv] at lt
        cases lt
        omega
      · rw [ite_eq_left mem, src] at hd
        obtain ⟨cell, hc, rfl⟩ := (HairyCairoSpec.Gas.level_some (L := c.composed.L H A) ho).mp lv
        obtain ⟨cell', hc', rfl⟩ := (HairyCairoSpec.Gas.level_some (L := c.composed.L H A) ht).mp lt
        obtain ⟨v, hx, hva⟩ := HairyCairoSpec.Gas.get_at hv at_a
        rw [hc] at hx
        cases hx
        rw [HairyCairoSpec.Gas.find?_moved at_o only len] at hc'
        have rn := HairyCairoSpec.Gas.resVal_nonneg (L := c.composed.L H A) (i := i) (V := V)
        have cn := S.credit i V
        have wn : 0 ≤ (c.composed.L H A).w i := by
          have := HairyCairoSpec.Gas.funded.statement c.composed.funded
            (c.composed.size ▸ inDom_lt dom)
          have := c.composed.tokenWallet_nonneg H dom
          show 0 ≤ c.composed.w i + _
          omega
        have small : cell.val < 2 ^ 64 := by omega
        have base : (limits p md c.proposal).base i = listed c.proposal impl := by
          show baseAt p md c.proposal i = _
          unfold baseAt
          rw [src]
        rw [base]
        refine fall_sound (A := A) prices mv hd rel hva hc' small ?_ ?_
        · rintro n cs rfl
          simp only [TableOk] at tbl
          split at tbl
          · rename_i x2 hx2
            exact HairyCairoSpec.Gas.argsPinned_of pins hv 2 x2 hx2 tbl
          · exact tbl.elim
        · rintro rfl
          have sq : squashAt p md i = true := (squashAt_iff src).mpr rfl
          have bound := arena (by simp [Composed.arena, arena_of_dict (p := p) (md := md) dom (.inl (.inr sq))])
          refine ⟨bound.valid, bound.squash i V args brs vals rv hp hv, ?_⟩
          obtain ⟨-, -, -, -, -, -, -, credits⟩ := S.invoke dom hp br
          have flow := (credits V vals outs rv hv rel len).2
          have after := S.credit t ((V.drop args).setAll xs outs)
          have draw : (c.composed.L H A).draw i b vals outs =
              HairyCairoSpec.Gas.squashDraw (A.credit H.heap) vals := by
            show drawAt p md A H i vals = _
            simp only [drawAt, sq, ↓reduceIte]
          rw [draw] at flow
          omega
  · intro i e ps args xs dom hp
    have ok := fit dom
    unfold StmtFits at ok
    rw [show strictMeaning p md i = _ from hp] at ok
    exact ok
  · intro i args dom hp
    have ok := fit dom
    unfold StmtFits at ok
    rw [show strictMeaning p md i = _ from hp] at ok
    exact ok

/-- **The checked limit of a function.** For a function `f` of the program, every execution that
returns, under the premises of `Composed.discharges` and the listed builtin prices: it has counts
(`n`: runs of each call statement, `x`: what its system calls took above their listed prices), and for
all counts that describe it, the counter falls from `g0` to `out` by at most
`cap f + Σ n j · price j + x`, with the sum over the counted call statements `j`. -/
theorem sound (c : Capped p md r) {f : SFunc} (hf : f ∈ p.funcs) {H : Sierra.RunContext}
    {A : Arena} {V : Env Value} {g0 : Int} (lv : level (c.composed.L H A) f.entry V = some g0)
    (pins : PinsHold (c.composed.L H A) f.entry V)
    (widths : WidthsHold (c.composed.credits.widAt f.entry) V)
    (budget : g0 + (c.composed.L H A).cred f.entry V + (c.composed.L H A).w f.entry < 2^64)
    (prices : c.Priced H)
    (host : c.composed.host = true →
      HairyCairoSpec.Gas.SyscallGasHost (strictMeaning p md) H f.entry V)
    (arena : c.composed.arena = true →
      HairyCairoSpec.Gas.ArenaHost (strictMeaning p md) H f.entry V A)
    {vs : List Value} (ret : Returns (strictMeaning p md) H f.entry V vs) :
    (∃ n x, Metered (strictMeaning p md) H (baseAt p md c.proposal) f.entry V vs n x) ∧
    ∀ n x, Metered (strictMeaning p md) H (baseAt p md c.proposal) f.entry V vs n x →
      ∃ out, outLevel (c.composed.L H A) f.entry vs = some out ∧
        g0 ≤ out + c.proposal.at f.entry + runs c.proposal.repeat c.proposal.sites n + x := by
  refine ⟨Metered.of_returns _ ret, fun n x counts => ?_⟩
  have S := c.composed.sound H A (fun j W => Prefix (strictMeaning p md) H f.entry V j W)
    (fun j W pf => c.composed.states hf widths pf)
    (fun hh i W op args brs vals rch hp hv => host hh i W op args brs vals rch hp hv) arena
  have cl : HairyCairoSpec.Gas.Closed (c.composed.L H A).P H
      (fun j W => Prefix (strictMeaning p md) H f.entry V j W) := HairyCairoSpec.Gas.closed_prefix
  have entry := c.composed.entries f hf
  have we : 0 ≤ (c.composed.L H A).w f.entry := by
    have := HairyCairoSpec.Gas.funded.statement c.composed.funded
      (c.composed.size ▸ inDom_lt entry.1)
    have := c.composed.tokenWallet_nonneg H entry.1
    show 0 ≤ c.composed.w f.entry + _
    omega
  have room : g0 + HairyCairoSpec.Gas.resVal (c.composed.L H A) f.entry V +
      (c.composed.L H A).cred f.entry V + (c.composed.L H A).w f.entry < 2^64 := by
    rw [HairyCairoSpec.Gas.resVal_none entry.2.2.2]; omega
  exact S.limit cl (c.limited S prices arena) counts entry.1 lv room we pins .here

end Capped

/-! ## Reading and deciding a proposal -/

/-- The theorem that a receipt cites. -/
def theoremName : String := "HairyCairoChecker.Gas.Limit.Capped.sound"

/-- Read `hc-cert/gas-limit/v1`. It must name the program and the cost table under check. -/
def Proposal.parse (j : Json) (sierra costs : String) : Except String Proposal := do
  certFields j "gas limit" ["format", "sierra_sha256", "costs_sha256", "cap", "counted", "prices",
    "syscalls"] []
  unless (← j.getObjValAs? String "format") == "hc-cert/gas-limit/v1" do
    throw "OBL-GAS-LIMIT: unsupported format"
  unless (← j.getObjValAs? String "sierra_sha256") == sierra &&
      (← j.getObjValAs? String "costs_sha256") == costs do
    throw "OBL-GAS-LIMIT: the limits belong to another program or cost table"
  let prices ← (← getList j "prices").mapM getIntish
  unless prices.length == tokenCount do throw "OBL-GAS-LIMIT: expected seven builtin prices"
  let syscalls ← (← getList j "syscalls").mapM fun row => do
    let #[name, price] ← row.getArr? | throw "OBL-GAS-LIMIT: a system call needs a name and a price"
    pure (← name.getStr?, ← getIntish price)
  let counted ← (← getList j "counted").mapM fun row => do
    let #[site, price] ← row.getArr? | throw "OBL-GAS-LIMIT: a call needs a statement and a price"
    pure (← site.getNat?, ← getIntish price)
  unless (syscalls.map (·.1)).Nodup do throw "OBL-GAS-LIMIT: a system call has two prices"
  pure { cap := (← (← getList j "cap").mapM getIntish).toArray,
         counted, prices, syscalls }

/-- Decide the conditions, or name the first statement where they fail. -/
def check {p : V1.Sierra} {md : Meta} {r : Report} (c : Composed p md r) (q : Proposal) :
    Except String (Capped p md r) :=
  if once : q.sites.Nodup then
    if fits : ∀ i, i < c.own.size → inDom c.own i = true → StmtFits p md c.own q i then
      .ok ⟨c, q, once, fits⟩
    else
      let bad := (List.range c.own.size).find? fun i =>
        inDom c.own i && !decide (StmtFits p md c.own q i)
      .error s!"OBL-GAS-LIMIT: statement {bad.getD 0}: the limit does not cover this statement"
  else .error "OBL-GAS-LIMIT: a statement is counted twice"

/-- A report without obligations: a limit cites none, so `Composed.sites` has nothing to cover. -/
def noReport : Report := { certified := 0, glue := 0, uncertified := [], hints := 0 }

/-- Check a proposal for a Sierra program and its cost table, and describe the result. -/
def receipt (sierra costs proposal : Json) (sierraDigest costsDigest proposalDigest : String) :
    Except String Json := do
  let p ← V1.Sierra.parse sierra
  let table ← Gas.Costs.parse costs .cairo222
  let q ← Proposal.parse proposal sierraDigest costsDigest
  let ⟨md, paid⟩ ← Math.Redeposit.price p table sierraDigest
  let composed ← Compose.check p md noReport paid
  let capped ← check composed q
  let number (i : Int) : Json := .num (i : Lean.JsonNumber)
  let assumptions := ["the run's price table has the listed builtin prices",
      "entry counter + entry wallet < 2^64"] ++
    (if composed.host then [HairyCairoSpec.Gas.syscallGasHostName] else []) ++
    (if composed.arena then [HairyCairoSpec.Gas.arenaName] else [])
  return .mkObj [("format", .str "hc-check/gas-limit/v1"), ("theorem", .str theoremName),
    ("sierra_sha256", .str sierraDigest), ("costs_sha256", .str costsDigest),
    ("proposal_sha256", .str proposalDigest), ("model", .str "sierra"),
    ("statement", .str
      "gas(entry) - gas(return) <= cap(entry) + sum(runs(j) * price(j), counted calls j) + excess of system calls"),
    ("limits", .arr (p.funcs.map fun f => .arr #[number f.entry, number (capped.proposal.at f.entry)]).toArray),
    ("counted", .arr (capped.proposal.counted.map fun (i, price) =>
      .arr #[number i, number price]).toArray), ("assumptions", Lean.toJson assumptions),
    ("casm", .bool false), ("production", .bool false)]

end HairyCairoChecker.Gas.Limit
