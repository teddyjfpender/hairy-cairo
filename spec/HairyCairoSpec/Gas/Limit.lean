import HairyCairoSpec.Gas.Ledger

/-! # An upper limit for the gas that an execution takes from the counter

`Gas.Ledger` proves that the counter pays for the modelled cost of an execution. This module proves
the other direction: how much the counter can fall at most, over every path, call and recursion.

A `Limits` proposal gives each statement `i` a number `cap i`, the most that the counter can fall
from there to the return of the function. Two things have no static limit, so an execution counts
them (`Metered`):

* how often it enters each function (`n`). A recursive function needs a counted entry on every
  cycle of calls. A loop of Cairo source is such a function;
* how much its system calls take above the `base` price that the proposal lists for their
  statements (`x`, a sum of `over`). It is zero where the operating system charges the base price.

`Sound.limit` bounds the fall of the counter on every execution that returns by
`cap entry + Σ n e · cap e + x`, with the sum over the counted functions `e`. A Cairo panic is a
return, so it is covered. A proposal only has to meet the local conditions `Limited`.
-/

namespace HairyCairoSpec.Gas

open HairyCairoSpec.Refine
open HairyCairoSpec.Sierra (RunContext ExecSem)

/-- What a system call takes from the counter in slot `0` above the listed price `b`. -/
def over : Option Int → List Value → List Value → Int
  | none, _, _ => 0
  | some b, vals, outs => max 0 (cellAt vals (some 0) - cellAt outs (some 0) - b)

theorem over_nonneg (b : Option Int) (vals outs : List Value) : 0 ≤ over b vals outs := by
  unfold over; split <;> omega

/-- `Returns` with its counts as indices: `n e` is how often the execution calls the function at
`e`, and `x` is what its system calls took above the listed prices. The first entry, which the
caller of the program makes, is not counted. -/
inductive Metered (P : Nat → Option PStmt) (H : RunContext) (base : Nat → Option Int) :
    Nat → Env Value → List Value → (Nat → Nat) → Int → Prop where
  /-- `return(args)`. -/
  | ret {i : Nat} {V : Env Value} {args : List Nat} {vs : List Value} :
      P i = some (.ret args) → V.get args = some vs → Metered P H base i V vs (fun _ => 0) 0
  /-- An invocation taking branch `b`. -/
  | invoke {i : Nat} {V : Env Value} {sem : ExecSem} {args : List Nat}
      {brs : List (Nat × List Nat)} {b : Nat} {vals outs : List Value} {t : Nat}
      {xs : List Nat} {vs : List Value} {n : Nat → Nat} {x : Int} :
      P i = some (.invoke sem args brs) → V.get args = some vals → (sem H).pre vals →
      (sem H).rel b vals outs → brs[b]? = some (t, xs) → outs.length = xs.length →
      Metered P H base t ((V.drop args).setAll xs outs) vs n x →
      Metered P H base i V vs n (over (base i) vals outs + x)
  /-- A call that returns, then the rest of the caller. -/
  | call {i : Nat} {V : Env Value} {entry : Nat} {ps args xs : List Nat} {vals rets : List Value}
      {vs : List Value} {n m : Nat → Nat} {x y : Int} :
      P i = some (.call entry ps args xs) → V.get args = some vals →
      Metered P H base entry (Env.ofList ps vals) rets n x → rets.length = xs.length →
      Metered P H base (i + 1) ((V.drop args).setAll xs rets) vs m y →
      Metered P H base i V vs (fun e => (if e = entry then 1 else 0) + n e + m e) (x + y)

/-- Every returning execution has its counts. -/
theorem Metered.of_returns {P : Nat → Option PStmt} {H : RunContext} (base : Nat → Option Int)
    {i : Nat} {V : Env Value} {vs : List Value} (h : Returns P H i V vs) :
    ∃ n x, Metered P H base i V vs n x := by
  induction h with
  | ret hp hv => exact ⟨_, _, .ret hp hv⟩
  | invoke hp hv pre rel br len _ ih =>
    obtain ⟨n, x, c⟩ := ih
    exact ⟨_, _, .invoke hp hv pre rel br len c⟩
  | call hp hv _ len _ ihc ihr =>
    obtain ⟨n, x, c⟩ := ihc
    obtain ⟨m, y, r⟩ := ihr
    exact ⟨_, _, .call hp hv c len r⟩

/-- An execution with counts is an execution. -/
theorem Metered.returns {P : Nat → Option PStmt} {H : RunContext} {base : Nat → Option Int}
    {i : Nat} {V : Env Value} {vs : List Value} {n : Nat → Nat} {x : Int}
    (h : Metered P H base i V vs n x) : Returns P H i V vs := by
  induction h with
  | ret hp hv => exact .ret hp hv
  | invoke hp hv pre rel br len _ ih => exact .invoke hp hv pre rel br len ih
  | call hp hv _ len _ ihc ihr => exact .call hp hv ihc len ihr

/-- The excess of the system calls is never negative. -/
theorem Metered.excess_nonneg {P : Nat → Option PStmt} {H : RunContext} {base : Nat → Option Int}
    {i : Nat} {V : Env Value} {vs : List Value} {n : Nat → Nat} {x : Int}
    (h : Metered P H base i V vs n x) : 0 ≤ x := by
  induction h with
  | ret => exact Int.le_refl _
  | invoke _ _ _ _ _ _ _ ih => have := over_nonneg; exact Int.add_nonneg (this _ _ _) ih
  | call _ _ _ _ _ ihc ihr => exact Int.add_nonneg ihc ihr

/-- Untrusted numbers that `Limited` checks. -/
structure Limits where
  /-- The most that the counter can fall from a statement to the return of its function, without
  the counted functions it enters and without the excess of system calls. -/
  cap : Nat → Int
  /-- Entries of the counted functions. -/
  counted : List Nat
  /-- The listed price of a system call statement. -/
  base : Nat → Option Int

/-- What the entries `n` of the counted functions `es` add. -/
def runs (cap : Nat → Int) (es : List Nat) (n : Nat → Nat) : Int :=
  (es.map fun e => (n e : Int) * cap e).sum

theorem runs_zero (cap : Nat → Int) (es : List Nat) : runs cap es (fun _ => 0) = 0 := by
  unfold runs
  induction es with
  | nil => rfl
  | cons e es ih => simp only [List.map_cons, List.sum_cons, ih]; simp

theorem runs_add (cap : Nat → Int) (es : List Nat) (n m : Nat → Nat) :
    runs cap es (fun e => n e + m e) = runs cap es n + runs cap es m := by
  unfold runs
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [Int.natCast_add, Int.add_mul] at ih
    simp only [List.map_cons, List.sum_cons, Int.natCast_add, Int.add_mul, ih]
    omega

theorem runs_absent (cap : Nat → Int) {es : List Nat} {a : Nat} (h : a ∉ es) :
    runs cap es (fun e => if e = a then 1 else 0) = 0 := by
  unfold runs
  induction es with
  | nil => rfl
  | cons e es ih =>
    have ne : e ≠ a := fun q => h (q ▸ List.mem_cons_self)
    simp only [List.map_cons, List.sum_cons, ih (fun m => h (List.mem_cons_of_mem _ m)), ne]
    simp

theorem runs_one (cap : Nat → Int) {es : List Nat} {a : Nat} (nd : es.Nodup) (h : a ∈ es) :
    runs cap es (fun e => if e = a then 1 else 0) = cap a := by
  induction es with
  | nil => cases h
  | cons e es ih =>
    obtain ⟨out, nd⟩ := List.nodup_cons.mp nd
    have split : runs cap (e :: es) (fun e => if e = a then 1 else 0) =
        ((if e = a then 1 else 0 : Nat) : Int) * cap e +
          runs cap es (fun e => if e = a then 1 else 0) := by
      unfold runs; simp only [List.map_cons, List.sum_cons]
    rw [split]
    by_cases q : e = a
    · subst q; rw [runs_absent cap out]; simp
    · rw [ih nd (List.mem_of_ne_of_mem (Ne.symm q) h)]; simp [q]

variable {L : Layout} {H : RunContext} {R : Nat → Env Value → Prop}

/-- Branch `b` of statement `i` lowers the counter by at most `d` and the excess of a system call,
on inputs read at a state of `R` from which the ledger has headroom. -/
def Falls (L : Layout) (H : RunContext) (R : Nat → Env Value → Prop) (base : Option Int) (i : Nat)
    (sem : ExecSem) (args : List Nat) (b t : Nat) (xs : List Nat) (d : Int) : Prop :=
  ∀ V vals outs g g', R i V → PinsHold L i V → V.get args = some vals → (sem H).rel b vals outs →
    outs.length = xs.length → level L i V = some g →
    g + resVal L i V + L.cred i V + L.w i < 2^64 →
    level L t ((V.drop args).setAll xs outs) = some g' → g ≤ g' + d + over base vals outs

/-- The local conditions on a proposal. -/
structure Limited (L : Layout) (H : RunContext) (R : Nat → Env Value → Prop) (T : Limits) :
    Prop where
  /-- No function is counted twice. -/
  once : T.counted.Nodup
  /-- A branch and what follows it fit the limit of the statement. -/
  invoke : ∀ {i sem args brs}, L.dom i → L.P i = some (.invoke sem args brs) →
    ∀ {b t xs}, brs[b]? = some (t, xs) →
      ∃ d, Falls L H R (T.base i) i sem args b t xs d ∧ d + T.cap t ≤ T.cap i
  /-- A call and what follows it fit, unless the callee is counted. -/
  call : ∀ {i e ps args xs}, L.dom i → L.P i = some (.call e ps args xs) →
    (if e ∈ T.counted then 0 else T.cap e) + T.cap (i + 1) ≤ T.cap i
  /-- Nothing falls after a return. -/
  ret : ∀ {i args}, L.dom i → L.P i = some (.ret args) → 0 ≤ T.cap i

/-- A callee with a counter starts at the level of the caller. -/
theorem level_enter_same {i e : Nat} {V : Env Value} {ps args xs : List Nat} {vals : List Value}
    (pass : Passes L i e ps args xs) (hv : V.get args = some vals) {g ge : Int}
    (lv : level L i V = some g) (le : level L e (Env.ofList ps vals) = some ge)
    (has : L.owner e ≠ none) : ge = g := by
  unfold Passes at pass
  revert pass
  cases hi : L.owner i <;> cases he : L.owner e <;> intro pass
  · exact (has he).elim
  · exact pass.elim
  · exact (has he).elim
  · rename_i x z
    obtain ⟨a, o, y, at_a, at_p, only, _, _, _, _⟩ := pass
    obtain ⟨c, hc, rfl⟩ := (level_some hi).mp lv
    obtain ⟨c', hc', rfl⟩ := (level_some he).mp le
    obtain ⟨v, hx, hva⟩ := get_at hv at_a
    rw [hc] at hx
    cases hx
    have alen : a < vals.length := (List.getElem?_eq_some_iff.mp hva).choose
    rw [Env.ofList, find?_setAll_unique ([] : Env Value) at_p only alen, hva] at hc'
    cases hc'
    rfl

/-- **The limit of a returning execution.** From a state of the domain at level `g` with headroom,
an execution that returns and that enters the counted functions `n` times, with system calls that
take `x` above their listed prices, returns a counter `out` with
`g ≤ out + cap i + Σ n e · cap e + x`. -/
theorem Sound.limit (S : Sound L H R) (cl : Closed L.P H R) {T : Limits} (ok : Limited L H R T)
    {i : Nat} {V : Env Value} {vs : List Value} {n : Nat → Nat} {x : Int}
    (h : Metered L.P H T.base i V vs n x) (dom : L.dom i) {g : Int} (lv : level L i V = some g)
    (room : g + resVal L i V + L.cred i V + L.w i < 2^64) (wi : 0 ≤ L.w i) (pins : PinsHold L i V)
    (rch : R i V) :
    ∃ out, outLevel L i vs = some out ∧ g ≤ out + T.cap i + runs T.cap T.counted n + x := by
  induction h generalizing g with
  | @ret i V args vs hp hv =>
    obtain ⟨-, out, ol, -, -⟩ := S.costed cl (.ret hp hv) dom lv room wi pins rch
    refine ⟨out, ol, ?_⟩
    have pos := ok.ret dom hp
    have same : g = out := by
      have rk := S.ret dom hp
      unfold RetOk at rk
      cases ho : L.owner i with
      | none =>
        rw [level_none ho] at lv
        simp [outLevel, ho] at ol
        cases lv; omega
      | some z =>
        rw [ho] at rk
        obtain ⟨o, hro, at_o⟩ := rk
        obtain ⟨v, hx, hvo⟩ := get_at hv at_o
        obtain ⟨c, hc, rfl⟩ := (level_some ho).mp lv
        rw [hx] at hc
        cases hc
        simpa [outLevel, ho, hro, hvo] using ol
    rw [runs_zero]
    omega
  | @invoke i V sem args brs b vals outs t xs vs n x hp hv pre rel br len _ ih =>
    obtain ⟨dt, fee, wt, rp, co, same, pt, g', lt, _, bound⟩ :=
      S.step dom hp hv rel br len lv room pins rch
    obtain ⟨d, falls, fit⟩ := ok.invoke dom hp br
    have fall := falls V vals outs g g' rch pins hv rel len lv room lt
    obtain ⟨out, ol, ob⟩ :=
      ih dt lt (by omega) wt pt (cl rch (Prefix.step hp hv pre rel br len))
    refine ⟨out, ?_, by omega⟩
    rw [← outLevel_congr rp same, ol]
  | @call i V e ps args xs vals rets vs n m x y hp hv cc len _ ihc ihr =>
    obtain ⟨de, dn, fee, we, wn, rp, cost, pass, cp, rese, keep, co, cc'⟩ := S.call dom hp
    obtain ⟨k, k0, enter, after⟩ := cc' V vals rch hv
    have after := after rets len
    obtain ⟨ge, le, gepos, gele⟩ := level_enter pass hv lv
    have r0 : resVal L e (Env.ofList ps vals) = 0 := resVal_none rese
    have ri := resVal_nonneg (L := L) (i := i) (V := V)
    have inner : R e (Env.ofList ps vals) := cl rch (.callIn hp hv .here)
    obtain ⟨s, c⟩ := Costed.of_returns (L := L) cc.returns
    obtain ⟨scp, outc, olc, ocpos, ocb⟩ :=
      S.costed cl c de le (by omega) we (pins_enter cp hv pins) inner
    rw [r0] at ocb
    obtain ⟨outc', olc', first⟩ := ihc de le (by omega) we (pins_enter cp hv pins) inner
    rw [olc] at olc'
    cases olc'
    obtain ⟨same, g', ln, gpos', which⟩ := level_return pass len lv olc
    have ce := S.credit e (Env.ofList ps vals)
    have g'b : g' + L.credOut e rets + s ≤ g + L.cred e (Env.ofList ps vals) + L.w e := by
      by_cases hn : L.owner e = none
      · rw [which.1 hn]
        have : outc = 0 := by simp [outLevel, hn] at olc; omega
        have : ge = 0 := by simp [level, hn] at le; omega
        omega
      · rw [which.2 hn]; omega
    have rk := resKeep_le (V := V) (outs := rets) keep
    obtain ⟨out, ol, rest⟩ := ihr dn ln (by omega) wn (pins_return cp pins)
      (cl rch (.callRet hp hv cc.returns len .here))
    have callee : g ≤ g' + T.cap e + runs T.cap T.counted n + x := by
      by_cases hn : L.owner e = none
      · rw [which.1 hn]
        have : outc = 0 := by simp [outLevel, hn] at olc; omega
        omega
      · rw [which.2 hn, ← level_enter_same pass hv lv le hn]; exact first
    have fit := ok.call dom hp
    have sum : runs T.cap T.counted (fun q => (if q = e then 1 else 0) + n q + m q) =
        (if e ∈ T.counted then T.cap e else 0) + runs T.cap T.counted n +
          runs T.cap T.counted m := by
      rw [runs_add, runs_add]
      split
      · rename_i mem; rw [runs_one T.cap ok.once mem]
      · rename_i mem; rw [runs_absent T.cap mem]
    refine ⟨out, by rw [← outLevel_congr rp same, ol], ?_⟩
    rw [sum]
    split at fit <;> rename_i mem <;> simp only [mem, ite_true, ite_false] <;> omega

end HairyCairoSpec.Gas
