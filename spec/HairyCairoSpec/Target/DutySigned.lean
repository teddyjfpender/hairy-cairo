import HairyCairoSpec.Refine.Libfuncs.Overflow
import HairyCairoSpec.Target.DutyHints

/-! # The local duty of signed overflow checks

HONEST ONLY. A signed addition or subtraction has three exits: in range, below and above. The prover
writes two flags that select the exit, and the shifted result that the exit checks.
-/

namespace HairyCairoSpec.Target

open HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Sierra

variable {m : Memory} {s : Registers} {c : Compiled} {ins : List RefExpr} {cur k : Nat}

/-- The flags of the exit, then the shifted results. -/
def signedAdvice (sub : Bool) (h : Int) (vals : List Sierra.Value) (_ : Nat) : Advice :=
  match vals with
  | [_, [x], [y]] =>
    let z := signedOp sub x y
    let n := Felt.ofInt
    if z < -h then { stack := [n z, 0, 0, n (z + (2 ^ 128 + h))], checks := [n (z + (2 ^ 128 + h))] }
    else if h ≤ z then { stack := [n z, 0, 1, n (z - h)], checks := [n (z - h)] }
    else if h = 2 ^ 127 then { stack := [n z, 1, n (z + h)], checks := [n (z + h)] }
    else { stack := [n z, 1, n (z + h), n (z + (2 ^ 128 - h))], checks := [n (z + h), n (z + (2 ^ 128 - h))] }
  | _ => {}

private theorem small_int {z : Int} (lo : 0 ≤ z) (hi : z < 2 ^ 128) : (Felt.ofInt z).val < 2 ^ 128 := by
  rw [Felt.val_ofInt, PRIME_eq]; omega

private theorem signed_start {sub : Bool} {a b : CellRef} {x y : Felt} (hx : a.read m s = some x)
    (hy : b.read m s = some y) (h : (tmp 0).read m s = some (Felt.ofInt (signedOp sub x y))) :
    (signedAssert sub a b).Holds m s := by
  cases sub
  · refine holds_plus (q := y) ?_ hx hy
    rw [h, show signedOp false x y = asInt x + asInt y from rfl, ← encode_add, ofInt_asInt, ofInt_asInt]
  · refine holds_diff (p := x) (q := y) ?_ hx hy
    rw [h, show signedOp true x y = asInt x - asInt y from rfl, ← encode_sub, ofInt_asInt, ofInt_asInt]

/-- The size of a three-way fragment. -/
private theorem threeway_size {a : ThreeWay} {T U : Int} {o : Option (CellRef × Nat)} {uses : RcUses}
    (h : a.build T U o uses = some c) : 8 ≤ codeSize c.code ∧ c.rcBase = o := by
  unfold ThreeWay.build at h
  split at h <;> cases h
  exact ⟨by rw [a.size]; omega, rfl⟩

theorem signed_serves {sub : Bool} {h T U : Int} (hc : signedOverflowImpl sub h T U ins = some c) :
    Serves c (signedOverflow sub h).pre ins (signedAdvice sub h) NoClaim := by
  unfold signedOverflowImpl at hc
  split at hc
  case h_2 => cases hc
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hc
  obtain ⟨⟨rc, k⟩, hrc, a, ha, b, hb, hc⟩ := hc
  split at hc
  case isFalse => cases hc
  rename_i limits
  have bounds : ∀ x y : Felt, -h ≤ asInt x ∧ asInt x < h ∧ -h ≤ asInt y ∧ asInt y < h →
      -(2 * h) ≤ signedOp sub x y ∧ signedOp sub x y < 2 * h := by
    intro x y _; unfold signedOp; split <;> omega
  refine threeway_serves hc ?_ ?_
  · rintro _ ap ⟨p, x, y, rfl, near⟩ _ _
    have near := bounds x y near
    have size := (threeway_size hc).1
    have site : c.rcBase ≠ none := by simp [(threeway_size hc).2]
    simp only [signedAdvice]
    repeat' split
    all_goals
      refine Advice.fits_checks size (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) ?_ site rfl rfl
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    all_goals first
      | exact small_int (by omega) (by omega)
      | exact ⟨small_int (by omega) (by omega), small_int (by omega) (by omega)⟩
  · rintro m s _ cur ⟨hev, ⟨p, x, y, rfl, near⟩, small, ptr, w⟩
    simp only [refs_cons, cell_of ha, cell_of hb] at hev
    obtain ⟨-, ra, rb, -⟩ := hev
    obtain ⟨P, hP, at_⟩ := ptr _ _ rfl
    have start := signed_start (sub := sub) ra rb
    simp only [signedAdvice] at w ⊢
    generalize signedOp sub x y = z at *
    split at w <;> rename_i low
    · simp only [low, ite_true]
      have c0 := w.tmp (k := 0) rfl
      have c3 := w.tmp (k := 3) rfl
      refine ⟨⟨start c0, trivial⟩, 0, w.tmp (k := 1) rfl, .inr ⟨rfl, 0, w.tmp (k := 2) rfl, .inl ⟨rfl,
        ⟨holds_plus (c3.trans (congrArg some (encode_add _ _).symm)) c0 rfl, holds_ptr w hP at_ (j := 0) c3 rfl, trivial⟩, ?_⟩⟩⟩
      exact outs_checks (vs := [[Felt.ofInt z + Felt.ofInt (2 * h)]]) (n := 1) (by cases sub <;> exact Nat.le_of_ble_eq_true rfl) rfl
        (next_here small hP at_) (by simp [evalRefs, RefExpr.eval, CellExpr.eval, DerefOrImm.eval, c0]) rfl
    simp only [low, ite_false]
    split at w <;> rename_i high
    · simp only [high, ite_true]
      have c0 := w.tmp (k := 0) rfl
      have c3 := w.tmp (k := 3) rfl
      refine ⟨⟨start c0, trivial⟩, 0, w.tmp (k := 1) rfl, .inr ⟨rfl, 1, w.tmp (k := 2) rfl, .inr ⟨by decide,
        ⟨holds_diff (c3.trans (congrArg some (encode_sub _ _).symm)) c0 rfl, holds_ptr w hP at_ (j := 0) c3 rfl, trivial⟩, ?_⟩⟩⟩
      exact outs_checks (vs := [[Felt.ofInt z - Felt.ofInt (2 * h)]]) (n := 1) (by cases sub <;> exact Nat.le_of_ble_eq_true rfl) rfl
        (next_here small hP at_) (by simp [evalRefs, RefExpr.eval, CellExpr.eval, DerefOrImm.eval, c0]) rfl
    simp only [high, ite_false]
    split at w <;> rename_i big
    · simp only [signedOk, signedChecks, big, ite_true] at w ⊢
      have c0 := w.tmp (k := 0) rfl
      have c2 := w.tmp (k := 2) rfl
      refine ⟨⟨start c0, trivial⟩, 1, w.tmp (k := 1) rfl, .inl ⟨by decide,
        ⟨holds_plus (c2.trans (congrArg some (encode_add _ _).symm)) c0 rfl, holds_ptr w hP at_ (j := 0) c2 rfl, trivial⟩, ?_⟩⟩
      exact outs_checks (n := 1) (by cases sub <;> exact Nat.le_of_ble_eq_true rfl) rfl (pointer_here small hP at_ 1)
        (refs_cons.mpr ⟨ref_deref c0, rfl⟩) rfl
    · simp only [signedOk, signedChecks, big, ite_false, List.cons_append, List.nil_append]
      have c0 := w.tmp (k := 0) rfl
      have c2 := w.tmp (k := 2) rfl
      have c3 := w.tmp (k := 3) rfl
      refine ⟨⟨start c0, trivial⟩, 1, w.tmp (k := 1) rfl, .inl ⟨by decide,
        ⟨holds_plus (c2.trans (congrArg some (encode_add _ _).symm)) c0 rfl, holds_ptr w hP at_ (j := 0) c2 rfl,
          holds_plus (c3.trans (congrArg some (encode_add _ _).symm)) c0 rfl, holds_ptr w hP at_ (j := 1) c3 rfl, trivial⟩, ?_⟩⟩
      exact outs_checks (n := 2) (by cases sub <;> exact Nat.le_of_ble_eq_true rfl) rfl (pointer_here small hP at_ 2)
        (refs_cons.mpr ⟨ref_deref c0, rfl⟩) rfl

end HairyCairoSpec.Target
