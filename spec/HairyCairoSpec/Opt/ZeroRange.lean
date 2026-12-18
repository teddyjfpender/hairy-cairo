import HairyCairoSpec.Refine.Libfuncs.Signed

/-! A zero-based unsigned interval has only a successful branch.
This is a statement about typed inputs. A bare field element can encode
a negative number and does not by itself satisfy the premise. -/

namespace HairyCairoSpec.Opt.ZeroRange

open HairyCairoSpec.Refine HairyCairoSpec.Sierra

/-- The endpoints satisfy the signed-distance precondition. -/
theorem nearby {n : Felt} (h : n.val < 2^128) : Near (2^128) n 0 := by
  have hz : (0 : Felt).val = 0 := rfl
  simp only [Near, asInt, h, hz, ite_true]
  split <;> omega

/-- Exactly the successful branch is possible in the Sierra relation. -/
theorem constructor_iff {n rc : Felt} (h : n.val < 2^128) {b : Nat} {ws : List Sierra.Value} :
    intRangeTryNew.rel b [[rc], [0], [n]] ws ↔
      b = 0 ∧ ws = [[rc + 1], [0, n]] := by
  have le : asInt 0 ≤ asInt n := by
    have hz : (0 : Felt).val = 0 := rfl
    simp only [asInt, hz, h, ite_true]
    split <;> omega
  have ok : intRangeTryNew.rel 0 [[rc], [0], [n]] [[rc + 1], [0, n]] :=
    ⟨rc, 0, n, rfl, Or.inl ⟨rfl, le, rfl⟩⟩
  constructor
  · intro result
    exact intRangeTryNew_det _ _ _ _ _ ⟨rc, 0, n, rfl, nearby h⟩ result ok
  · rintro ⟨rfl, rfl⟩
    exact ok

/-- The two range-check constraints of the original comparison, for any hint value. -/
def checked (n flag : Felt) : Prop :=
  if flag = 0 then (n - 0 + Felt.ofInt (2^128)).val < 2^128 else (n - 0).val < 2^128

/-- No witness can select the empty interval on an unsigned endpoint, even at zero. -/
theorem checked_iff {n flag : Felt} (h : n.val < 2^128) :
    checked n flag ↔ flag ≠ 0 := by
  have exactDiff : (n - 0).val < 2^128 := by
    have hz : (0 : Felt).val = 0 := rfl
    rw [Felt.val_sub, hz, Nat.sub_zero, Nat.add_mod_left, Nat.mod_eq_of_lt n.isLt]
    exact h
  by_cases hflag : flag = 0
  · have le := (diff_nonneg (Nat.le_refl _) (nearby h) exactDiff).1
    simp only [checked, hflag, ite_true, ne_eq, not_true_eq_false, iff_false]
    intro bad
    exact (Int.not_lt_of_ge le) (diff_neg (Nat.le_refl _) (nearby h) bad).1
  · simp [checked, hflag, exactDiff]

/-- Any pure callee sees the same two endpoints and carried values. The
caller exposes its field result, while the separate RC cursor advances
by one in the original and stays put in the specialization. -/
theorem same_result {α : Type} {n flag : Felt} (h : n.val < 2^128)
    (ok : checked n flag) (carry : List Felt) (callee : List Felt → α) :
    callee ((if flag = 0 then n else 0) :: n :: carry) = callee (0 :: n :: carry) := by
  simp [(checked_iff h).mp ok]

end HairyCairoSpec.Opt.ZeroRange
