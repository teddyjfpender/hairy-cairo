import HairyCairoSpec.Target.DutyProducts
import HairyCairoSpec.Target.DutySigned

/-! # Controls for the honest advice

Two Sierra premises do not suffice for completion. The first example shows why a script carries token
claims, the second why `bounded_int_constrain` has advice only at the boundary zero. The others show
that the premises of the new duties can hold and that a wrong value is not accepted.
-/

namespace HairyCairoSpec.Target.Controls

open HairyCairoSpec.Casm HairyCairoSpec.Refine HairyCairoSpec.Sierra HairyCairoSpec.Target

/-- **Why claims are needed.** The arguments satisfy the premise of `u128_mul_guarantee_verify`, but no
output is related to them, because `1 * 1` is not `0`. -/
theorem bad_token : verifyMul.pre [[0], [1, 1, 0, 0]] ∧ ∀ b outs, ¬ verifyMul.rel b [[0], [1, 1, 0, 0]] outs := by
  refine ⟨⟨[0], 1, 1, 0, 0, rfl, by decide, by decide⟩, ?_⟩
  rintro b outs ⟨-, rc, x, y, hi, lo, same, -, ok⟩
  cases same
  exact absurd ok.2.2 (by decide)

/-- The stronger premise holds for a correct token and fails for that one. -/
theorem good_token : VerifyPre [[0], [1, 1, 0, 1]] ∧ ¬ VerifyPre [[0], [1, 1, 0, 0]] := by
  refine ⟨⟨[0], 1, 1, 0, 1, rfl, by decide, by decide, by decide, by decide, by decide⟩, ?_⟩
  rintro ⟨rc, x, y, hi, lo, same, -, -, ok⟩
  cases same
  exact absurd ok.2.2 (by decide)

/-- **Why only the boundary zero.** `-2^128` satisfies the premise of `bounded_int_constrain`. At the
boundary one, both range checks of the code fail on it, so no prover completes. -/
theorem far_from_one : let x := Felt.ofInt (-2 ^ 128)
    machineInteger x ∧ ¬ (x + Felt.ofInt (2 ^ 128 - 1)).val < 2 ^ 128 ∧ ¬ (x + Felt.ofInt (-1)).val < 2 ^ 128 := by
  unfold machineInteger
  decide

/-- The advice for a product writes the high limb first. -/
theorem product_example : (productAdvice [[Felt.ofNat' (2 ^ 127)], [6]] 0).stack = [3, 0] := by decide

/-- The three exits of an addition of 8-bit integers write different flags. -/
theorem signed_example :
    (signedAdvice false (2 ^ 7) [[0], [100], [27]] 0).stack[1]? = some 1 ∧
      (signedAdvice false (2 ^ 7) [[0], [100], [28]] 0).stack.drop 1 = [0, 1, 0] ∧
      (signedAdvice true (2 ^ 7) [[0], [-100], [29]] 0).stack.drop 1 = [0, 0, Felt.ofNat' (2 ^ 128 - 1)] := by
  decide

end HairyCairoSpec.Target.Controls
