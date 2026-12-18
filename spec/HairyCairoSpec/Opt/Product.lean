import HairyCairoSpec.Refine.Libfuncs.Guarantee

/-! # Products with a narrow factor

A u64 by u128 product fits well below the Cairo prime. Three range
checks and one field equation characterize exactly the same high and
low limbs as Sierra's wide multiplication and its guarantee verifier.
-/

namespace HairyCairoSpec.Opt.Product

open HairyCairoSpec.Refine HairyCairoSpec.Sierra

/-- These are the constraints on the two arbitrary outputs of WideMul128. -/
def accepts (a b hi lo : Felt) : Prop :=
  hi.val < 2^128 ∧ lo.val < 2^128 ∧
  (hi + Felt.ofInt (2^128 - 2^64)).val < 2^128 ∧
  a * b = hi * Felt.ofInt (2^128) + lo

private theorem narrow {hi : Felt} (h : hi.val < 2^128) :
    (hi + Felt.ofInt (2^128 - 2^64)).val < 2^128 ↔ hi.val < 2^64 := by
  have := two_pow_251_lt_PRIME
  rw [Felt.val_add, show (Felt.ofInt (2^128 - 2^64)).val = 2^128 - 2^64 by decide,
      Nat.mod_eq_of_lt (by omega)]
  omega

/-- The product and both sides of the checked equation lift without wrap. -/
theorem equivalent {a b hi lo : Felt} (ha : a.val < 2^64) (hb : b.val < 2^128) :
    accepts a b hi lo ↔ MulOK a b hi lo := by
  have hp := two_pow_251_lt_PRIME
  obtain ⟨prod, bound⟩ := exact_product ha hb
  have exactRhs (hh : hi.val < 2^64) (hl : lo.val < 2^128) :
      (hi * Felt.ofInt (2^128) + lo).val = hi.val * 2^128 + lo.val := by
    rw [Felt.val_add, exact_scale128 (by omega), Nat.mod_eq_of_lt (by omega)]
  constructor
  · rintro ⟨hh, hl, fix, eq⟩
    have rhs := exactRhs ((narrow hh).mp fix) hl
    rw [← eq, prod] at rhs
    exact ⟨hh, hl, rhs⟩
  · rintro ⟨hh, hl, eq⟩
    have small : hi.val < 2^64 := by omega
    refine ⟨hh, hl, (narrow hh).mpr small, Fin.ext ?_⟩
    rw [prod, eq, exactRhs small hl]

/-- No second choice of hints can change the high limb (including the
overflow branch) or the low limb. -/
theorem unique {a b hi lo hi' lo' : Felt} (ha : a.val < 2^64) (hb : b.val < 2^128)
    (h : accepts a b hi lo) (h' : accepts a b hi' lo') : hi = hi' ∧ lo = lo' :=
  ((equivalent ha hb).mp h).unique ((equivalent ha hb).mp h')

end HairyCairoSpec.Opt.Product
