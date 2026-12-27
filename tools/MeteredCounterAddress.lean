import MeteredCounterSteps

/-! Address checks in the original counter. The negative arm in the
constructor and decrease uses a different radix from the accepting arm.
We recover both numerical bounds from range checks, including equality
at the largest permitted low limb on the negative arm. -/
open CairoVM CairoVM.Contracts CairoVM.Contracts.Metered
open CairoVM.Execution.Base MeteredTrace

namespace MeteredCounter.AddressTest

/-- The multiplier on the negative arm. -/
abbrev excess : Nat := 313594649253062377472

/-- The multiplier on the accepting arm. -/
abbrev unit : Nat := 10633823966279326983230456482242756608

/-- The final range check constrains the original low limb after adding
an offset. The calculation cannot wrap at the field modulus. -/
theorem low_bound {f : Felt} {d : Nat} (fit : f.val < 2^128) (small : d ≤ 2^128)
    (ok : (f + Felt.ofNat d).val < 2^128) : f.val + d < 2^128 := by
  have large : 2^128 + 2^128 < feltModulus := by decide
  have di : d < feltModulus := by omega
  have sum : f.val + d < feltModulus := by omega
  simpa only [Felt.ofNat,Fin.val_add,Nat.mod_eq_of_lt di,Nat.mod_eq_of_lt sum] using ok

/-- Even the maximum possible expression on a false-negative address
branch is at most p−1. A 251-bit address can never follow that route. -/
theorem negative {a : Nat} {hi lo : Felt} (valid : a < 2^251)
    (high : hi.val < 2^128) (low : lo.val < 2^128)
    (shifted : (lo + Felt.ofNat (2^128-excess-1)).val < 2^128)
    (eq : Felt.ofNat a = hi * Felt.ofNat excess + lo + Felt.ofNat (2^251)) : False := by
  have bound := low_bound low (show 2^128-excess-1 ≤ 2^128 by decide) shifted
  have big : 2^251 < feltModulus := by decide
  have cap : lo.val ≤ excess := by omega
  have max : feltModulus = 2^128 * excess + 2^251 + 1 := by decide
  have upper := Nat.mul_le_mul_right excess high
  rw [Nat.succ_mul] at upper
  have s1 : hi.val * excess < feltModulus := by omega
  have s2 : hi.val * excess + lo.val < feltModulus := by omega
  have s3 : hi.val * excess + lo.val + 2^251 < feltModulus := by omega
  have small : excess < feltModulus := by decide
  have h := congrArg Fin.val eq
  simp only [Felt.ofNat,Fin.val_add,Fin.val_mul,Nat.mod_eq_of_lt small,
    Nat.mod_eq_of_lt big,Nat.mod_eq_of_lt (valid.trans big),Nat.mod_eq_of_lt s1,
    Nat.mod_eq_of_lt s2,Nat.mod_eq_of_lt s3] at h
  omega

/-- The honest address witness divides by 2^123, then range-checks high,
low and shifted low. -/
theorem limbs {a : Nat} (valid : a < 2^251) :
    a / unit < 2^128 ∧ a % unit < unit ∧ a % unit < 2^128 ∧
      (2^128-unit) + a % unit < 2^128 ∧
      a / unit * unit + a % unit = a := by
  have pos : 0 < unit := by decide
  have small : unit < 2^128 := by decide
  have high : a / unit < 2^128 := (Nat.div_lt_iff_lt_mul pos).mpr valid
  have low := Nat.mod_lt a pos
  exact ⟨high,low,low.trans small,by omega,by rw [Nat.mul_comm,Nat.add_comm,Nat.mod_add_div]⟩

#print axioms low_bound
#print axioms negative
#print axioms limbs
end MeteredCounter.AddressTest
