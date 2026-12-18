import HairyCairoSpec.Casm.Packed
import HairyCairoSpec.Refine.Fermat

/-! # The Mersenne base field

The certificate excludes small divisors in a balanced tree. Fermat's
theorem then rules out the two possible obstructions to cancellation
in the quadratic extensions.
-/

namespace HairyCairoSpec.Casm.Packed

open HairyCairoSpec.Refine

private def test : Nat → Nat → Bool
  | 0, start => modulus % start != 0
  | n+1, start => test n start && test n (start + 2 ^ n)

private theorem excludes {n start d : Nat} (h : test n start = true)
    (lo : start ≤ d) (hi : d < start + 2 ^ n) : ¬d ∣ modulus := by
  induction n generalizing start with
  | zero =>
    have eq : d = start := by omega
    rw [test, bne_iff_ne] at h
    exact fun dvd => h (Nat.mod_eq_zero_of_dvd (eq ▸ dvd))
  | succ n ih =>
    rw [test, Bool.and_eq_true] at h
    rw [Nat.pow_succ] at hi
    by_cases lt : d < start + 2 ^ n
    · exact ih h.1 lo lt
    · exact ih h.2 (by omega) (by omega)

set_option maxHeartbeats 3000000 in
private theorem trial : test 16 2 = true := by decide

/-- A prime certificate for the 31-bit modulus. -/
theorem factors {a b : Nat} (eq : modulus = a * b) : a = 1 ∨ b = 1 := by
  by_cases ha : a ≤ 1
  · have : a ≠ 0 := by intro e; rw [e, Nat.zero_mul] at eq; exact absurd eq (by decide)
    omega
  by_cases hb : b ≤ 1
  · have : b ≠ 0 := by intro e; rw [e, Nat.mul_zero] at eq; exact absurd eq (by decide)
    omega
  by_cases la : a < 2 + 2 ^ 16
  · exact False.elim (excludes trial (by omega) la ⟨b, eq⟩)
  by_cases lb : b < 2 + 2 ^ 16
  · exact False.elim (excludes trial (by omega) lb ⟨a, eq.trans (Nat.mul_comm ..)⟩)
  have big := Nat.mul_le_mul (Nat.le_of_not_gt la) (Nat.le_of_not_gt lb)
  rw [← eq] at big
  exact absurd big (by decide)

/-- Zero products in M31. -/
theorem mul_zero {x y : M} (h : x * y = 0) : x = 0 ∨ y = 0 := by
  have div : modulus ∣ x.val * y.val := Nat.dvd_of_mod_eq_zero (congrArg Fin.val h)
  obtain ⟨k, hk⟩ := Nat.gcd_dvd_left modulus x.val
  rcases factors hk with unit | all
  · have cancel := Nat.dvd_gcd_mul_iff_dvd_mul.mpr div
    rw [unit, Nat.one_mul] at cancel
    exact Or.inr (Fin.ext (Nat.eq_zero_of_dvd_of_lt cancel y.isLt))
  · rw [all, Nat.mul_one] at hk
    have dx := Nat.gcd_dvd_right modulus x.val
    rw [← hk] at dx
    exact Or.inl (Fin.ext (Nat.eq_zero_of_dvd_of_lt dx x.isLt))

/-- M31 has ordinary multiplicative cancellation. -/
theorem cancel : FiniteResidue.Cancels modulus := by
  intro x y z nz eq
  have h : x * (y - z) = 0 := by grind
  have sub := (mul_zero h).resolve_left nz
  grind

end HairyCairoSpec.Casm.Packed
