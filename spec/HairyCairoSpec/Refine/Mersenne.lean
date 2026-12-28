import HairyCairoSpec.Casm.Packed
import HairyCairoSpec.Refine.Fermat
import HairyCairoSpec.Refine.Field

/-! # The Mersenne base field

The primality certificate is a residue of order `151 * 331`, as `CairoPrime` uses one of order `2 ^ 128`.
It keeps this order modulo every divisor above one, so such a divisor is larger than the square
root of the modulus. Fermat's theorem then rules out the two possible obstructions to cancellation
in the quadratic extensions.
-/

namespace HairyCairoSpec.Casm.Packed

open HairyCairoSpec.Refine

/-- `5 ^ ((modulus - 1) / (151 * 331))`. -/
private def witness : Nat := 1590226117

set_option exponentiation.threshold 331 in
private theorem powers : witness ^ 151 % modulus = 1902378714 ∧ witness ^ 331 % modulus = 987968077 ∧
    1902378714 ^ 331 % modulus = 1 := by decide

/-- A residue that differs from one by a unit is not one modulo any divisor. -/
private theorem residue {n r d : Nat} (hd : 1 < d) (dvd : d ∣ modulus) (power : witness ^ n % modulus = r)
    (unit : Nat.gcd (r - 1) modulus = 1 ∧ 0 < r) : witness ^ n % d ≠ 1 := by
  intro one
  rw [← Nat.mod_mod_of_dvd _ dvd, power] at one
  have less : d ∣ r - 1 := ⟨r / d, by have := Nat.div_add_mod r d; omega⟩
  have := Nat.le_of_dvd Nat.one_pos (unit.1 ▸ Nat.dvd_gcd less dvd)
  omega

/-- A period is found in two stages, so no large power is computed. -/
private theorem period {a r m n N d : Nat} (hN : m * n = N) (hd : 1 < d) (dvd : d ∣ modulus) (inner : a ^ m % modulus = r)
    (outer : r ^ n % modulus = 1) : a ^ N % d = 1 := by
  rw [← hN, ← Nat.mod_mod_of_dvd _ dvd, Nat.pow_mul, Nat.pow_mod, inner, outer, Nat.mod_eq_of_lt hd]

/-- The proper divisors of the order divide one of its two prime factors. -/
private theorem proper {g : Nat} (dvd : g ∣ 151 * 331) (lt : g < 151 * 331) : g ∣ 151 ∨ g ∣ 331 := by
  have table : ∀ i < 14, ∀ j < 16, 16 * i + j ∣ 151 * 331 → 16 * i + j = 1 ∨ 16 * i + j = 151 := by decide
  have small : ∀ x < 224, x ∣ 151 * 331 → x = 1 ∨ x = 151 := fun x lt => by
    simpa only [Nat.div_add_mod] using table (x / 16) (by omega) (x % 16) (Nat.mod_lt _ (by decide))
  obtain ⟨c, eq⟩ := dvd
  by_cases low : g < 224
  · rcases small g low ⟨c, eq⟩ with rfl | rfl <;> decide
  · have : c < 224 := by
      refine Nat.lt_of_not_le fun high => ?_
      have := Nat.mul_le_mul (Nat.le_of_not_lt low) high
      omega
    rcases small c this ⟨g, by rw [eq, Nat.mul_comm]⟩ with rfl | rfl
    · omega
    · exact .inr ⟨1, by omega⟩

private theorem large {d : Nat} (hd : 1 < d) (dvd : d ∣ modulus) : 151 * 331 ≤ d := by
  obtain ⟨p, q, full⟩ := powers
  generalize order : 151 * 331 = N
  refine CairoPrime.order_bound hd (period order hd dvd p full) fun g part lt one => ?_
  rcases proper (order ▸ part) (order ▸ lt) with ⟨k, eq⟩ | ⟨k, eq⟩
  · exact residue hd dvd p (by decide) (by rw [eq, Nat.pow_mul, CairoPrime.one_pow hd one])
  · exact residue hd dvd q (by decide) (by rw [eq, Nat.pow_mul, CairoPrime.one_pow hd one])

/-- A prime certificate for the 31-bit modulus. -/
theorem factors {a b : Nat} (eq : modulus = a * b) : a = 1 ∨ b = 1 := by
  have pos : 0 < a * b := eq ▸ (by decide : 0 < modulus)
  have ha := Nat.pos_of_mul_pos_right pos
  have hb := Nat.pos_of_mul_pos_left pos
  apply Classical.byContradiction
  intro no
  have big := Nat.mul_le_mul (large (d := a) (by omega) ⟨b, eq⟩)
    (large (d := b) (by omega) ⟨a, eq.trans (Nat.mul_comm ..)⟩)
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
