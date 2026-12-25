
/-!
# The inverse modulo a number

`modInverse` runs the extended Euclidean algorithm of Lean core. Its result is an inverse, there is
only one below the modulus, and without a result there is none.
-/

namespace HairyCairoSpec.Refine.TypedFlow

/-- The inverse of `a` below `n`, when one exists and is positive. -/
def modInverse (a n : Nat) : Option Nat :=
  if 1 < n ∧ Nat.gcd a n = 1 then
    some ((Nat.extendedGcd a n).coeffA % (n : Int)).toNat
  else none

theorem modInverse_some {a n r : Nat} (h : modInverse a n = some r) :
    0 < r ∧ r < n ∧ r * a % n = 1 := by
  unfold modInverse at h
  split at h <;> cases h
  rename_i ok
  obtain ⟨big, coprime⟩ := ok
  have pos : (0 : Int) < n := by omega
  have bez := Nat.extendedGcd_bezout a n
  rw [coprime] at bez
  generalize (Nat.extendedGcd a n).coeffA = c at bez ⊢
  have low := Int.emod_nonneg c (Int.ne_of_gt pos)
  have high := Int.emod_lt_of_pos c pos
  have value : (((c % (n : Int)).toNat * a % n : Nat) : Int) = 1 := by
    rw [Int.natCast_emod, Int.natCast_mul, Int.toNat_of_nonneg low, Int.mul_emod, Int.emod_emod,
      ← Int.mul_emod]
    have : c * a = 1 - n * (Nat.extendedGcd a n).coeffB := by
      have := bez
      rw [Int.mul_comm c]
      omega
    rw [this, Int.sub_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by decide) (by omega)
  have value : (c % (n : Int)).toNat * a % n = 1 := by omega
  refine ⟨Nat.pos_of_ne_zero fun zero => ?_, by omega, value⟩
  rw [zero, Nat.zero_mul, Nat.zero_mod] at value
  contradiction

theorem modInverse_none {a n : Nat} (pos : 0 < n) (h : modInverse a n = none) :
    n = 1 ∨ ∃ g, 1 < g ∧ g ∣ a ∧ g ∣ n := by
  unfold modInverse at h
  split at h
  · cases h
  rename_i bad
  by_cases one : n = 1
  · exact .inl one
  · refine .inr ⟨Nat.gcd a n, ?_, Nat.gcd_dvd_left a n, Nat.gcd_dvd_right a n⟩
    have := Nat.gcd_pos_of_pos_right a pos
    omega

theorem inverse_unique {a n r s : Nat} (hr : r < n) (hs : s < n) (r1 : r * a % n = 1)
    (s1 : s * a % n = 1) : r = s := by
  have big : 1 < n := by
    rcases Nat.lt_or_ge 1 n with h | h
    · exact h
    · have := Nat.mod_lt (r * a) (by omega : 0 < n)
      omega
  have key : ∀ x, x < n → ∀ y, y * a % n = 1 → x * (y * a) % n = x := fun x hx y hy => by
    rw [Nat.mul_mod, hy, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hx]
  have a1 := key r hr s s1
  have a2 := key s hs r r1
  have swap : r * (s * a) = s * (r * a) := Nat.mul_left_comm r s a
  rw [swap] at a1
  exact a1.symm.trans a2

/-- Every number with an inverse gets that inverse. -/
theorem modInverse_unique {a n r : Nat} (hr : r < n) (r1 : r * a % n = 1) :
    modInverse a n = some r := by
  have pos : 0 < n := by omega
  cases e : modInverse a n with
  | some s =>
    obtain ⟨_, small, s1⟩ := modInverse_some e
    rw [inverse_unique small hr s1 r1]
  | none =>
    rcases modInverse_none pos e with one | ⟨g, big, ga, gn⟩
    · rw [one, Nat.mod_one] at r1; cases r1
    · have div : g ∣ r * a % n := (Nat.dvd_mod_iff gn).mpr (Nat.dvd_trans ga (Nat.dvd_mul_left _ _))
      rw [r1] at div
      have := Nat.eq_one_of_dvd_one div
      omega

/-- A common divisor excludes an inverse. -/
theorem modInverse_divisor {a n g : Nat} (big : 1 < g) (ga : g ∣ a) (gn : g ∣ n) :
    modInverse a n = none := by
  cases e : modInverse a n with
  | none => rfl
  | some s =>
    have s1 := (modInverse_some e).2.2
    have div : g ∣ s * a % n := (Nat.dvd_mod_iff gn).mpr (Nat.dvd_trans ga (Nat.dvd_mul_left _ _))
    rw [s1] at div
    have := Nat.eq_one_of_dvd_one div
    omega

/-- Nothing has an inverse modulo one. -/
theorem modInverse_one (a : Nat) : modInverse a 1 = none := by simp [modInverse]

end HairyCairoSpec.Refine.TypedFlow
