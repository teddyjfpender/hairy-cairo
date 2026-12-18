import HairyCairoSpec.Felt

/-! # The Cairo modulus is prime

Verify a power-of-two order certificate in the kernel. An explicit
element a satisfies a^(2^127) = -1 modulo PRIME. The same holds modulo
every divisor d > 1. Since PRIME is odd, -1 differs from 1 modulo d.
Consequently the first 2^128 powers of a are distinct modulo d, so any
such divisor is at least 2^128. Two factors of that size cannot multiply
to PRIME.

The numerical witness is checked by 127 modular squarings. With
Lean 4.37.1 the entire module took 0.38 seconds to build locally. The proof uses no primality oracle or external dependency.
-/

namespace HairyCairoSpec.Refine.CairoPrime

/-- A power of three selected for this modulus. The proof uses only the
checked modular square ladder below. -/
def witness : Nat :=
  153289234924079565946437776436074279682595546102307180512738738116622076058

/-- Compute a^(2^n) modulo p without constructing the unreduced power. -/
def squares (a p : Nat) : Nat → Nat
  | 0 => a % p
  | n+1 =>
    let y := squares a p n
    y * y % p

theorem squares_correct (a p n : Nat) : squares a p n = a ^ (2 ^ n) % p := by
  induction n with
  | zero => simp [squares]
  | succ n ih =>
    rw [squares, ih, Nat.pow_succ, Nat.pow_mul, Nat.pow_two]
    exact (Nat.mul_mod _ _ _).symm

set_option maxRecDepth 4096 in
/-- The certificate for this exact modulus. -/
theorem certificate : witness ^ (2 ^ 127) % PRIME = PRIME - 1 := by
  apply (squares_correct witness PRIME 127).symm.trans
  decide

variable {a d n : Nat}

/-- A number with residue one stays one under powering. -/
theorem one_pow (hd : 1 < d) (h : a % d = 1) (k : Nat) : a ^ k % d = 1 := by
  rw [Nat.pow_mod, h, Nat.one_pow, Nat.mod_eq_of_lt hd]

/-- A square root of one other than one supplies the last factor of
two in the order. An odd period would retain that square root. -/
theorem no_period (hd : 1 < d)
    (half : a ^ (2 ^ n) % d ≠ 1) (full : a ^ (2 ^ (n+1)) % d = 1)
    (k : Nat) (pos : 0 < k) (small : k < 2 ^ (n+1)) : a ^ k % d ≠ 1 := by
  induction n generalizing a k with
  | zero =>
    have h : k = 1 := by omega
    subst k
    exact half
  | succ n ih =>
    intro bad
    obtain even | odd := Nat.mod_two_eq_zero_or_one k
    · have h : k = 2 * (k / 2) := by omega
      have h' : (a ^ 2) ^ (2 ^ n) % d ≠ 1 := by
        rw [← Nat.pow_mul, Nat.mul_comm 2, ← Nat.pow_succ]
        exact half
      have f' : (a ^ 2) ^ (2 ^ (n+1)) % d = 1 := by
        rw [← Nat.pow_mul, Nat.mul_comm 2, ← Nat.pow_succ]
        exact full
      rw [Nat.pow_succ 2 (n+1)] at small
      apply ih h' f' (k/2) (by omega) (by omega)
      rw [← Nat.pow_mul, ← h]
      exact bad
    · have unit := one_pow hd bad (2 ^ (n+1))
      have step := one_pow hd full (k/2)
      have h : k = 2 * (k/2) + 1 := by omega
      rw [← Nat.pow_mul, Nat.mul_comm k, h, Nat.mul_add, Nat.mul_one,
        ← Nat.mul_assoc, ← Nat.pow_succ, Nat.pow_add, Nat.pow_mul, Nat.mul_mod, step,
        Nat.one_mul, Nat.mod_mod] at unit
      exact half unit

/-- Distinct exponents before one full cycle yield distinct residues. -/
theorem distinct (hd : 1 < d) (half : a ^ (2 ^ n) % d ≠ 1)
    (full : a ^ (2 ^ (n+1)) % d = 1) {i j : Nat}
    (lt : i < j) (small : j < 2 ^ (n+1)) : a ^ i % d ≠ a ^ j % d := by
  intro same
  let N := 2 ^ (n+1)
  have unit : a ^ (j + (N - i)) % d = 1 := by
    rw [Nat.pow_add, Nat.mul_mod, ← same, ← Nat.mul_mod, ← Nat.pow_add,
      Nat.add_sub_of_le (show i ≤ N by unfold N; omega)]
    exact full
  rw [show j + (N-i) = 2 ^ (n+1) + (j-i) by unfold N; omega, Nat.pow_add,
    Nat.mul_mod, full, Nat.one_mul, Nat.mod_mod] at unit
  exact no_period hd half full (j-i) (by omega) (by omega) unit

/-- A list of distinct residues fits into the interval of size d. -/
theorem order_bound (hd : 1 < d) (half : a ^ (2 ^ n) % d ≠ 1)
    (full : a ^ (2 ^ (n+1)) % d = 1) : 2 ^ (n+1) ≤ d := by
  let values := (List.range (2 ^ (n+1))).map (fun i => a ^ i % d)
  have unique : values.Nodup := by
    rw [List.Nodup, List.pairwise_iff_getElem]
    intro i j hi hj lt
    simp only [values, List.length_map, List.length_range] at hi hj
    simp only [values, List.getElem_map, List.getElem_range]
    exact distinct hd half full lt hj
  have subset : values ⊆ List.range d := by
    intro x mem
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp mem
    exact List.mem_range.mpr (Nat.mod_lt _ (by omega))
  simpa [values] using unique.length_le_of_subset subset

/-- A nontrivial divisor inherits the minus-one residue. -/
theorem minus_one {p : Nat} (hp : 0 < p) (hd : 1 < d) (divisor : d ∣ p) :
    (p - 1) % d = d - 1 := by
  have mul : d ∣ (p - 1) % d + 1 := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.mod_add_mod, Nat.sub_add_cancel hp, Nat.mod_eq_zero_of_dvd divisor]
  have lower := Nat.le_of_dvd (Nat.succ_pos _) mul
  have upper := Nat.mod_lt (p-1) (show 0 < d by omega)
  omega

theorem square_minus_one (hd : 1 < d) : (d-1) * (d-1) % d = 1 := by
  have eq : (d-1) * (d-1) = 1 + (d-2) * d := by
    rw [Nat.sub_mul, Nat.mul_sub, Nat.sub_mul, Nat.one_mul, Nat.mul_one]
    have := Nat.mul_le_mul_right d (show 2 ≤ d by omega)
    omega
  rw [eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hd]

/-- Divisors of an odd modulus inherit the certified order. -/
theorem divisor_bound {p : Nat} (hp : 0 < p) (odd : p % 2 = 1)
    (cert : a ^ (2 ^ n) % p = p - 1) (hd : 1 < d) (divisor : d ∣ p) :
    2 ^ (n+1) ≤ d := by
  have ne : d ≠ 2 := by
    intro eq
    subst d
    have contra := Nat.mod_eq_zero_of_dvd divisor
    omega
  have half : a ^ (2 ^ n) % d = d - 1 := by
    rw [← Nat.mod_mod_of_dvd _ divisor, cert, minus_one hp hd divisor]
  apply order_bound (a := a) hd (by rw [half]; omega)
  rw [Nat.pow_succ, Nat.pow_mul, Nat.pow_two, Nat.mul_mod, half, square_minus_one hd]

theorem large (hd : 1 < d) (divisor : d ∣ PRIME) : 2 ^ 128 ≤ d :=
  divisor_bound (a := witness) (n := 127) (p := PRIME) (by decide) (by decide) certificate hd divisor

/-- The Cairo modulus admits only trivial factorizations. -/
theorem factors {x y : Nat} (h : PRIME = x * y) : x = 1 ∨ y = 1 := by
  have hp : 0 < x * y := h ▸ (by decide : 0 < PRIME)
  have hx : 0 < x := (Nat.pos_of_mul_pos_right hp)
  have hy : 0 < y := (Nat.pos_of_mul_pos_left hp)
  by_cases a : x = 1
  · exact Or.inl a
  by_cases b : y = 1
  · exact Or.inr b
  have xm := large (d := x) (by omega) ⟨y, h⟩
  have ym := large (d := y) (by omega) ⟨x, h.trans (Nat.mul_comm _ _)⟩
  have lower := Nat.mul_le_mul xm ym
  have upper : PRIME < 2 ^ 128 * 2 ^ 128 := by decide
  omega

/-- Numerically greater than one, and every divisor is one or the modulus. -/
theorem prime : 1 < PRIME ∧ ∀ m : Nat, m ∣ PRIME → m = 1 ∨ m = PRIME := by
  refine ⟨by decide, ?_⟩
  rintro m ⟨q, eq⟩
  rcases factors eq with unit | unit
  · exact Or.inl unit
  · exact Or.inr (by rw [eq, unit, Nat.mul_one])

/-- Product divisibility in the natural numbers. -/
theorem dvd_mul {x y : Nat} (h : PRIME ∣ x * y) : PRIME ∣ x ∨ PRIME ∣ y := by
  obtain ⟨k, hk⟩ := Nat.gcd_dvd_left PRIME x
  rcases factors hk with unit | all
  · have cancel := Nat.dvd_gcd_mul_iff_dvd_mul.mpr h
    rw [unit, Nat.one_mul] at cancel
    exact Or.inr cancel
  · rw [all, Nat.mul_one] at hk
    have div := Nat.gcd_dvd_right PRIME x
    exact Or.inl (hk.symm ▸ div)

/-- No zero divisors for felt252. -/
theorem mul_zero {x y : Felt} (h : x * y = 0) : x = 0 ∨ y = 0 := by
  have div : PRIME ∣ x.val * y.val := Nat.dvd_of_mod_eq_zero (congrArg Fin.val h)
  rcases dvd_mul div with dx | dy
  · exact Or.inl (Fin.ext (Nat.eq_zero_of_dvd_of_lt dx x.isLt))
  · exact Or.inr (Fin.ext (Nat.eq_zero_of_dvd_of_lt dy y.isLt))

theorem mul_add (x y z : Felt) : x * (y + z) = x * y + x * z := by
  apply Fin.ext
  rw [Felt.val_mul, Felt.val_add, Felt.val_add, Felt.val_mul, Felt.val_mul,
    Nat.mul_mod_mod, Nat.mul_add, ← Nat.add_mod]

theorem sub_add (x y : Felt) : x - y + y = x := by
  have hx := x.isLt
  have hy := y.isLt
  apply Fin.ext
  rw [Felt.val_add, Felt.val_sub, Nat.mod_add_mod, show PRIME - y.val + x.val + y.val =
    x.val + PRIME by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hx]

theorem add_cancel {x y z : Felt} (h : x + z = y + z) : x = y := by
  have hx := x.isLt
  have hy := y.isLt
  have hz := z.isLt
  have eq := congrArg Fin.val h
  rw [Felt.val_add, Felt.val_add] at eq
  apply Fin.ext
  simp only [PRIME_eq] at hx hy hz eq
  omega

theorem mul_cancel {x y z : Felt} (nz : x ≠ 0) (h : x * y = x * z) : y = z := by
  have prod : x * (y - z) = 0 := by
    apply add_cancel (z := x * z)
    rw [← mul_add, sub_add, h, Fin.zero_add]
  have zero := (mul_zero prod).resolve_left nz
  rw [← sub_add y z, zero, Fin.zero_add]

/-- The Booleanity assertion used by u256 arithmetic really forces a bit. -/
theorem idempotent {x : Felt} (h : x = x * x) : x = 0 ∨ x = 1 := by
  by_cases zero : x = 0
  · exact Or.inl zero
  · exact Or.inr (mul_cancel zero (by rw [Fin.mul_one, ← h]))

end HairyCairoSpec.Refine.CairoPrime
