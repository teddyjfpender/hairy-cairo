/-! # The Cairo field

`felt252` values are residues modulo the STARK prime `P = 2^251 + 17 * 2^192 + 1`.

Besides the definitions, this file collects the arithmetic facts the libfunc proofs use: the
value of a sum, difference or immediate as a natural number. Proofs rewrite with these and
finish with `omega` over the literal prime (`PRIME_eq`).
-/

namespace HairyCairoSpec

/-- The STARK prime. -/
def PRIME : Nat := 2 ^ 251 + 17 * 2 ^ 192 + 1

/-- The prime as a literal, so `omega` can use it. -/
theorem PRIME_eq :
    PRIME = 3618502788666131213697322783095070105623107215331596699973092056135872020481 := by
  decide

/-- The prime is above `2^251`, so sums of a few 128-bit values never wrap. -/
theorem two_pow_251_lt_PRIME : 2 ^ 251 < PRIME := by rw [PRIME_eq]; decide

/-- The prime is nonzero, so `Fin PRIME` has `0`, `1` and reduction. -/
instance : NeZero PRIME := ⟨by decide⟩

/-- A field element. `Fin` gives modular `+`, `*` and `-` for free. -/
abbrev Felt := Fin PRIME

namespace Felt

/-- Embeds a natural number by reduction. -/
def ofNat' (n : Nat) : Felt := Fin.ofNat PRIME n

/-- Embeds an integer by reduction (negative values wrap). This is how the VM reads a signed
immediate such as upstream's `-1`. -/
def ofInt (i : Int) : Felt := Fin.ofNat PRIME (i % (PRIME : Int)).toNat

/-- Every value is below the prime. -/
theorem val_lt (x : Felt) : x.val < PRIME := x.isLt

/-- The value of a sum. -/
theorem val_add (a b : Felt) : (a + b).val = (a.val + b.val) % PRIME := Fin.val_add a b

/-- The value of a difference. -/
theorem val_sub (a b : Felt) : (a - b).val = (PRIME - b.val + a.val) % PRIME := by
  rw [Fin.sub_def]

/-- The value of a product. -/
theorem val_mul (a b : Felt) : (a * b).val = (a.val * b.val) % PRIME := Fin.val_mul a b

/-- The value of an embedded natural. -/
theorem val_ofNat' (n : Nat) : (ofNat' n).val = n % PRIME := by
  simp [ofNat', Fin.ofNat]

/-- The value of an embedded integer. -/
theorem val_ofInt (i : Int) : (ofInt i).val = (i % (PRIME : Int)).toNat := by
  simp only [ofInt, Fin.ofNat]
  have h0 : 0 ≤ i % (PRIME : Int) := Int.emod_nonneg _ (by rw [PRIME_eq]; decide)
  have h1 : i % (PRIME : Int) < PRIME := Int.emod_lt_of_pos _ (by rw [PRIME_eq]; decide)
  exact Nat.mod_eq_of_lt (by omega)

/-- A non-negative integer immediate below the prime is read back unchanged. -/
theorem val_ofInt_of_nonneg {i : Int} (h0 : 0 ≤ i) (h1 : i < PRIME) :
    (ofInt i).val = i.toNat := by
  rw [val_ofInt, Int.emod_eq_of_lt h0 h1]

/-- A negative integer immediate no smaller than `-P` is read as `P + i`. -/
theorem val_ofInt_of_neg {i : Int} (h0 : i < 0) (h1 : -(PRIME : Int) ≤ i) :
    (ofInt i).val = (PRIME + i).toNat := by
  rw [val_ofInt]; rw [PRIME_eq] at h1 ⊢; omega

/-- `ofNat'` and `ofInt` agree on naturals. -/
theorem ofInt_natCast (n : Nat) : ofInt (n : Int) = ofNat' n := by
  apply Fin.ext; rw [val_ofInt, val_ofNat']; omega


/-- No wrap-around: a sum below the prime is the sum of the values. -/
theorem val_add_of_lt {a b : Felt} (h : a.val + b.val < PRIME) : (a + b).val = a.val + b.val := by
  rw [val_add]; exact Nat.mod_eq_of_lt h

/-- Field addition is associative. -/
theorem add_assoc' (a b c : Felt) : a + b + c = a + (b + c) := by
  apply Fin.ext
  simp only [val_add]
  have := a.isLt; have := b.isLt; have := c.isLt
  simp only [PRIME_eq] at *
  omega

/-- An immediate plus one. -/
theorem ofInt_succ (k : Int) : ofInt (k + 1) = ofInt k + 1 := by
  apply Fin.ext
  rw [val_add, val_ofInt, val_ofInt]
  have : (1 : Felt).val = 1 := by decide
  rw [this]
  simp only [PRIME_eq]
  omega

/-- Binary powering in the residue ring, reducing after every product. -/
private def powBits (a : Felt) (n : Nat) : Nat → Felt
  | 0 => 1
  | k + 1 =>
    let t := powBits a (n / 2) k
    if n % 2 = 0 then t * t else t * t * a

/-- An inverse candidate is used only after checking the inverse equation. No primality or
Fermat hypothesis enters the proof, and zero never has a quotient. -/
def inverse? (b : Felt) : Option Felt :=
  let i := powBits b (PRIME - 2) 252
  if b * i = 1 then some i else none

theorem inverse?_sound {b i : Felt} (h : inverse? b = some i) : b * i = 1 := by
  simp only [inverse?] at h
  generalize powBits b (PRIME - 2) 252 = j at h
  split at h
  · cases h; assumption
  · cases h

private theorem powBits_val (a : Felt) (n k : Nat) (lt : n < 2 ^ k) :
    (powBits a n k).val = a.val ^ n % PRIME := by
  induction k generalizing n with
  | zero =>
    have eq : n = 0 := by omega
    subst n
    rw [Nat.pow_zero]
    rfl
  | succ k ih =>
    rw [Nat.pow_succ] at lt
    have half := ih (n/2) (by omega)
    have square : (powBits a (n/2) k * powBits a (n/2) k).val = a.val ^ (n/2*2) % PRIME := by
      rw [Felt.val_mul, half, ← Nat.mul_mod, Nat.pow_mul, Nat.pow_two]
    rw [powBits]
    split
    · rw [square, show n/2*2 = n by omega]
    · rw [Felt.val_mul, square, Nat.mod_mul_mod, ← Nat.pow_succ,
          show (n/2*2).succ = n by omega]

/-- The executable inversion algorithm succeeds given the Fermat identity.
The Cairo modulus satisfies this identity by Refine.CairoPrime.fermat. -/
theorem inverse?_complete_of_fermat {b : Felt} (h : b.val ^ (PRIME - 1) % PRIME = 1) :
    ∃ i, inverse? b = some i := by
  have eq : b * powBits b (PRIME - 2) 252 = 1 := by
    apply Fin.ext
    rw [val_mul, powBits_val _ _ _ (by decide), Nat.mul_mod_mod, Nat.mul_comm,
        ← Nat.pow_succ, show (PRIME-2).succ = PRIME-1 by decide, h]
    rfl
  exact ⟨powBits b (PRIME - 2) 252, by simp only [inverse?, eq, ite_true]⟩

/-- The partial quotient used by deferred Sierra references. -/
def div? (x b : Felt) : Option Felt := (inverse? b).map (x * ·)

theorem div?_of_product {y b q : Felt} (h : div? (y * b) b = some q) : y = q := by
  obtain ⟨i, hi, hq⟩ := Option.map_eq_some_iff.mp h
  rwa [Fin.mul_assoc, inverse?_sound hi, Fin.mul_one] at hq

-- Evaluation checks supplement the proof, including a non-canonical encoding of zero.
#guard div? 15 3 == some 5
#guard div? 1 0 == none
#guard div? 0 (ofNat' PRIME) == none
#guard div? 6 (ofInt (-3)) == some (ofInt (-2))

end Felt

end HairyCairoSpec
