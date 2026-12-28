import HairyCairoSpec.Felt

/-! # Numbers as field elements

`Felt.ofNat'` and `Felt.ofInt` keep sums and products, and give back an element from its value. The proofs about
pointers, range checks and limbs all calculate with numbers and return to the field by these laws. -/

namespace HairyCairoSpec.Felt

theorem ofNat'_add (a b : Nat) : ofNat' (a + b) = ofNat' a + ofNat' b := by
  apply Fin.ext
  rw [val_ofNat', val_add, val_ofNat', val_ofNat', ← Nat.add_mod]

theorem ofNat'_mul (a b : Nat) : ofNat' (a * b) = ofNat' a * ofNat' b := by
  apply Fin.ext
  rw [val_ofNat', val_mul, val_ofNat', val_ofNat', ← Nat.mul_mod]

/-- A field element is the embedding of its value. -/
theorem ofNat'_val (a : Felt) : ofNat' a.val = a :=
  Fin.ext (Nat.mod_eq_of_lt a.isLt)

theorem mul_ofNat' (a : Felt) (n : Nat) : a * ofNat' n = ofNat' (a.val * n) := by
  rw [ofNat'_mul, ofNat'_val]

theorem add_ofNat'_zero (a : Felt) : a + ofNat' 0 = a := by
  rw [show ofNat' 0 = 0 by decide]; simp

theorem add_sub_right (a b : Felt) : a + b - b = a := by
  apply Fin.ext
  have := a.isLt; have := b.isLt
  simp only [val_add, val_sub, PRIME_eq] at *
  omega

theorem add_sub_left (a b : Felt) : a + b - a = b := by
  rw [show a + b = b + a from Fin.ext (by rw [val_add, val_add, Nat.add_comm]), add_sub_right]

/-- Two offsets of a pointer add up. -/
theorem add_offset (a : Felt) (m n : Nat) : a + ofNat' m + ofNat' n = a + ofNat' (m + n) := by
  rw [add_assoc', ofNat'_add]

/-- The distance of an offset pointer, also across the end of the field. -/
theorem add_distance (a : Felt) {n : Nat} (small : n < PRIME) : (a + ofNat' n - a).val = n := by
  rw [add_sub_left, val_ofNat', Nat.mod_eq_of_lt small]

/-! ## Integers -/

/-- The canonical integer, as a remainder. -/
theorem val_int (z : Int) : ((ofInt z).val : Int) = z % PRIME := by
  rw [val_ofInt, Int.toNat_of_nonneg (Int.emod_nonneg _ (by rw [PRIME_eq]; decide))]

/-- A field element is the embedding of its canonical integer. -/
theorem ofInt_val (a : Felt) : ofInt a.val = a := by
  rw [ofInt_natCast, ofNat'_val]

theorem ofInt_add (x y : Int) : ofInt (x + y) = ofInt x + ofInt y := by
  apply Fin.ext
  apply Int.natCast_inj.mp
  rw [val_int, val_add, Int.natCast_emod, Int.natCast_add, val_int, val_int, Int.add_emod]

theorem ofInt_mul (x y : Int) : ofInt (x * y) = ofInt x * ofInt y := by
  apply Fin.ext
  apply Int.natCast_inj.mp
  rw [val_int, val_mul, Int.natCast_emod, Int.natCast_mul, val_int, val_int, Int.mul_emod]

theorem ofInt_sub (x y : Int) : ofInt (x - y) = ofInt x - ofInt y := by
  rw [← add_sub_right (ofInt (x - y)) (ofInt y), ← ofInt_add, Int.sub_add_cancel]

end HairyCairoSpec.Felt
