import HairyCairoSpec.Felt

/-! # Numbers as field elements

`Felt.ofNat'` keeps sums and products, and gives back an element from its value. The proofs about pointers,
range checks and limbs all calculate with numbers and return to the field by these laws. -/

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

end HairyCairoSpec.Felt
