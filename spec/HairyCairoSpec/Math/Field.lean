/-! # Field arithmetic on natural numbers

Arithmetic of canonical Cairo field representatives in the natural numbers.
-/

namespace HairyCairoSpec.Math.Field

/-- Version of the field arithmetic specification. -/
def version := "hc-math/felt252/v1"

/-- The mathematical modulus, independent of the VM representation. -/
def modulus : Nat := 2^251 + 17 * 2^192 + 1

/-- Sierra immediate operands are signed integers of unbounded magnitude.
Euclidean remainder keeps the representative canonical even for negative operands. -/
def literal (k : Int) : Nat := (k % (modulus : Int)).toNat

theorem literal_lt (k : Int) : literal k < modulus :=
  (Int.toNat_lt (Int.emod_nonneg k (by decide : (modulus : Int) ≠ 0))).mpr
    (Int.emod_lt_of_pos k (by decide))

theorem literal_zero {k : Int} : literal k = 0 ↔ (modulus : Int) ∣ k := by
  rw [literal, Int.toNat_eq_zero, Int.dvd_iff_emod_eq_zero]
  exact ⟨fun h => Int.le_antisymm h (Int.emod_nonneg k (by decide)), Int.le_of_eq⟩

/-- Total binary operations on field elements. -/
inductive Op where
  /-- Sum. -/
  | add
  /-- Difference. -/
  | sub
  /-- Product. -/
  | mul
  deriving Repr, DecidableEq

/-- For canonical inputs, adding the modulus first makes subtraction exact. -/
def residue (op : Op) (x y : Nat) : Nat :=
  (match op with
   | .add => x + y
   | .sub => x + modulus - y
   | .mul => x * y) % modulus

theorem bounded (op : Op) (x y : Nat) : residue op x y < modulus :=
  Nat.mod_lt _ (by decide : 0 < modulus)

/-- Candidate computed by modular exponentiation. Its domain is enforced by `divide`. -/
def candidate (x y : Nat) := x * Nat.powMod y (modulus - 2) modulus % modulus

/-- Require canonical inputs and a nonzero divisor, including when the numerator is zero. -/
def divide (x y : Nat) : Option Nat :=
  if x < modulus ∧ 0 < y ∧ y < modulus then some (candidate x y) else none

end HairyCairoSpec.Math.Field
