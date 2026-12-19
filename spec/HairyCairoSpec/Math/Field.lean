/-! Arithmetic of canonical Cairo field representatives in the natural numbers. -/

namespace HairyCairoSpec.Math.Field

/-- Version of the field arithmetic specification. -/
def version := "hc-math/felt252/v1"

/-- The mathematical modulus, independent of the VM representation. -/
def modulus : Nat := 2^251 + 17 * 2^192 + 1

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

end HairyCairoSpec.Math.Field
