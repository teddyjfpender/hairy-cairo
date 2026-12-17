import HairyCairoSpec.Felt

/-! # Sierra value types and their representations

Each Sierra type denotes a set of field-element tuples. Choosing a representation per value
(`felt252`, `bounded_int`, `u8..u128`, `u256` limbs) is what lets the compiler place a range check
only where a value could leave its set. Only the scalar types are defined so far.
-/

namespace HairyCairoSpec.Sierra

/-- Scalar value types. Compound types (structs, enums, arrays) come next. -/
inductive ValueType where
  /-- A field element. -/
  | felt252
  /-- An unsigned integer of the given bit width (8, 16, 32, 64, 128). -/
  | uint (bits : Nat)
  /-- An integer in `[lo, hi]`, represented as a field element. -/
  | boundedInt (lo hi : Int)
  /-- `u256` as two `u128` limbs `(low, high)`. -/
  | u256
  deriving Repr, DecidableEq

/-- Number of field elements in the representation. -/
def ValueType.cells : ValueType → Nat
  | .u256 => 2
  | _ => 1

/-- The signed integer a field element stands for, choosing the representative in
`(-P/2, P/2]`. -/
def signedValue (x : Felt) : Int :=
  if x.val ≤ PRIME / 2 then x.val else (x.val : Int) - PRIME

/-- `Denotes t xs` holds when the cells `xs` are a valid representation of a `t` value. -/
def Denotes : ValueType → List Felt → Prop
  | .felt252, [_] => True
  | .uint bits, [x] => x.val < 2 ^ bits
  | .boundedInt lo hi, [x] => lo ≤ signedValue x ∧ signedValue x ≤ hi
  | .u256, [low, high] => low.val < 2 ^ 128 ∧ high.val < 2 ^ 128
  | _, _ => False

end HairyCairoSpec.Sierra
