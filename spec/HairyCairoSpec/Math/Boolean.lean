/-! # The five Boolean operations on canonical natural tags

Each row of the truth table takes one or two tags and yields a single
natural. Conversion to a field representative preserves the tag.
-/

namespace HairyCairoSpec.Math.Boolean

/-- Version of this truth table and its input encoding. -/
def version := "hc-math/bool/v1"

/-- The operation determines the arity and the codomain. -/
inductive Op where
  /-- Both operands are true. -/
  | conj
  /-- At least one operand is true. -/
  | disj
  /-- Exactly one operand is true. -/
  | xor
  /-- The operand is false. -/
  | negate
  /-- Include a tag in the field. -/
  | toField
  deriving Repr, DecidableEq

/-- Arguments occupy separate cells. Unary operations have no second input. -/
def operands (k : Op) (x y : Bool) : List Nat := match k with
  | .conj | .disj | .xor => [x.toNat, y.toNat]
  | .negate | .toField => [x.toNat]

/-- Natural output tag, specified by the truth conditions. -/
def value (k : Op) (x y : Bool) : Nat := match k with
  | .conj => if x then y.toNat else 0
  | .disj => if x then 1 else y.toNat
  | .xor => if x = y then 0 else 1
  | .negate => if x then 0 else 1
  | .toField => x.toNat

theorem bounded (k : Op) (x y : Bool) : value k x y < 2 := by
  cases k <;> cases x <;> cases y <;> decide

end HairyCairoSpec.Math.Boolean
