import HairyCairoSpec.Casm.Instruction
import HairyCairoSpec.Felt

/-! # Packed QM31 operations

The VM expects four reduced residues spaced by 36 bits. A single packed
M31 value uses the low coefficient and zeros in the upper positions.
The quadratic tower has i² = -1 and u² = 2 + i.
-/

namespace HairyCairoSpec.Casm.Packed

/-- The Mersenne modulus. -/
def modulus : Nat := 2147483647

instance : NeZero modulus := ⟨by decide⟩

/-- A reduced M31 coefficient. -/
abbrev M := Fin modulus

/-- A quadratic extension coordinate, represented in the basis 1, i. -/
structure C where
  /-- Constant coefficient. -/
  a : M
  /-- Coefficient of i. -/
  b : M
  deriving DecidableEq, Repr

/-- A QM31 element in the basis 1, i, u, iu. -/
structure Q where
  /-- Constant coordinate. -/
  x : C
  /-- Coefficient of u. -/
  y : C
  deriving DecidableEq, Repr

/-- Componentwise addition. -/
def C.add (x y : C) : C := ⟨x.a + y.a, x.b + y.b⟩

/-- Componentwise subtraction. -/
def C.sub (x y : C) : C := ⟨x.a - y.a, x.b - y.b⟩

/-- Multiplication with i² = -1. -/
def C.mul (x y : C) : C := ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a⟩

/-- Multiplication by 2 + i. -/
def C.twist (x : C) : C := ⟨x.a + x.a - x.b, x.b + x.b + x.a⟩

/-- Addition of reduced extension elements. -/
def Q.add (a b : Q) : Q := ⟨a.x.add b.x, a.y.add b.y⟩

/-- Subtraction of reduced extension elements. -/
def Q.sub (a b : Q) : Q := ⟨a.x.sub b.x, a.y.sub b.y⟩

/-- Multiplication with u² = 2 + i. -/
def Q.mul (a b : Q) : Q :=
  ⟨(a.x.mul b.x).add (a.y.mul b.y).twist, (a.x.mul b.y).add (a.y.mul b.x)⟩

/-- Embedding of a single coefficient. -/
def base (a : M) : Q := ⟨⟨a, 0⟩, ⟨0, 0⟩⟩

/-- Packing four reduced coordinates in little-endian order. -/
def Q.pack (a : Q) : Felt :=
  Felt.ofNat' (a.x.a.val + a.x.b.val * 2 ^ 36 + a.y.a.val * 2 ^ 72 + a.y.b.val * 2 ^ 108)

/-- VM equations. A step requires reduced encodings in both operands. -/
def Holds (op : Res) (x y z : Felt) : Prop :=
  ∃ a b : Q, x = a.pack ∧ y = b.pack ∧
    match op with
    | .add => z = (a.add b).pack
    | .mul => z = (a.mul b).pack
    | _ => False

end HairyCairoSpec.Casm.Packed
