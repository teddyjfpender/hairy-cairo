import HairyCairoSpec.Casm.Packed

/-! # Executable inverses in the M31 extension tower

The proofs in Refine/Tower.lean show that every nonzero divisor has
the stated inverse. Division by zero is excluded by Sierra typing.
-/

namespace HairyCairoSpec.Casm.Packed

/-- Exponentiation to 2^k - 1 by k squarings. -/
def ladder (x : M) : Nat → M
  | 0 => 1
  | k+1 => ladder x k * ladder x k * x

/-- Inversion in M31 using the exponent 2^31 - 3. -/
def reciprocal (x : M) : M :=
  let y := ladder x 29
  let z := y * y
  z * z * x

/-- Norm in the first extension. -/
def C.norm (x : C) : M := x.a*x.a + x.b*x.b

/-- Inversion using the conjugate and the reciprocal of the norm. -/
def C.inv (x : C) : C := ⟨x.a * reciprocal x.norm, (0-x.b) * reciprocal x.norm⟩

/-- Norm in the second extension, a CM31 element. -/
def Q.norm (a : Q) : C := (a.x.mul a.x).sub (a.y.mul a.y).twist

/-- Inversion in QM31. -/
def Q.inv (a : Q) : Q :=
  let k := a.norm.inv
  ⟨k.mul a.x, (⟨0, 0⟩ : C).sub (k.mul a.y)⟩

end HairyCairoSpec.Casm.Packed
