import HairyCairoSpec.Math.Signed
import HairyCairoSpec.Felt

/-! # Signed helper semantics for the five source widths

Inputs are ordinary bounded integers, including the negative endpoint.
Overflow is centered modular reduction in the mathematical signed type.
Range costs are those of the two outcomes of one checked operation.
-/

namespace HairyCairoSpec.Source.SignedOps

open Math.Signed

/-- The signed source widths. -/
inductive Width where
  /-- Eight bits. -/
  | i8
  /-- Sixteen bits. -/
  | i16
  /-- Thirty-two bits. -/
  | i32
  /-- Sixty-four bits. -/
  | i64
  /-- The full range-check width. -/
  | i128
  deriving DecidableEq, Repr

/-- Mathematical bit width. -/
def Width.bits : Width → Nat
  | .i8 => 8
  | .i16 => 16
  | .i32 => 32
  | .i64 => 64
  | .i128 => 128

/-- The range is [-half, half). -/
def Width.half (w : Width) : Nat := 2^(w.bits - 1)

theorem Width.bounds (w : Width) : 0 < w.half ∧ w.half ≤ 2^127 := by
  cases w <;> decide

/-- The cost of either overflow direction is one column. Successful narrow
arithmetic uses two columns. Full-width success uses one. -/
def advance (w : Width) (side : Ordering) : Nat :=
  if w = .i128 ∨ side ≠ .eq then 1 else 2

end HairyCairoSpec.Source.SignedOps
