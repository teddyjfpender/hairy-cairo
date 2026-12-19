/-! # Area on a square, rectangle, or empty shape

All dimensions are 32-bit unsigned integers. The independent calculation
uses natural numbers, with one narrowing check for each product.
-/

namespace HairyCairoSpec.Math.Area

/-- One unsigned side. -/
abbrev Side := Fin (2^32)

/-- The three disjoint source values, before any selector or padding. -/
inductive Shape where
  /-- Equal sides. -/
  | square (side : Side)
  /-- Ordered pair of sides. -/
  | rect (width height : Side)
  /-- No sides. -/
  | empty

/-- Exact unbounded area. -/
def measure : Shape → Nat
  | .square x => x.val * x.val
  | .rect x y => x.val * y.val
  | .empty => 0

/-- Number of range checks needed. -/
def checks : Shape → Nat
  | .empty => 0
  | _ => 1

/-- Overflow is the only way the unsigned answer can be absent. -/
def answer (s : Shape) := if measure s < 2^32 then some (measure s) else none

theorem product_bound (x y : Side) : x.val * y.val < 2^64 :=
  show x.val * y.val < 2^32 * 2^32 from Nat.mul_lt_mul_of_lt_of_lt x.isLt y.isLt

theorem success_iff {s : Shape} {n : Nat} :
    answer s = some n ↔ measure s < 2^32 ∧ n = measure s := by
  unfold answer
  split <;> simp_all [eq_comm] <;> omega

theorem overflow_iff {s : Shape} : answer s = none ↔ 2^32 ≤ measure s ∧ checks s = 1 := by
  unfold answer
  split
  · simp_all
    omega
  · cases s <;> simp_all [checks,measure]

end HairyCairoSpec.Math.Area
