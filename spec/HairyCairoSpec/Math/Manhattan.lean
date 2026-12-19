/-! # Manhattan distance from checked signed 64-bit coordinates

Negation of the smallest signed coordinate fails. The first coordinate
is examined before the second. Every other absolute value fits in a
signed word and their sum fits in an unsigned word.
-/

namespace HairyCairoSpec.Math.Manhattan

/-- A signed coordinate, stated without a field representation. -/
abbrev Coordinate (x : Int) := -(2^63) ≤ x ∧ x < 2^63

/-- Number of range checks and the unsigned distance, absent only on panic. -/
def answer (x y : Int) : Nat × Option Nat :=
  if x = -(2^63) then (1,none)
  else if y = -(2^63) then (3,none)
  else (5,some (x.natAbs + y.natAbs))

theorem magnitude_bound {x : Int} (hx : Coordinate x) (ok : x ≠ -(2^63)) :
    x.natAbs < 2^63 := by omega

theorem distance_bound {x y : Int} (hx : Coordinate x) (hy : Coordinate y)
    (a : x ≠ -(2^63)) (b : y ≠ -(2^63)) : x.natAbs + y.natAbs ≤ 2^64 - 2 := by
  have := magnitude_bound hx a
  have := magnitude_bound hy b
  omega

theorem success_iff (x y : Int) (n z : Nat) :
    answer x y = (n,some z) ↔ x ≠ -(2^63) ∧ y ≠ -(2^63) ∧ n = 5 ∧ z = x.natAbs + y.natAbs := by
  unfold answer
  split <;> simp_all
  split <;> simp_all [eq_comm]

theorem panic_iff (x y : Int) (n : Nat) :
    answer x y = (n,none) ↔
      (x = -(2^63) ∧ n = 1) ∨ (x ≠ -(2^63) ∧ y = -(2^63) ∧ n = 3) := by
  unfold answer
  split <;> simp_all [eq_comm]
  split <;> simp_all

end HairyCairoSpec.Math.Manhattan
