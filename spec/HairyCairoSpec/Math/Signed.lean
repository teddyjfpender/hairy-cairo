/-! # Signed integer arithmetic, version 1

The input domain is [-h, h). Centered Euclidean reduction determines the
result independently of field encoding, machine instructions and branch IDs.
-/

namespace HairyCairoSpec.Math.Signed

/-- Version of the signed mathematical operations. -/
def version : String := "hc-math/sint/v1"

/-- The half-open interval with exactly 2h consecutive integer values. -/
def InRange (h x : Int) : Prop := -h ≤ x ∧ x < h

/-- Ordinary arithmetic before any reduction. -/
def arithmetic (sub : Bool) (x y : Int) := if sub then x - y else x + y

/-- Report the side of the interval crossed and its centered residue. -/
def overflowing (sub : Bool) (h x y : Int) : Ordering × Int :=
  let z := arithmetic sub x y
  (if z < -h then .lt else if h ≤ z then .gt else .eq, (z + h) % (2*h) - h)

/-- Compare signed operands and return the unsigned residue of their difference. -/
def difference (n : Nat) (x y : Int) : Bool × Int := (decide (x < y), (x - y) % (n : Int))

/-- The full product, with no truncation. -/
def product (x y : Int) : Int := x * y

/-- Successful narrowing preserves the integer exactly. -/
def narrow (h x : Int) : Option Int := if -h ≤ x ∧ x < h then some x else none

variable {h k x y : Int}

theorem overflowing_bounds (sub : Bool) (pos : 0 < h) (x y : Int) :
    InRange h (overflowing sub h x y).2 := by
  let z := arithmetic sub x y
  have := Int.emod_nonneg (z + h) (show 2*h ≠ 0 by omega)
  have := Int.emod_lt_of_pos (z + h) (show 0 < 2*h by omega)
  change InRange h ((z + h) % (2*h) - h)
  unfold InRange
  omega

theorem overflowing_eq (sub : Bool) (hx : InRange h x) (hy : InRange h y) :
    let z := arithmetic sub x y
    overflowing sub h x y =
      if z < -h then (.lt, z + 2*h) else if h ≤ z then (.gt, z - 2*h) else (.eq, z) := by
  let z := arithmetic sub x y
  have span : -(2*h) ≤ z ∧ z < 2*h := by
    unfold InRange at hx hy
    unfold z arithmetic
    split <;> omega
  simp only [overflowing]
  split
  · rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
    exact Prod.ext rfl (by simp only; omega)
  · split
    · rw [← Int.sub_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
      exact Prod.ext rfl (by simp only; omega)
    · rw [Int.emod_eq_of_lt (by omega) (by omega), Int.add_sub_cancel]

theorem difference_bounds {n : Nat} (pos : 0 < n) (x y : Int) :
    0 ≤ (difference n x y).2 ∧ (difference n x y).2 < n :=
  ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩

theorem difference_eq {n : Nat} (twice : (n : Int) = 2*h) (hx : InRange h x) (hy : InRange h y) :
    difference n x y = if x < y then (true, x - y + n) else (false, x - y) := by
  unfold InRange at hx hy
  by_cases less : x < y
  · simp only [difference, less, decide_true, ite_true]
    rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
  · simp only [difference, less, decide_false, ite_false]
    rw [Int.emod_eq_of_lt (by omega) (by omega)]

theorem product_bounds (size : h * h < k) (hx : InRange h x) (hy : InRange h y) :
    InRange k (product x y) := by
  unfold InRange at *
  have bound : (x * y).natAbs ≤ (h * h).natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_mul]
    exact Nat.mul_le_mul (by omega) (by omega)
  have := Int.mul_nonneg (show 0 ≤ h by omega) (show 0 ≤ h by omega)
  unfold product
  omega

end HairyCairoSpec.Math.Signed
