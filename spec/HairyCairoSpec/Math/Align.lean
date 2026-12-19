/-! # Branch alignment over natural addresses

The layout supplies a nonnegative padding count below 2^32. No value
is produced. Positive alignment consumes two words and one step.
-/

namespace HairyCairoSpec.Math.Align

/-- The version is independent of the larger program's gas schedule. -/
def version := "hc-math/align/v1"

/-- Instruction count, independent of the number of cells reserved. -/
def cost (k : Nat) : Nat := if k = 0 then 0 else 1

/-- Next PC, AP and FP. These are ordinary natural sums without wraparound. -/
def transfer (pc ap fp k : Nat) : Nat × Nat × Nat :=
  (pc + 2 * cost k, ap + k, fp)

theorem join {left right target : Nat} (l : left ≤ target) (r : right ≤ target)
    (pc₁ pc₂ fp : Nat) :
    (transfer pc₁ left fp (target - left)).2 = (target, fp) ∧
    (transfer pc₂ right fp (target - right)).2 = (target, fp) := by
  simp [transfer, Nat.add_sub_of_le l, Nat.add_sub_of_le r]

end HairyCairoSpec.Math.Align
