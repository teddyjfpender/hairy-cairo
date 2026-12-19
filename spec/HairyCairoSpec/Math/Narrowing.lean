/-! # Unsigned interval tests

Membership in the half-open target interval determines the branch.
One ordinary integer inequality determines the range-check word for
a narrowing between machine integers. Neither definition takes a hint.
-/

namespace HairyCairoSpec.Math.Narrowing

/-- Rule for strict unsigned machine-integer narrowing. -/
def version := "hc-math/downcast/v1"

/-- The source and target sizes are cardinalities. -/
abbrev Legal (src dst : Nat) := 0 < dst ∧ dst < src ∧ src ≤ 2^128

/-- The successful branch preserves the operand and the other branch drops it. -/
def branch (dst x : Nat) : Nat := if x < dst then 0 else 1

/-- Exact integer in the one range-check cell. -/
def word (dst x : Nat) : Nat :=
  if x < dst then x + (2^128 - dst) else x - dst

theorem both {src dst : Nat} (h : Legal src dst) :
    0 < src ∧ branch dst 0 = 0 ∧ dst < src ∧ branch dst dst = 1 := by
  unfold Legal at h
  simp [branch, h.1, h.2.1, Nat.lt_trans h.1 h.2.1]

theorem fits {src dst x : Nat} (h : Legal src dst) (inside : x < src) :
    word dst x < 2^128 := by
  unfold Legal at h
  unfold word
  split <;> omega

/-- An arbitrary witness in range forces both the comparison and the
unique integer. The equations use ordinary addition without reduction. -/
theorem forced {src dst x b y : Nat} (h : Legal src dst) (inside : x < src)
    (range : y < 2^128)
    (equations : (b = 0 ∧ y = x + (2^128 - dst)) ∨ (b = 1 ∧ x = y + dst)) :
    b = branch dst x ∧ y = word dst x := by
  unfold Legal at h
  unfold branch word
  split <;> omega

end HairyCairoSpec.Math.Narrowing
