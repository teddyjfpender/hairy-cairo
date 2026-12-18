import HairyCairoSpec.Sierra.Libfunc

/-! # Integer square roots and bounded guarantees -/

namespace HairyCairoSpec.Sierra

/-- The floor square root is the unique natural r with r² ≤ x < (r+1)². -/
def FloorRoot (x r : Nat) : Prop := r * r ≤ x ∧ x < (r + 1) * (r + 1)

theorem FloorRoot.unique {x r s : Nat} (hr : FloorRoot x r) (hs : FloorRoot x s) : r = s := by
  have small : ¬r + 1 ≤ s := fun h =>
    Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_self_le_mul_self h) hs.1) hr.2
  have big : ¬s + 1 ≤ r := fun h =>
    Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_self_le_mul_self h) hr.1) hs.2
  omega

/-- A square root consumes four range checks for all the unsigned single-cell widths. -/
def uintSqrt : LibfuncSem where
  branches := 1
  pre vs := ∃ rc x, vs = [[rc], [x]] ∧ x.val < 2 ^ 128
  rel br vs ws := br = 0 ∧ ∃ rc x r,
    vs = [[rc], [x]] ∧ ws = [[rc + Felt.ofNat' 4], [r]] ∧ FloorRoot x.val r.val

theorem uintSqrt_det : uintSqrt.Deterministic := by
  rintro vs b b' ws ws' - ⟨rfl, rc, x, r, rfl, rfl, hr⟩ ⟨rfl, rc', x', s, he, rfl, hs⟩
  simp only [List.cons.injEq, and_true] at he
  obtain ⟨rfl, rfl⟩ := he
  have eq : r = s := Fin.ext (hr.unique hs)
  subst s
  exact ⟨rfl, rfl⟩

/-- A bounded-integer guarantee is an obligation, not a premise. The result
relation requires the claimed bound, even if the input was arbitrary. -/
def verifyU32 : LibfuncSem where
  branches := 1
  pre vs := ∃ rc x, vs = [[rc], [x]]
  rel br vs ws := br = 0 ∧ ∃ rc x,
    vs = [[rc], [x]] ∧ ws = [[rc + Felt.ofNat' 2]] ∧ x.val < 2 ^ 32

end HairyCairoSpec.Sierra
