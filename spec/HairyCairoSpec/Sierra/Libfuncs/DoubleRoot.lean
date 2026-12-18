import HairyCairoSpec.Sierra.Libfuncs.Sqrt

/-! # Exact floor square root of a pair of unsigned 128-bit limbs -/

namespace HairyCairoSpec.Sierra

/-- Little-endian representation of one unsigned 256-bit integer. -/
def wideValue (lo hi : Felt) := lo.val + hi.val * 2 ^ 128

/-- The assertion characterizes the returned integer uniquely, including the
top input 2^256 - 1. It places no conditions on the auxiliary hint cells. -/
def doubleRoot : LibfuncSem where
  branches := 1
  pre vs := ∃ rc lo hi, vs = [[rc], [lo, hi]] ∧ lo.val < 2 ^ 128 ∧ hi.val < 2 ^ 128
  rel br vs ws := br = 0 ∧ ∃ rc lo hi root,
    vs = [[rc], [lo, hi]] ∧ ws = [[rc + Felt.ofNat' 7], [root]] ∧
    root.val < 2 ^ 128 ∧ FloorRoot (wideValue lo hi) root.val

theorem doubleRoot_det : doubleRoot.Deterministic := by
  rintro vs b b' ws ws' - ⟨rfl, rc, lo, hi, r, rfl, rfl, -, hr⟩
    ⟨rfl, rc', lo', hi', s, he, rfl, -, hs⟩
  simp only [List.cons.injEq, and_true] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  have eq : r = s := Fin.ext (hr.unique hs)
  subst s
  exact ⟨rfl, rfl⟩

end HairyCairoSpec.Sierra
