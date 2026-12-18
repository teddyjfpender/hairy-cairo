import HairyCairoSpec.Sierra.Libfunc

/-! # Deferred multiplication guarantees

The verification operation enforces the arithmetic. The producing operation
records all four cells in a linear token. These are separate obligations
because upstream uses a single unconstrained WideMul128 hint at production.
-/

namespace HairyCairoSpec.Sierra

/-- Exact unsigned 128-by-128 multiplication and canonical output limbs. -/
def MulOK (a b hi lo : Felt) : Prop :=
  hi.val < 2 ^ 128 ∧ lo.val < 2 ^ 128 ∧ a.val * b.val = hi.val * 2 ^ 128 + lo.val

theorem MulOK.unique {a b hi lo hi' lo' : Felt} (h : MulOK a b hi lo) (h' : MulOK a b hi' lo') :
    hi = hi' ∧ lo = lo' := by
  unfold MulOK at h h'
  exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

/-- A successful verifier proves the exact product of the operands in the
token. Only these operands require prior bounds. In particular no high or
low limb bound is assumed. The precondition is independent of the arbitrary
first value, so a forged product cannot become an ill-typed verifier input. -/
def verifyMul : LibfuncSem where
  branches := 1
  pre vs := ∃ rc a b hi lo, vs = [rc, [a, b, hi, lo]] ∧ a.val < 2 ^ 128 ∧ b.val < 2 ^ 128
  rel br vs ws := br = 0 ∧ ∃ rc a b hi lo,
    vs = [[rc], [a, b, hi, lo]] ∧ ws = [[rc + Felt.ofNat' 9]] ∧ MulOK a b hi lo

/-- The local obligation at the producing instruction, before verification. -/
def mulWitness : LibfuncSem where
  branches := 1
  pre vs := ∃ a b, vs = [[a], [b]] ∧ a.val < 2 ^ 128 ∧ b.val < 2 ^ 128
  rel br vs ws := br = 0 ∧ ∃ a b hi lo, vs = [[a], [b]] ∧
    ws = [[hi], [lo], [a, b, hi, lo]]

/-- The effective relation once the verifier has run. -/
def guaranteedMul : LibfuncSem where
  branches := 1
  pre := mulWitness.pre
  rel br vs ws := br = 0 ∧ ∃ a b hi lo, vs = [[a], [b]] ∧
    ws = [[hi], [lo], [a, b, hi, lo]] ∧ MulOK a b hi lo

theorem guaranteedMul_det : guaranteedMul.Deterministic := by
  rintro vs b b' ws ws' - ⟨rfl, x, y, hi, lo, rfl, rfl, h⟩
    ⟨rfl, x', y', hi', lo', he, rfl, h'⟩
  simp only [List.cons.injEq, and_true] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨rfl, rfl⟩ := h.unique h'
  exact ⟨rfl, rfl⟩

end HairyCairoSpec.Sierra
