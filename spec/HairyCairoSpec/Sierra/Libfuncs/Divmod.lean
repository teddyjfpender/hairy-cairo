import HairyCairoSpec.Sierra.Libfunc

/-! # Unsigned division with remainder

Upstream: `cairo-lang-sierra-2.19.6/src/extensions/modules/int/unsigned.rs` (`UintDivmod`):
`uN_safe_divmod(rc, a, b: NonZero<uN>) -> (rc', a / b, a % b)`. The divisor is non-zero by its
type. The lowering for `N ≤ 64` consumes three range-check cells: `rc' = rc + 3`.
-/

namespace HairyCairoSpec.Sierra

/-- `uN_safe_divmod` with `limit = 2^N`. -/
def uintSafeDivmod (limit : Nat) : LibfuncSem where
  branches := 1
  pre ins := ∃ rc a b, ins = [[rc], [a], [b]] ∧ a.val < limit ∧ b.val < limit ∧ 0 < b.val
  rel br ins outs := br = 0 ∧ ∃ rc a b q r, ins = [[rc], [a], [b]] ∧ outs = [[rc + 3], [q], [r]] ∧
    q.val = a.val / b.val ∧ r.val = a.val % b.val

theorem uintSafeDivmod_det (limit : Nat) : (uintSafeDivmod limit).Deterministic := by
  rintro ins b b' outs outs' - ⟨rfl, rc, x, y, q, r, rfl, rfl, hq, hr⟩
    ⟨rfl, rc', x', y', q', r', h', rfl, hq', hr'⟩
  simp only [List.cons.injEq, and_true] at h'
  obtain ⟨rfl, rfl, rfl⟩ := h'
  have e1 : q = q' := Fin.ext (by rw [hq, hq'])
  have e2 : r = r' := Fin.ext (by rw [hr, hr'])
  subst e1; subst e2; exact ⟨rfl, rfl⟩

end HairyCairoSpec.Sierra
