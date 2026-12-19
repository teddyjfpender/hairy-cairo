import HairyCairoSpec.Sierra.Libfunc

/-! # Unsigned division with remainder

Upstream: `cairo-lang-sierra-2.19.6/src/extensions/modules/int/unsigned.rs` (`UintDivmod`):
`uN_safe_divmod(rc, a, b: NonZero<uN>) -> (rc', a / b, a % b)`. The divisor is non-zero by its
type. The lowering for `N ≤ 64` consumes three range-check cells: `rc' = rc + 3`.
-/

namespace HairyCairoSpec.Sierra

/-- Division with separate exclusive bounds on dividend and divisor. -/
def rangedDivmod (dividend divisor : Nat) : LibfuncSem where
  branches := 1
  pre ins := ∃ rc a b, ins = [[rc], [a], [b]] ∧ a.val < dividend ∧ b.val < divisor ∧ 0 < b.val
  rel br ins outs := br = 0 ∧ ∃ rc a b q r, ins = [[rc], [a], [b]] ∧ outs = [[rc + 3], [q], [r]] ∧
    q.val = a.val / b.val ∧ r.val = a.val % b.val

theorem rangedDivmod_det (N D : Nat) : (rangedDivmod N D).Deterministic := by
  rintro ins b b' outs outs' - ⟨rfl, rc, x, y, q, r, rfl, rfl, hq, hr⟩
    ⟨rfl, rc', x', y', q', r', h', rfl, hq', hr'⟩
  simp only [List.cons.injEq, and_true] at h'
  obtain ⟨rfl, rfl, rfl⟩ := h'
  have e1 : q = q' := Fin.ext (by rw [hq, hq'])
  have e2 : r = r' := Fin.ext (by rw [hr, hr'])
  subst e1; subst e2; exact ⟨rfl, rfl⟩

/-- Ordinary unsigned division has the same width on both arguments. -/
def uintSafeDivmod (limit : Nat) : LibfuncSem := rangedDivmod limit limit

theorem uintSafeDivmod_det (limit : Nat) : (uintSafeDivmod limit).Deterministic :=
  rangedDivmod_det limit limit

/-- The precondition reflects the singleton type, with an unchanged relation. -/
def constantDivmod (N d : Nat) : LibfuncSem where
  branches := 1
  pre ins := ∃ rc x y, ins = [[rc], [x], [y]] ∧ x.val < N ∧ y.val = d ∧ 0 < d
  rel := (rangedDivmod N (d+1)).rel

/-- On well-typed inputs every output of this relation is unique. -/
theorem constantDivmod_det (N d : Nat) : (constantDivmod N d).Deterministic := by
  rintro vs b b' outs outs' ⟨rc, x, y, hv, hx, hy, hd⟩
  exact rangedDivmod_det N (d+1) vs b b' outs outs' ⟨rc, x, y, hv, hx, by omega, by omega⟩

/-- 128-bit division needs a fourth range check to bound one of the
quotient and divisor before constraining their product. -/
def fourCheckDivmod (N D : Nat) : LibfuncSem where
  branches := 1
  pre ins := (rangedDivmod N D).pre ins
  rel br vs ws := br = 0 ∧ ∃ p x y q r,
    vs = [[p], [x], [y]] ∧ ws = [[p + Felt.ofNat' 4], [q], [r]] ∧
    q.val = x.val / y.val ∧ r.val = x.val % y.val

theorem fourCheckDivmod_det (N D : Nat) : (fourCheckDivmod N D).Deterministic := by
  rintro vs b b' ws ws' - ⟨rfl, p, x, y, q, r, rfl, rfl, hq, hr⟩
    ⟨rfl, p', x', y', q', r', he, rfl, hq', hr'⟩
  simp only [List.cons.injEq, and_true] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  have e1 : q = q' := Fin.ext (by rw [hq, hq'])
  have e2 : r = r' := Fin.ext (by rw [hr, hr'])
  subst e1
  subst e2
  exact ⟨rfl, rfl⟩

/-- Ordinary 128-bit division is the equal-width specialization. -/
def uint128Divmod : LibfuncSem := fourCheckDivmod (2 ^ 128) (2 ^ 128)

theorem uint128Divmod_det : uint128Divmod.Deterministic := fourCheckDivmod_det _ _

end HairyCairoSpec.Sierra
