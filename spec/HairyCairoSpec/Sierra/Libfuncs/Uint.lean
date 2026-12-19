import HairyCairoSpec.Sierra.Libfunc

/-! # Unsigned integer libfuncs

Upstream: `cairo-lang-sierra-2.19.6/src/extensions/modules/int/{unsigned.rs, unsigned128.rs}`.
A `uN` value is one cell `x` with `x.val < 2^N` (`Sierra/Types.lean`); `limit = 2^N`.
`RangeCheck` is one cell, a pointer into the range-check segment.

* `uN_overflowing_add`: `(rc, a, b) -> {fallthrough: (rc', a + b), target: (rc', a + b - limit)}`,
  branch 0 iff `a + b < limit`.
* `uN_overflowing_sub`: `(rc, a, b) -> {fallthrough: (rc', a - b), target: (rc', a - b + limit)}`,
  branch 0 iff `a ≥ b`. This is also how `<` on `uN` is compiled (there is no `u128_lt` generic
  libfunc in 2.19.6; corelib's `lt` calls `overflowing_sub`).
* `uN_eq`: `(a, b) -> {fallthrough: (), target: ()}`, branch 0 iff `a ≠ b`.

Each consumes exactly one range-check cell: `rc' = rc + 1`.
-/

namespace HairyCairoSpec.Sierra

/-- `uN_overflowing_add` with `limit = 2^N`. -/
def uintOverflowingAdd (limit : Nat) : LibfuncSem where
  branches := 2
  pre ins := ∃ rc a b, ins = [[rc], [a], [b]] ∧ a.val < limit ∧ b.val < limit
  rel br ins outs := ∃ rc a b r, ins = [[rc], [a], [b]] ∧ outs = [[rc + 1], [r]] ∧
    ((br = 0 ∧ a.val + b.val < limit ∧ r.val = a.val + b.val) ∨
     (br = 1 ∧ limit ≤ a.val + b.val ∧ r.val = a.val + b.val - limit))

/-- `uN_overflowing_sub` with `limit = 2^N`. -/
def uintOverflowingSub (limit : Nat) : LibfuncSem where
  branches := 2
  pre ins := ∃ rc a b, ins = [[rc], [a], [b]] ∧ a.val < limit ∧ b.val < limit
  rel br ins outs := ∃ rc a b r, ins = [[rc], [a], [b]] ∧ outs = [[rc + 1], [r]] ∧
    ((br = 0 ∧ b.val ≤ a.val ∧ r.val = a.val - b.val) ∨
     (br = 1 ∧ a.val < b.val ∧ r.val = a.val + limit - b.val))

/-- `uN_eq`: branch 0 when different, branch 1 when equal. -/
def uintEq : LibfuncSem where
  branches := 2
  pre ins := ∃ a b, ins = [[a], [b]]
  rel br ins outs := ∃ a b, ins = [[a], [b]] ∧ outs = [] ∧
    ((br = 0 ∧ a ≠ b) ∨ (br = 1 ∧ a = b))

-- Matching input tuples determine the same branch and bounded residue
-- in both relations. No relation is specialized to a particular width.
private theorem wrap_det (sub : Bool) (limit : Nat) :
    (if sub then uintOverflowingSub limit else uintOverflowingAdd limit).Deterministic := by
  cases sub
  all_goals
    rintro _ _ _ _ _ _ ⟨_, _, _, r, rfl, rfl, h⟩ ⟨_, _, _, r', same, rfl, h'⟩
    cases same
    have unique : r = r' := Fin.ext (by omega)
    exact ⟨by omega, by rw [unique]⟩

theorem uintOverflowingAdd_det (limit : Nat) : (uintOverflowingAdd limit).Deterministic :=
  wrap_det false limit

theorem uintOverflowingSub_det (limit : Nat) : (uintOverflowingSub limit).Deterministic :=
  wrap_det true limit

theorem uintEq_det : uintEq.Deterministic := by
  rintro ins b b' outs outs' - ⟨x, y, rfl, rfl, h⟩ ⟨x', y', h', rfl, h''⟩
  simp only [List.cons.injEq, and_true] at h'
  obtain ⟨rfl, rfl⟩ := h'
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rcases h'' with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp_all

end HairyCairoSpec.Sierra
