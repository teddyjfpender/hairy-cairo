import HairyCairoSpec.Sierra.Libfunc

/-! # `bounded_int_trim_min`, `bounded_int_trim_max`

Upstream: `cairo-lang-sierra-2.22.0/src/extensions/modules/bounded_int.rs`
(`BoundedIntTrimConcreteLibfunc`): for a value of a type with range `[lo, hi)`, `trim_min` tests
it against `lo` and `trim_max` against `hi - 1` (the *trimmed value* `t`). Branch 0: the value is
`t` (no output); branch 1: it is not, and it is returned (typed with `t` removed from its range).

`bounded_int_add`, `bounded_int_sub` and `bounded_int_mul` are lowered exactly like
`felt252_add`, `felt252_sub` and `felt252_mul` (`build_felt252_op_with_var`) and mean the same
thing on cell values: the integer result is in the output type's range, which upstream checks
fits in a cell, so the field operation computes it. The registry certifies them as
`felt252BinOp`.
-/

namespace HairyCairoSpec.Sierra

/-- `bounded_int_trim_*` with trimmed value `t`. -/
def boundedTrim (t : Int) : LibfuncSem where
  branches := 2
  pre ins := ∃ x, ins = [[x]]
  rel br ins outs := ∃ x, ins = [[x]] ∧
    ((br = 0 ∧ x = Felt.ofInt t ∧ outs = []) ∨ (br = 1 ∧ x ≠ Felt.ofInt t ∧ outs = [[x]]))

theorem boundedTrim_det (t : Int) : (boundedTrim t).Deterministic := by
  rintro ins b b' outs outs' - ⟨x, rfl, h⟩ ⟨x', h', h''⟩
  simp only [List.cons.injEq, and_true] at h'
  subst h'
  rcases h with ⟨rfl, h1, rfl⟩ | ⟨rfl, h1, rfl⟩ <;>
    rcases h'' with ⟨rfl, h2, rfl⟩ | ⟨rfl, h2, rfl⟩ <;> first | exact ⟨rfl, rfl⟩ | exact absurd h1 h2 | exact absurd h2 h1

end HairyCairoSpec.Sierra
