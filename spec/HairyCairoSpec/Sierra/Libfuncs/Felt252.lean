import HairyCairoSpec.Sierra.Libfunc

/-! # `felt252` libfuncs

Upstream: `cairo-lang-sierra-2.19.6/src/extensions/modules/felt252.rs`.
Signatures (one cell per `felt252`):

* `felt252_add`, `felt252_sub`, `felt252_mul`: `(a, b) -> (a op b)`, one branch.
* `felt252_const<c>`: `() -> (c)`, one branch.
* `felt252_is_zero`: `(a) -> {fallthrough: (), target: (NonZero a)}`.
-/

namespace HairyCairoSpec.Sierra

/-- A binary `felt252` operation. -/
def felt252BinOp (f : Felt → Felt → Felt) : LibfuncSem where
  branches := 1
  pre ins := ∃ a b, ins = [[a], [b]]
  rel b ins outs := b = 0 ∧ ∃ x y, ins = [[x], [y]] ∧ outs = [[f x y]]

/-- `felt252_const<c>`. -/
def felt252Const (c : Int) : LibfuncSem where
  branches := 1
  pre ins := ins = []
  rel b ins outs := b = 0 ∧ ins = [] ∧ outs = [[Felt.ofInt c]]

/-- `const_as_immediate<C>` for a constant of several cells (a struct of constants, or a
`NonZero` of one): no inputs, the cells `cs`. -/
def constCells (cs : List Int) : LibfuncSem where
  branches := 1
  pre ins := ins = []
  rel b ins outs := b = 0 ∧ ins = [] ∧ outs = [cs.map Felt.ofInt]

theorem constCells_det (cs : List Int) : (constCells cs).Deterministic := by
  rintro ins b b' outs outs' - ⟨rfl, -, rfl⟩ ⟨rfl, -, rfl⟩
  exact ⟨rfl, rfl⟩

/-- `felt252_is_zero`: branch 0 when zero, branch 1 (with the value as `NonZero`) otherwise. -/
def felt252IsZero : LibfuncSem where
  branches := 2
  pre ins := ∃ a, ins = [[a]]
  rel b ins outs := ∃ x, ins = [[x]] ∧
    ((b = 0 ∧ x = 0 ∧ outs = []) ∨ (b = 1 ∧ x ≠ 0 ∧ outs = [[x]]))

theorem felt252BinOp_det (f : Felt → Felt → Felt) : (felt252BinOp f).Deterministic := by
  rintro ins b b' outs outs' - ⟨rfl, x, y, rfl, rfl⟩ ⟨rfl, x', y', h, rfl⟩
  simp only [List.cons.injEq, and_true] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, rfl⟩

theorem felt252Const_det (c : Int) : (felt252Const c).Deterministic := by
  rintro ins b b' outs outs' - ⟨rfl, -, rfl⟩ ⟨rfl, -, rfl⟩
  exact ⟨rfl, rfl⟩

theorem felt252IsZero_det : felt252IsZero.Deterministic := by
  rintro ins b b' outs outs' - ⟨x, rfl, h⟩ ⟨x', h', h''⟩
  simp only [List.cons.injEq, and_true] at h'
  subst h'
  rcases h with ⟨rfl, hx, rfl⟩ | ⟨rfl, hx, rfl⟩ <;>
    rcases h'' with ⟨rfl, hx', rfl⟩ | ⟨rfl, hx', rfl⟩ <;> simp_all

end HairyCairoSpec.Sierra
