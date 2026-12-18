import HairyCairoSpec.Sierra.Libfunc

/-! # Array libfuncs

Upstream: `cairo-lang-sierra-2.19.6/src/extensions/modules/array.rs`. An `Array<T>` value is two
cells, the start and the end pointer of its segment. `array_new` returns an empty array: start and
end are the same pointer, a fresh segment the runner allocates (`AllocSegment`). Which address
the segment gets is the runner's choice, so the relation allows any pointer: the semantics is
nondeterministic in the address only, like `alloc_local`.
-/

namespace HairyCairoSpec.Sierra

/-- `array_new<T>`: `() -> (Array<T>)`, an empty array `[p, p]` at some pointer `p`. -/
def arrayNew : LibfuncSem where
  branches := 1
  pre ins := ins = []
  rel b ins outs := b = 0 ∧ ins = [] ∧ ∃ p, outs = [[p, p]]

end HairyCairoSpec.Sierra

namespace HairyCairoSpec.Sierra

/-- `array_append<T>`: `(Array<T>, T) -> (Array<T>)`. The array `[start, end]` becomes
`[start, end + n]` for an element of `n` cells.

What this relation does **not** say: that the element's cells are now at `end .. end + n - 1`.
Array contents are memory, and a `LibfuncSem` relates values only (as for `array_new`, whose
pointer is unconstrained). The code does assert them (`[e_i] = [[end] + i]`), and a run through it
establishes those assertions (`RunIn.asserts`), but no theorem exports them, so `check_sound` says
nothing about what an array holds. -/
def arrayAppend : LibfuncSem where
  branches := 1
  pre ins := ∃ a b v, ins = [[a, b], v]
  rel br ins outs := br = 0 ∧ ∃ a b v, ins = [[a, b], v] ∧ outs = [[a, b + Felt.ofNat' v.length]]

theorem arrayAppend_det : arrayAppend.Deterministic := by
  rintro ins b b' outs outs' - ⟨rfl, a, e, v, rfl, rfl⟩ ⟨rfl, a', e', v', h, rfl⟩
  simp only [List.cons.injEq, and_true] at h
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
  exact ⟨rfl, rfl⟩

end HairyCairoSpec.Sierra
