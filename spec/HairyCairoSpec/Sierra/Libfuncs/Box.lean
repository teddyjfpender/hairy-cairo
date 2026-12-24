import HairyCairoSpec.Sierra.Libfunc

/-! # Boxes

Upstream: `cairo-lang-sierra-2.22.0/src/extensions/modules/boxing.rs`. A `Box<T>` value is one
cell, a pointer to `T`'s cells in the heap. `unbox<T>` is the one libfunc here that reads the
heap: its output is the `n` cells (`n` = the size of `T`) the pointer addresses, as the heap holds
them (`Sierra.Heap`, write-once). Which cells a box points to is fixed when the box is made
(`into_box`, `array_get`, `array_pop_front`); the relation says nothing about how, so it covers
every way a box can be made.
-/

namespace HairyCairoSpec.Sierra

/-- `unbox<T>` for `T` of `n` cells: `(Box<T>) -> (T)`, the `n` cells at the pointer. -/
def unbox (n : Nat) : HeapSem := fun H =>
  { branches := 1
    pre := fun ins => ∃ p, ins = [[p]]
    rel := fun b ins outs => b = 0 ∧ ∃ p v, ins = [[p]] ∧ H.read p n = some v ∧ outs = [v] }

theorem unbox_det (n : Nat) (H : Heap) : (unbox n H).Deterministic := by
  rintro ins b b' outs outs' - ⟨rfl, p, v, rfl, hv, rfl⟩ ⟨rfl, p', v', h, hv', rfl⟩
  simp only [List.cons.injEq, and_true] at h
  subst h
  rw [hv] at hv'
  cases hv'
  exact ⟨rfl, rfl⟩

end HairyCairoSpec.Sierra
