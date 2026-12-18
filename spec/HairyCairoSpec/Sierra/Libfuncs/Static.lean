import HairyCairoSpec.Sierra.Libfuncs.Segments

/-! # Static boxes

The contents of a boxed constant must equal the words of its Sierra
declaration. A box of a local value has the same observable behavior
as into_box. Both are opened by reading the original memory.
-/

namespace HairyCairoSpec.Sierra

/-- The result is a pointer to the exact declared constant. -/
def constBox (cells : List Int) : HeapSem := fun H =>
  { branches := 1
    pre := fun vs => vs = []
    rel := fun b vs ws => b = 0 ∧ vs = [] ∧ ∃ p, ws = [[p]] ∧
      H.read p cells.length = some (cells.map Felt.ofInt) }

theorem constBox_unbox {H : Heap} {cells : List Int} {b b' : Nat} {box ws : List Value}
    (h : (constBox cells H).rel b [] box) (u : (unbox cells.length H).rel b' box ws) :
    b = 0 ∧ b' = 0 ∧ ws = [cells.map Felt.ofInt] := by
  obtain ⟨rfl, _, p, rfl, hread⟩ := h
  obtain ⟨rfl, q, ys, he, hys, rfl⟩ := u
  simp only [List.cons.injEq, and_true] at he
  subst q
  rw [hread] at hys
  cases hys
  exact ⟨rfl, rfl, rfl⟩

end HairyCairoSpec.Sierra
