import HairyCairoSpec.Sierra.Libfunc

/-! # Starknet storage base addresses

The address range leaves 256 adjacent storage slots available at the
top. Conversion reduces an arbitrary field element modulo 2^251 - 256.
-/

namespace HairyCairoSpec.Sierra

/-- Size of the storage base address range. -/
def storageBound : Nat := 2 ^ 251 - 256

/-- Every input field value is allowed. Both internal paths return a
single reduced address and consume three range-check cells. -/
def storageBase : LibfuncSem where
  branches := 1
  pre vs := ∃ p x, vs = [[p], [x]]
  rel b vs ws := b = 0 ∧ ∃ p x : Felt, vs = [[p], [x]] ∧
    ws = [[p + Felt.ofNat' 3], [Felt.ofNat' (x.val % storageBound)]]

theorem storageBase_det : storageBase.Deterministic := by
  rintro _ _ _ _ _ _ ⟨rfl, p, x, rfl, rfl⟩ ⟨rfl, q, y, h, rfl⟩
  simp only [List.cons.injEq, and_true] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, rfl⟩

end HairyCairoSpec.Sierra
