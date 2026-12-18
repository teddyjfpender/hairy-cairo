import HairyCairoSpec.Refine.Extended
import HairyCairoSpec.Sierra.Libfuncs.Blake

/-! # BLAKE2s compression and finalization

The extended instruction validates all operands and verifies the eight
output words. The allocation hint chooses only the address at which the
result is stored. The Sierra relation includes reads of all three boxes.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

private theorem ofFn_cells {mem : Memory} {a n : Nat} {f : Fin n → Felt}
    (h : ∀ i, mem (a + i.val) = some (f i)) : Heap.Cells mem a (List.ofFn f) := by
  induction n generalizing a with
  | zero => exact trivial
  | succ n ih =>
    rw [List.ofFn_succ]
    refine ⟨h 0, ih ?_⟩
    intro i
    rw [Nat.add_right_comm, Nat.add_assoc]
    exact h i.succ

theorem blake_read {mem : Memory} {n : Nat} {p : Felt} {xs : Vector Blake.Word n}
    (h : Blake.Words mem p xs) : Heap.read mem p n = some (Blake2s.cells xs) := by
  have stored : Heap.Cells mem p.val (Blake2s.cells xs) := by
    apply ofFn_cells
    intro i
    obtain ⟨x, hx, eq⟩ := h i
    exact hx.trans (congrArg some (Fin.ext eq))
  unfold Heap.read
  simpa [Blake2s.cells] using stored.readFrom

/-- Three dereferences and a newly allocated pointer at the entry AP. -/
def blakeImpl (last : Bool) (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [[.deref state], [.deref count], [.deref msg]] =>
    singleOutput ⟨.blake state count msg last, true⟩
  | _ => none

theorem blakeImpl_sound {last : Bool} {ins : List RefExpr} {c : Compiled}
    (h : blakeImpl last ins = some c) : c.ImplementsH (Blake2s.update last) ins := by
  unfold blakeImpl at h
  split at h
  case h_2 => cases h
  rename_i cs ct cm
  apply singleOutput_sound h
  intro mem s u vs e step
  obtain ⟨_, _, hs, xs, rfl⟩ := inputCell (c := cs) rfl e.inputs
  obtain ⟨_, _, ht, ys, rfl⟩ := inputCell (c := ct) rfl xs
  obtain ⟨_, _, hm, done, rfl⟩ := inputCell (c := cm) rfl ys
  cases done
  obtain ⟨⟨state, msg, count, p, hs', hm', ht', ptr, valid⟩, pc, ap, fp⟩ := step
  cases hs.symm.trans hs'
  cases ht.symm.trans ht'
  cases hm.symm.trans hm'
  obtain ⟨initial, block, total, a, b, t, out⟩ := valid
  exact ⟨pc, ap, fp, p, (CellRef.read_ap0 mem s).trans ptr, rfl, _, _, _, p,
    initial, block, total, rfl, rfl, blake_read a, Fin.ext t, blake_read b, blake_read out⟩

end HairyCairoSpec.Refine
