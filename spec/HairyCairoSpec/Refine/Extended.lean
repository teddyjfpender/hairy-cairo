import HairyCairoSpec.Refine.Equations

/-! # One-instruction operations with the result at AP

Both new opcode families are single fallthrough instructions, possibly
with an immediate second word. The result is at the entry AP.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

/-- Check offsets and operand forms in the actual instruction. -/
def singleOutput (i : Instr) : Option Compiled :=
  if i.valid then some ⟨[i], [⟨.fallthrough, 1, 1, [[.deref ⟨.ap, -1⟩]]⟩], 0, none⟩ else none

theorem singleOutput_sound {i : Instr} {ins : List RefExpr} {sem : HeapSem} {c : Compiled}
    (h : singleOutput i = some c)
    (proof : ∀ mem s t vs, Entry mem s (sem mem) ins vs none 0 → i.Sem mem s t →
      t.pc = s.pc + i.size ∧ t.ap = s.ap + 1 ∧ t.fp = s.fp ∧
      ∃ z, (tmp 0).read mem s = some z ∧ (sem mem).rel 0 vs [[z]]) :
    c.ImplementsH sem ins := by
  unfold singleOutput at h
  split at h
  case isFalse => cases h
  rename_i valid
  cases h
  intro mem s t n vs hs run exit
  have len : 0 < i.size := by unfold Instr.size; split <;> decide
  have loaded : Loaded mem s.pc i.words := by
    simpa [wordsOf] using hs.loaded
  simp only [Compiled.size, codeSize, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Nat.add_zero] at run exit
  obtain ⟨u, m, rfl, step, rest⟩ := run.stepAt (ins := i) ⟨by omega, by omega⟩ exit valid loaded
  obtain ⟨pc, ap, fp, z, hz, rel⟩ := proof mem s u vs hs.entry step
  obtain ⟨rfl, rfl⟩ := rest.stop (by unfold InRange; omega)
  refine ⟨0, [[z]], _, rfl, ?_, ap, fp, rfl, ?_, rel⟩
  · simpa [Exit.pc, Compiled.size, codeSize] using pc
  exact (evalRefs_shift ap fp [[.deref (tmp 0)]]).trans
    (by simp [evalRefs, RefExpr.eval, CellExpr.eval, hz])

end HairyCairoSpec.Refine
