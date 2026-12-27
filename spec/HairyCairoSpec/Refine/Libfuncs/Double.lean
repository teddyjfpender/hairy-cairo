import HairyCairoSpec.Refine.Libfuncs.Boolean
import HairyCairoSpec.Sierra.Libfuncs.Double

/-! # Double-limb zero test

Each conditional jump must target the same nonzero exit. If the low
limb is nonzero, the high-limb test is skipped, reducing the path
length by one without changing the returned references.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

/-- One or two tests with the same external target. -/
def doubleIsZeroImpl (T : Int) (ins : List RefExpr) : Option Compiled :=
  match ins with
  | [[.deref lo, .deref hi]] =>
    let i : Instr := ⟨.jnz (.imm T) lo, false⟩
    let j : Instr := ⟨.jnz (.imm (T-2)) hi, false⟩
    if i.valid ∧ j.valid then
      some ⟨[i, j], [⟨.fallthrough, 0, 2, []⟩, ⟨.jump 0 T, 0, .test lo 2 1, ins⟩], 0, none⟩
    else none
  | _ => none

theorem doubleIsZeroImpl_sound {T : Int} {ins : List RefExpr} {c : Compiled}
    (h : doubleIsZeroImpl T ins = some c) : c.Implements doubleIsZero ins := by
  unfold doubleIsZeroImpl at h
  split at h
  case h_2 => cases h
  rename_i lo hi
  dsimp only at h
  split at h <;> cases h
  rename_i valid
  refine Follow.implements (sem := fun _ => doubleIsZero) (by simpa using valid) fun mem s vs e => ?_
  obtain ⟨x, y, _, hx, hy, empty, rfl⟩ := inputPair rfl e.inputs
  cases empty
  refine .firstLeave (fun low => .firstLeave (fun high => .fall ?_) fun v high nz => ?_)
    fun v low nz => ?_
  · cases hx.symm.trans low; cases hy.symm.trans high
    exact Compiled.leaves 0 (outs := []) rfl rfl ⟨_, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
  · cases hy.symm.trans high
    exact (Compiled.leaves_unmoved 1 rfl (by simp [StepCount.eval, low])
      ⟨_, e.inputs, Or.inr ⟨rfl, by simp [nz], rfl⟩⟩).from
  · cases hx.symm.trans low
    exact Compiled.leaves_unmoved 1 rfl (by simp [StepCount.eval, hx, nz])
      ⟨_, e.inputs, Or.inr ⟨rfl, by simp [nz], rfl⟩⟩

end HairyCairoSpec.Refine
