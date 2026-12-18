import HairyCairoSpec.Refine.Libfuncs.Boolean
import HairyCairoSpec.Sierra.Libfuncs.Double

/-! # Double-limb zero test

Each conditional jump must target the same nonzero exit. If the low
limb is nonzero, the high-limb test is skipped, reducing the path
length by one without changing the returned references.
-/

namespace HairyCairoSpec.Refine

open HairyCairoSpec.Casm HairyCairoSpec.Sierra

theorem displaced_jump (pc : Nat) (T : Int) :
    (pc + 2 + (Felt.ofInt (T - 2)).val) % PRIME = (pc + (Felt.ofInt T).val) % PRIME := by
  rw [Felt.val_ofInt, Felt.val_ofInt, PRIME_eq]
  omega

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
  split at h
  case isFalse => cases h
  rename_i valid
  cases h
  intro mem s t n vs hs run exit
  change RunIn mem (InRange s.pc 4) n s t at run
  change ¬ InRange s.pc 4 t.pc at exit
  obtain ⟨x, y, _, hx, hy, empty, rfl⟩ :=
    inputPair (r := [.deref lo, .deref hi]) (a := lo) (b := hi) rfl hs.inputs
  cases empty
  have out := hs.exitsOutside ⟨.jump 0 T, 0, .test lo 2 1, [[.deref lo, .deref hi]]⟩ (by simp)
  change ¬ InRange s.pc 4 ((s.pc + (Felt.ofInt T).val) % PRIME) at out
  obtain ⟨first, loaded⟩ := loaded_cons.mp hs.loaded
  obtain ⟨u, _, rfl, ⟨v, hv, zero, taken, ap, fp⟩, rest⟩ :=
    run.stepAt (by simp [InRange]) exit valid.1 first
  cases hv.symm.trans hx
  have ua : u.ap = s.ap := by simpa [incApBy] using ap
  by_cases low : x = 0
  · have fall := zero low
    change u.pc = s.pc + 2 at fall
    change Loaded mem (s.pc + 2) _ at loaded
    rw [← fall] at loaded
    obtain ⟨w, _, rfl, ⟨z, hz, clear, high, wa, wf⟩, after⟩ :=
      rest.stepAt (by simp [InRange, fall]) exit valid.2 (loaded_cons.mp loaded).1
    rw [CellRef.read_congr ua fp] at hz
    cases hz.symm.trans hy
    have wap : w.ap = s.ap := by simpa [incApBy, ua] using wa
    have wfp := wf.trans fp
    by_cases top : y = 0
    · have endPc := clear top
      change w.pc = u.pc + 2 at endPc
      obtain ⟨rfl, rfl⟩ := after.stop (by simp only [InRange]; omega)
      exact ⟨0, _, _, rfl, show t.pc = s.pc + 4 by omega, wap, wfp, rfl, rfl,
        Or.inl ⟨rfl, by simp [low, top], rfl⟩⟩
    · obtain ⟨_, hv, pos⟩ := high top
      cases hv
      rw [fall, displaced_jump] at pos
      obtain ⟨rfl, rfl⟩ := after.stop (pos ▸ out)
      exact ⟨1, _, _, rfl, pos, wap, wfp, by simp [StepCount.eval, hx, low],
        (evalRefs_congr wap wfp _).trans hs.inputs, Or.inr ⟨rfl, by simp [top], rfl⟩⟩
  · obtain ⟨_, hv, pos⟩ := taken low
    cases hv
    obtain ⟨rfl, rfl⟩ := rest.stop (pos ▸ out)
    exact ⟨1, _, _, rfl, pos, ua, fp, by simp [StepCount.eval, hx, low],
      (evalRefs_congr ua fp _).trans hs.inputs, Or.inr ⟨rfl, by simp [low], rfl⟩⟩

end HairyCairoSpec.Refine
