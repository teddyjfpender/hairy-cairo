import HairyCairoSpec.Math.Tracking
import HairyCairoSpec.Refine.Libfuncs.Locals
import HairyCairoSpec.Refine.MathUnsigned

/-! # AP tracking as an exact zero-step machine fragment -/

namespace HairyCairoSpec.Refine.MathTracking

open HairyCairoSpec.Math.Tracking MathUnsigned Casm Sierra

/-- Only the empty tuple is the input or output of a tracking operation. -/
def answer : Answer := ⟨0, []⟩

theorem exact_result : Exact passthrough [] answer :=
  ⟨trivial, by decide, ⟨rfl, rfl⟩, passthrough_det⟩

/-- No code, no range checks and one zero-cost fallthrough. -/
def fragment : Compiled := ⟨[], [⟨.fallthrough, 0, 0, []⟩], 0, none⟩

/-- This result holds on arbitrary memory, even before assuming a valid setting. -/
theorem exited {mem : Memory} {s t : Registers} {n : Nat}
    (run : RunIn mem (InRange s.pc fragment.size) n s t) :
    fragment.Outcome passthrough mem s t n [] 0 [] ∧
      (t.pc, t.ap, t.fp, n) = transfer s.pc s.ap s.fp := by
  obtain ⟨rfl, rfl⟩ := run.stop (by simp [InRange, fragment, Compiled.size, codeSize])
  exact ⟨⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

/-- A full local execution with the required setting and exact outcome. -/
def Execution (mem : Memory) (s : Registers) : Prop :=
  fragment.Setting passthrough [] mem s [] ∧
    RunIn mem (InRange s.pc fragment.size) 0 s s ∧ ¬ InRange s.pc fragment.size s.pc ∧
    fragment.Outcome passthrough mem s s 0 [] 0 []

theorem progress (mem : Memory) (s : Registers) (pc : s.pc < 2^64) (ap : s.ap < 2^64)
    (total : ∀ a, (mem a).isSome) : Execution mem s := by
  have outside (i : Nat) : ¬ InRange s.pc fragment.size i := by
    simp only [InRange, fragment, Compiled.size, codeSize_nil]
    omega
  refine ⟨⟨?_, pc, ap, fun _ _ => outside _, rfl, trivial, ?_, total⟩, .done _, outside _,
    (exited (.done _)).1⟩
  · intro i hi
    cases hi
  · intro _ _ h
    cases h

theorem realized : ∃ mem s, Execution mem s :=
  ⟨fun _ => some 0, ⟨0, 0, 0⟩, progress _ _ (by decide) (by decide) (fun _ => rfl)⟩

end HairyCairoSpec.Refine.MathTracking
