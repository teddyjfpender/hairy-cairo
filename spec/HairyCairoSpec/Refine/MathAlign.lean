import HairyCairoSpec.Math.Align
import HairyCairoSpec.Refine.Libfuncs.Control
import HairyCairoSpec.Refine.LocalWitness

/-! # Exact machine effect of Sierra branch alignment

The incoming alignment distance is a layout parameter. No user values
are consumed or returned. A positive distance requires one instruction
and its immediate. Zero distance must emit no instruction. -/

namespace HairyCairoSpec.Refine.MathAlign

open HairyCairoSpec.Casm HairyCairoSpec.Sierra LocalWitness

open HairyCairoSpec.Math.Align

/-- Interpret the mathematical result as Cairo registers. -/
def after (s : Registers) (k : Nat) : Registers :=
  let t := transfer s.pc s.ap s.fp k
  ⟨t.1, t.2.1, t.2.2⟩

/-- Exact branch and step count in every permitted exiting run. -/
def Exact (k : Nat) (c : Compiled) : Prop :=
  ∀ mem s t n, c.Setting nothing [] mem s [] →
    RunIn mem (InRange s.pc c.size) n s t → ¬ InRange s.pc c.size t.pc →
    t = after s k ∧ n = cost k ∧ c.Outcome nothing mem s t n [] 0 []

/-- The local execution also exists, with the specified register effect. -/
def Realized (k : Nat) : Prop :=
  ∃ c mem, branchAlignImpl k [] = some c ∧ Exact k c ∧
    c.Setting nothing [] mem plain [] ∧
    RunIn mem (InRange plain.pc c.size) (cost k) plain (after plain k) ∧
    ¬ InRange plain.pc c.size (after plain k).pc

private def instr (k : Nat) : Instr := ⟨.addAp (.imm k), false⟩

private theorem effect {k : Nat} {c : Compiled}
    (h : branchAlignImpl k [] = some c) : Exact k c := by
  intro mem s t n hs run exit
  obtain ⟨b, ys, br, hb, pc, ap, fp, steps, out, rel⟩ :=
    branchAlignImpl_sound h mem s t n [] hs run exit
  obtain ⟨rfl, _, rfl⟩ := rel
  have result : c.Outcome nothing mem s t n [] 0 [] :=
    ⟨br, hb, pc, ap, fp, steps, out, rfl, rfl, rfl⟩
  suffices t = after s k ∧ n = cost k from ⟨this.1, this.2, result⟩
  simp only [branchAlignImpl, ite_true] at h
  split at h
  · rename_i hz
    cases h; cases hb; subst k
    refine ⟨?_, steps⟩
    cases s; cases t
    simp_all [after, transfer, cost, Exit.pc, Compiled.size, codeSize]
  · rename_i hn
    split at h <;> cases h
    cases hb
    simp only [after, transfer, cost, hn, ↓reduceIte]
    refine ⟨?_, steps⟩
    cases s; cases t
    simp_all [Exit.pc, Compiled.size, codeSize, Instr.size, Instr.repr, ResOperand.desc]

private theorem step (k : Nat) (hk : k < 2^32) :
    Step (image [instr k] [] []) plain ⟨2, 12 + k, 10⟩ := by
  refine Step.mk (w := Felt.ofInt (encode (instr k).repr.1)) (i := (instr k).repr.1)
    (o := ⟨0, 0, Felt.ofInt k, some (Felt.ofInt k)⟩) (dstA := 9) (op0A := 9) (op1A := 1)
    rfl ?_ trivial rfl rfl rfl rfl ?_ rfl rfl trivial rfl ?_ rfl
  · have lt := encode_lt_prime (instr k).repr.1
    rw [Felt.val_ofInt_of_nonneg (by omega) (by omega), Int.toNat_natCast,
      decode_encode _ (instr k).repr_wellFormed]
  · change op1AddressOf .imm plain 0 (Offset.ofInt 1).val = some 1
    rfl
  exact congrArg some (apAdd_small (ap := 12) (k := k) (by decide) (by omega) (by omega))

theorem realized (k : Nat) (hk : k < 2^32) : Realized k := by
  by_cases hz : k = 0
  · subst k
    let c : Compiled := ⟨[], [⟨.fallthrough, 0, 0, []⟩], 0, none⟩
    have h : branchAlignImpl 0 [] = some c := rfl
    refine ⟨c, image [] [] [], h, effect h, ⟨?_, by decide, by decide, ?_, rfl, rfl, ?_,
      fun _ => rfl⟩, .done _, ?_⟩
    · intro i hi; cases hi
    · intro br hb; cases List.mem_singleton.mp hb; decide +revert
    · intro _ _ he; cases he
    · decide +revert
  · let c : Compiled := ⟨[instr k], [⟨.fallthrough, k, 1, []⟩], 0, none⟩
    have h : branchAlignImpl k [] = some c := by simp [branchAlignImpl, hz, hk, c, instr]
    refine ⟨c, image [instr k] [] [], h, effect h, ⟨?_, by decide, by decide, ?_, rfl, rfl, ?_,
      fun _ => rfl⟩, ?_, ?_⟩
    · intro i hi
      have lt : i < 2 := hi
      simp [plain, image, show i < 64 by omega, c, List.getElem?_eq_getElem hi]
    · intro br hb; cases List.mem_singleton.mp hb
      change ¬ InRange 0 2 2
      decide
    · intro _ _ he; cases he
    · simp only [after, transfer, cost, hz, ↓reduceIte]
      exact .step (by change InRange 0 2 0; decide) (step k hk) (.done _)
    · simp only [after, transfer, cost, hz, ↓reduceIte]
      change ¬ InRange 0 2 2
      decide

end HairyCairoSpec.Refine.MathAlign
