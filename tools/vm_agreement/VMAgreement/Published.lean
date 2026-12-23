import HairyCairoSpec.Air.Step
import CairoVM.Refinement.Base

/-!
# `Air.Step` against the published CPU semantics

`Air.Step` was written by hand from `Verification/Semantics` of formal-proofs, which cairo-vm-lean pins
as a dependency. Here both are in one build. `next_iff` proves that the clause `Step.cpu` is exactly the
published `NextState` over the Cairo field, so that clause no longer needs a comparison by eye.
-/

namespace VMAgreement

open HairyCairoSpec

/-- The two projects write the same prime. -/
theorem prime_eq : PRIME = CairoVM.feltModulus := rfl

/-- The field of the published semantics at the Cairo prime. Its elements are ours. -/
abbrev F := ZMod CairoVM.feltModulus

theorem add_eq (a b : Felt) : (show F from a) + (show F from b) = (a + b : Felt) := rfl

theorem mul_eq (a b : Felt) : (show F from a) * (show F from b) = (a * b : Felt) := rfl

theorem natCast_eq (n : Nat) : ((n : Nat) : F) = Felt.ofNat' n := rfl

theorem intCast_eq (i : Int) : ((i : Int) : F) = Felt.ofInt i := by
  have nonneg : 0 ≤ i % (CairoVM.feltModulus : Int) := Int.emod_nonneg _ (by decide)
  rw [← ZMod.intCast_mod i CairoVM.feltModulus, ← Int.toNat_of_nonneg nonneg, Int.cast_natCast]
  rfl

/-- The same registers. -/
def published (s : Air.State) : RegisterState F := ⟨s.pc, s.ap, s.fp⟩

/-- The same bits. -/
def bits (w : Air.Word) : Instruction :=
  ⟨w.offDst, w.offOp0, w.offOp1, w.dstReg, w.op0Reg, w.op1Imm, w.op1Fp, w.op1Ap, w.resAdd, w.resMul,
    w.pcJumpAbs, w.pcJumpRel, w.pcJnz, w.apAdd, w.apAdd1, w.opcodeCall, w.opcodeRet, w.opcodeAssertEq⟩

/-- The bits of a published instruction. -/
def word (i : Instruction) : Air.Word :=
  ⟨i.offDst, i.offOp0, i.offOp1, i.dstReg, i.op0Reg, i.op1Imm, i.op1Fp, i.op1Ap, i.resAdd, i.resMul,
    i.pcJumpAbs, i.pcJumpRel, i.pcJnz, i.apAdd, i.apAdd1, i.opcodeCall, i.opcodeRet, i.opcodeAssertEq⟩

theorem bits_word (i : Instruction) : bits (word i) = i := rfl

/-- The same number. -/
theorem toNat_eq (w : Air.Word) : (bits w).toNat = w.toNat := by
  have flags : (bits w).flags.toNat = w.flags := by
    simp only [Instruction.flags, bits, BitVec.ofBoolListLE, BitVec.toNat_concat,
      show (0#0).toNat = 0 from rfl, Air.Word.flags]
    omega
  simp only [Instruction.toNat, flags, Air.Word.toNat]
  rfl

theorem offset_eq (o : BitVec 16) : ((o.toBiased16 : Int) : F) = Air.Word.offset o := by
  rw [intCast_eq]; rfl

variable (w : Air.Word) (m : Air.Memory) (s : Air.State)

theorem size_eq : (bits w).size (F := F) = w.size := by
  unfold Instruction.size Air.Word.size bits
  cases w.op1Imm <;> rfl

theorem op0_eq : (bits w).op0 (F := F) m (published s) = w.op0 m s := by
  unfold Instruction.op0 Air.Word.op0
  rw [offset_eq]
  rfl

theorem op1_eq : (bits w).op1 (F := F) m (published s) = w.op1 m s := by
  unfold Instruction.op1 Air.Word.op1
  rw [offset_eq, op0_eq]
  rfl

theorem resAux_eq : (bits w).resAux (F := F) m (published s) = w.resAux m s := by
  unfold Instruction.resAux Air.Word.resAux
  rw [op1_eq, op0_eq]
  simp only [bits]
  cases w.op1 m s <;> cases w.resAdd <;> cases w.resMul <;> rfl

theorem res_eq : (bits w).res (F := F) m (published s) = w.res m s := by
  unfold Instruction.res Air.Word.res
  rw [resAux_eq]
  simp only [bits]
  cases w.pcJumpAbs <;> cases w.pcJumpRel <;> cases w.pcJnz <;> rfl

theorem dst_eq : (bits w).dst (F := F) m (published s) = w.dst m s := by
  unfold Instruction.dst Air.Word.dst
  rw [offset_eq]
  rfl

theorem nextPc_eq : (bits w).nextPc (F := F) m (published s) = w.nextPc m s := by
  unfold Instruction.nextPc Air.Word.nextPc
  rw [res_eq, op1_eq, dst_eq, size_eq]
  simp only [bits]
  cases w.pcJumpAbs <;> cases w.pcJumpRel <;> cases w.pcJnz <;> try rfl
  · dsimp only
    split
    · rfl
    · cases w.op1 m s <;> rfl
  · dsimp only
    cases w.res m s <;> rfl

theorem nextApAux_eq : (bits w).nextApAux (F := F) m (published s) = w.nextApAux m s := by
  unfold Instruction.nextApAux Air.Word.nextApAux
  rw [res_eq]
  simp only [bits]
  cases w.apAdd <;> cases w.apAdd1 <;> cases w.res m s <;> rfl

theorem two_eq : (2 : F) = (2 : Felt) := rfl

theorem nextAp_eq : (bits w).nextAp (F := F) m (published s) = w.nextAp m s := by
  unfold Instruction.nextAp Air.Word.nextAp
  rw [nextApAux_eq]
  simp only [bits]
  cases w.opcodeCall <;> cases w.opcodeRet <;> cases w.opcodeAssertEq <;> cases w.apAdd <;>
    cases w.apAdd1 <;> rfl

theorem nextFp_eq : (bits w).nextFp (F := F) m (published s) = w.nextFp m s := by
  unfold Instruction.nextFp Air.Word.nextFp
  rw [dst_eq]
  simp only [bits]
  cases w.opcodeCall <;> cases w.opcodeRet <;> cases w.opcodeAssertEq <;> rfl

theorem agrees_iff {α : Type} (x : Option α) (y : α) : x.Agrees y ↔ Air.Agrees x y := by
  cases x <;> rfl

theorem asserts_iff : (bits w).Asserts (F := F) m (published s) ↔ w.Asserts m s := by
  unfold Instruction.Asserts Air.Word.Asserts
  rw [dst_eq, op0_eq, res_eq, size_eq]
  simp only [bits]
  cases w.opcodeCall <;> cases w.opcodeRet <;> cases w.opcodeAssertEq <;> exact Iff.rfl

/-- One instruction: the same next states. -/
theorem instruction_iff (t : Air.State) :
    (bits w).NextState (F := F) m (published s) (published t) ↔ w.Next m s t := by
  unfold Instruction.NextState Air.Word.Next
  rw [nextPc_eq, nextAp_eq, nextFp_eq, asserts_iff]
  simp only [agrees_iff]
  rfl

/-- **`Step.cpu` is the published `NextState`.** -/
theorem next_iff (t : Air.State) : NextState (F := F) m (published s) (published t) ↔
    ∃ i : Air.Word, m s.pc = Felt.ofNat' i.toNat ∧ i.Next m s t := by
  constructor
  · rintro ⟨i, fetch, next⟩
    refine ⟨word i, ?_, (instruction_iff (word i) m s t).mp next⟩
    rw [← toNat_eq, bits_word]
    exact fetch
  · rintro ⟨w, fetch, next⟩
    refine ⟨bits w, ?_, (instruction_iff w m s t).mpr next⟩
    rw [toNat_eq]
    exact fetch

/-- Every published transition is one of `Air.Step`. -/
theorem of_published {t : Air.State} (h : NextState (F := F) m (published s) (published t)) :
    Air.Step m s t :=
  let ⟨i, fetch, next⟩ := (next_iff m s t).mp h
  .cpu i fetch next

end VMAgreement
