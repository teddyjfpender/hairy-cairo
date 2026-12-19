import HairyCairoSpec.Casm.Semantics

/-! # Local semantics of stack compaction

The instruction stream is relocated separately. These lemmas compare
the data registers and the constraint on memory after accounting for
the removed program words. A hint that allocates a fresh segment is
retargeted to the exact same absolute cell. -/

namespace HairyCairoSpec.Opt.Compact

open HairyCairoSpec HairyCairoSpec.Casm

/-- Reserve a compile-time number of stack cells. -/
def reserve (n : Nat) : Instr := ⟨.addAp (.imm n),false⟩

private theorem reserve_sem (mem : Memory) (s t : Registers) (n : Nat) :
    (reserve n).Sem mem s t ↔ t.pc = s.pc + 2 ∧ t.ap = (s.ap+n)%PRIME ∧ t.fp = s.fp := by
  have size : (reserve n).size = 2 := rfl
  simp only [Instr.Sem, show (reserve n).body = .addAp (.imm n) from rfl,
    ResOperand.eval, Option.some.injEq, size]
  simp [Felt.ofInt_natCast, Felt.val_ofNat', Nat.add_mod_mod]

/-- Consecutive reservations can be issued together. The old PC advances
two words further than the packed PC. -/
theorem combine (mem : Memory) (s t : Registers) (n m : Nat) :
    (reserve (n+m)).Sem mem s t ↔
      ∃ u, (reserve n).Sem mem s u ∧ (reserve m).Sem mem u {t with pc := t.pc+2} := by
  simp only [reserve_sem]
  constructor
  · rintro ⟨pc, ap, fp⟩
    refine ⟨⟨s.pc+2, (s.ap+n)%PRIME, s.fp⟩, ⟨rfl, rfl, rfl⟩, ?_⟩
    simp [pc, ap, fp, Nat.mod_add_mod, Nat.add_assoc]
  · rintro ⟨u, ⟨pc, ap, fp⟩, pc', ap', fp'⟩
    rw [ap, Nat.mod_add_mod, Nat.add_assoc] at ap'
    exact ⟨by omega, ap', fp'.trans fp⟩

/-- The second allocation hint still writes the same cell. The verifier
allows only a nonnegative encodable offset in the new instruction. -/
theorem destination (n : Nat) (s : Registers) (h : s.ap+n < PRIME) :
    CellRef.addr s ⟨.ap,n⟩ = CellRef.addr {s with ap := (s.ap+n)%PRIME} ⟨.ap,0⟩ := by
  rw [Nat.mod_eq_of_lt h]
  change Casm.addr s.ap n = Casm.addr (s.ap+n) 0
  rw [addr_eq (by omega), addr_eq (by omega)]
  simp

/-- An assertion may take the increment from an immediately following
single-cell reservation. Both read exactly the old assertion operands. -/
theorem increment (mem : Memory) (s t : Registers) (a : CellRef) (x : ResOperand)
    (h : s.ap+1 < PRIME) :
    (Instr.mk (.assertEq a x) true).Sem mem s t ↔
      ∃ u, (Instr.mk (.assertEq a x) false).Sem mem s u ∧
        (reserve 1).Sem mem u {t with pc := t.pc+2} := by
  have sz : (Instr.mk (.assertEq a x) true).size =
      (Instr.mk (.assertEq a x) false).size := rfl
  simp only [reserve_sem]
  simp only [Instr.Sem, incApBy, ite_true, Bool.false_eq_true,
    ite_false, Nat.add_zero, sz]
  constructor
  · rintro ⟨value, pc, ap, fp⟩
    exact ⟨⟨t.pc,s.ap,s.fp⟩, ⟨value,pc,rfl,rfl⟩, rfl, ap.trans (Nat.mod_eq_of_lt h).symm, fp⟩
  · rintro ⟨u, ⟨value, pc, ap, fp⟩, pc', ap', fp'⟩
    rw [ap, Nat.mod_eq_of_lt h] at ap'
    exact ⟨value, by omega, ap', fp'.trans fp⟩

/-- The two relative displacements in a builtin cost read. A header
may precede the program, and a return instruction occupies its end.
The second displacement starts at the address saved by the call. -/
theorem costLocation (header pc size : Nat) (inside : pc + 4 ≤ size) :
    header + pc + (size - pc) = header + size ∧
    header + pc + 2 + (size + 1 - (pc + 2)) = header + size + 1 := by
  omega

end HairyCairoSpec.Opt.Compact
