import HairyCairoSpec.Refine.Glue

/-! # Assembly facts that make the VM step

`Instr.sem_of_step` reads a step as an assembly fact. Progress needs the converse: if the cells
hold the right values, the VM has a step. Each lemma asks for every cell the encoding reads, also
the ones the assembly syntax does not show.
-/

namespace HairyCairoSpec.Target

open HairyCairoSpec.Casm HairyCairoSpec.Refine

/-- An assertion that holds makes one step. The VM also reads `[fp - 1]` when the operand names no
first cell, so that cell must be set. -/
theorem step_assert {a : CellRef} {r : ResOperand} {inc : Bool} {m : Memory} {s : Registers} {x : Felt}
    (hv : Instr.valid ⟨.assertEq a r, inc⟩ = true) (hl : Loaded m s.pc (Instr.words ⟨.assertEq a r, inc⟩))
    (ha : a.read m s = some x) (hr : r.eval m s = some x)
    (dummy : 1 ≤ s.fp ∧ (m (s.fp - 1)).isSome) :
    Step m s ⟨s.pc + Instr.size ⟨.assertEq a r, inc⟩, s.ap + incApBy inc, s.fp⟩ := by
  have hok := Instr.offsetOk_of_valid hv
  have h0 := Offset.val_ofInt (hok a.offset (by simp [Instr.rawOffsets]))
  have h1 := Offset.val_ofInt (hok r.desc.off1 (by simp [Instr.rawOffsets]))
  have h2 := Offset.val_ofInt (hok r.desc.off2 (by simp [Instr.rawOffsets]))
  have himm := loaded_imm hl
  have hsize := Instr.size_eq ⟨.assertEq a r, inc⟩
  have f0 := hl 0 (by simp [Instr.words])
  simp only [Nat.add_zero, Instr.words, List.getElem_cons_zero] at f0
  have hd : decode (Felt.ofInt (encode (Instr.repr ⟨.assertEq a r, inc⟩).1 : Int)).val =
      some (Instr.repr ⟨.assertEq a r, inc⟩).1 := by
    have hlt := encode_lt_prime (Instr.repr ⟨.assertEq a r, inc⟩).1
    rw [Felt.val_ofInt_of_nonneg (by omega) (by omega), Int.toNat_natCast,
      decode_encode _ (Instr.repr_wellFormed _)]
  obtain ⟨da, hda, hdv⟩ := Option.bind_eq_some_iff.mp ha
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp dummy.2
  have key : ∃ (o0 o1 : Felt) (A0 A1 : Nat), Casm.addr (s.base r.desc.op0Register) r.desc.off1 = some A0 ∧
      m A0 = some o0 ∧ op1AddressOf r.desc.op1Addr s o0 r.desc.off2 = some A1 ∧ m A1 = some o1 := by
    have dm : Casm.addr s.fp (-1) = some (s.fp - 1) := by
      rw [addr_eq (by omega)]; congr 1; omega
    cases r with
    | deref c =>
      obtain ⟨A, h, k⟩ := Option.bind_eq_some_iff.mp hr
      refine ⟨y, x, _, A, by simpa [ResOperand.desc, Registers.base] using dm, hy, ?_, k⟩
      simpa [ResOperand.desc, op1AddressOf_toOp1Addr, CellRef.addr] using h
    | doubleDeref c k =>
      simp only [ResOperand.eval, Option.bind_eq_some_iff, CellRef.read] at hr
      obtain ⟨p, ⟨A, h, h'⟩, B, g, g'⟩ := hr
      exact ⟨p, x, A, B, by simpa [ResOperand.desc, CellRef.addr] using h, h', by simpa [ResOperand.desc, op1AddressOf] using g, g'⟩
    | imm v =>
      have q := himm v rfl
      exact ⟨y, _, _, s.pc + 1, by simpa [ResOperand.desc, Registers.base] using dm, hy,
        by simp [ResOperand.desc, op1AddressOf, addr_pc_one], q⟩
    | binOp op p q =>
      simp only [ResOperand.eval, Option.bind_eq_some_iff, Option.map_eq_some_iff, CellRef.read] at hr
      obtain ⟨u, ⟨A, h, h'⟩, w, hw, -⟩ := hr
      cases q with
      | deref q =>
        obtain ⟨B, g, g'⟩ := Option.bind_eq_some_iff.mp hw
        exact ⟨u, w, A, B, by simpa [ResOperand.desc, CellRef.addr] using h, h',
          by simpa [ResOperand.desc, op1AddressOf_toOp1Addr, CellRef.addr] using g, g'⟩
      | imm v =>
        exact ⟨u, _, A, s.pc + 1, by simpa [ResOperand.desc, CellRef.addr] using h, h',
          by simp [ResOperand.desc, op1AddressOf, addr_pc_one], himm v rfl⟩
  obtain ⟨o0, o1, A0, A1, k1, k2, k3, k4⟩ := key
  have hev := r.eval_of_operands k1 k2 k3 k4 himm
  refine .mk (o := ⟨x, o0, o1, computeRes r.desc.res o0 o1⟩) f0 hd ?_ (dstA := da) (op0A := A0) (op1A := A1)
    ?_ ?_ hdv k2 ?_ k4 ?_ ?_ ?_ ?_ ?_
  · simp [Instr.repr, mkInstruction, extensionHolds]
  · simpa [Instr.repr, mkInstruction, h0, CellRef.addr] using hda
  · simpa [Instr.repr, mkInstruction, h1] using k1
  · simpa [Instr.repr, mkInstruction, op1Address, h2] using k3
  · simp [Instr.repr, mkInstruction, vmRes]
  · simp [Instr.repr, mkInstruction, opcodeHolds, ← hev, hr]
  · rw [hsize]; simp [Instr.repr, mkInstruction, nextPc]
  · cases inc <;> simp [Instr.repr, mkInstruction, nextAp, incApUpdate, incApBy]
  · simp [Instr.repr, mkInstruction, nextFp]

/-- `ret` steps as soon as both saved cells are set. -/
theorem step_ret {m : Memory} {s : Registers} {r f : Felt} (hl : Loaded m s.pc retInstr.words)
    (two : 2 ≤ s.fp) (hr : m (s.fp - 1) = some r) (hf : m (s.fp - 2) = some f) :
    Step m s ⟨r.val, s.ap, f.val⟩ := by
  have f0 := hl 0 (by simp [Instr.words])
  simp only [Nat.add_zero, Instr.words, List.getElem_cons_zero] at f0
  have hd : decode (Felt.ofInt (encode retInstr.repr.1 : Int)).val = some retInstr.repr.1 := by
    have hlt := encode_lt_prime retInstr.repr.1
    rw [Felt.val_ofInt_of_nonneg (by omega) (by omega), Int.toNat_natCast,
      decode_encode _ (Instr.repr_wellFormed _)]
  have a1 : Casm.addr s.fp (-1) = some (s.fp - 1) := by rw [addr_eq (by omega)]; congr 1; omega
  have a2 : Casm.addr s.fp (-2) = some (s.fp - 2) := by rw [addr_eq (by omega)]; congr 1; omega
  have hm1 := Offset.val_ofInt (show offsetOk (-1) = true by decide)
  have hm2 := Offset.val_ofInt (show offsetOk (-2) = true by decide)
  refine .mk (o := ⟨f, r, r, some r⟩) f0 hd ?_ (dstA := s.fp - 2) (op0A := s.fp - 1) (op1A := s.fp - 1)
    ?_ ?_ hf hr ?_ hr ?_ ?_ ?_ ?_ ?_
  all_goals simp [retInstr, Instr.repr, mkInstruction, extensionHolds, hm1, hm2, Registers.base, a1, a2,
    op1Address, op1AddressOf, vmRes, computeRes, opcodeHolds, nextPc, nextAp, nextFp]

/-- The first word of a loaded instruction decodes to it. -/
private theorem fetch {m : Memory} {pc : Nat} {i : Instr} (hl : Loaded m pc i.words) :
    ∃ w, m pc = some w ∧ decode w.val = some i.repr.1 := by
  have f0 := hl 0 (by simp [Instr.words])
  simp only [Nat.add_zero, Instr.words, List.getElem_cons_zero] at f0
  refine ⟨_, f0, ?_⟩
  have hlt := encode_lt_prime i.repr.1
  rw [Felt.val_ofInt_of_nonneg (by omega) (by omega), Int.toNat_natCast,
    decode_encode _ (Instr.repr_wellFormed _)]

private theorem addr_link {fp : Nat} (h : 1 ≤ fp) : Casm.addr fp (-1) = some (fp - 1) := by
  rw [addr_eq (by omega)]; congr 1; omega

/-- `ap += k` steps as soon as `[fp - 1]` is set, which the encoding reads. -/
theorem step_addAp {k : Int} {m : Memory} {s : Registers}
    (hl : Loaded m s.pc (Instr.words ⟨.addAp (.imm k), false⟩))
    (dummy : 1 ≤ s.fp ∧ (m (s.fp - 1)).isSome) :
    Step m s ⟨s.pc + 2, (s.ap + (Felt.ofInt k).val) % PRIME, s.fp⟩ := by
  obtain ⟨w, f0, hd⟩ := fetch hl
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp dummy.2
  have im := loaded_imm hl k rfl
  have m1 := Offset.val_ofInt (show offsetOk (-1) = true by decide)
  have p1 := Offset.val_ofInt (show offsetOk 1 = true by decide)
  refine .mk (o := ⟨y, y, Felt.ofInt k, some (Felt.ofInt k)⟩) f0 hd ?_ (dstA := s.fp - 1) (op0A := s.fp - 1)
    (op1A := s.pc + 1) ?_ ?_ hy hy ?_ im ?_ ?_ ?_ ?_ ?_
  all_goals simp [Instr.repr, ResOperand.desc, mkInstruction, extensionHolds, m1, p1, Registers.base,
    addr_link dummy.1, op1Address, op1AddressOf, addr_pc_one, vmRes, computeRes, opcodeHolds, nextPc,
    nextAp, nextFp, Instruction.size]

/-- `jmp rel k`. -/
theorem step_jump {k : Int} {inc : Bool} {m : Memory} {s : Registers}
    (hl : Loaded m s.pc (Instr.words ⟨.jump (.imm k) true, inc⟩))
    (dummy : 1 ≤ s.fp ∧ (m (s.fp - 1)).isSome) :
    Step m s ⟨(s.pc + (Felt.ofInt k).val) % PRIME, s.ap + incApBy inc, s.fp⟩ := by
  obtain ⟨w, f0, hd⟩ := fetch hl
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp dummy.2
  have im := loaded_imm hl k rfl
  have m1 := Offset.val_ofInt (show offsetOk (-1) = true by decide)
  have p1 := Offset.val_ofInt (show offsetOk 1 = true by decide)
  refine .mk (o := ⟨y, y, Felt.ofInt k, some (Felt.ofInt k)⟩) f0 hd ?_ (dstA := s.fp - 1) (op0A := s.fp - 1)
    (op1A := s.pc + 1) ?_ ?_ hy hy ?_ im ?_ ?_ ?_ ?_ ?_
  all_goals (try cases inc) <;> simp [Instr.repr, DerefOrImm.toRes, ResOperand.desc, mkInstruction,
    extensionHolds, m1, p1, Registers.base, addr_link dummy.1, op1Address, op1AddressOf, addr_pc_one,
    vmRes, computeRes, opcodeHolds, nextPc, nextAp, nextFp, incApUpdate, incApBy]

/-- `jmp rel k if [c] != 0`. -/
theorem step_jnz {k : Int} {c : CellRef} {inc : Bool} {m : Memory} {s : Registers} {x : Felt}
    (hv : Instr.valid ⟨.jnz (.imm k) c, inc⟩ = true)
    (hl : Loaded m s.pc (Instr.words ⟨.jnz (.imm k) c, inc⟩)) (hc : c.read m s = some x)
    (dummy : 1 ≤ s.fp ∧ (m (s.fp - 1)).isSome) :
    Step m s ⟨if x = 0 then s.pc + 2 else (s.pc + (Felt.ofInt k).val) % PRIME, s.ap + incApBy inc,
      s.fp⟩ := by
  obtain ⟨w, f0, hd⟩ := fetch hl
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp dummy.2
  obtain ⟨da, hda, hdv⟩ := Option.bind_eq_some_iff.mp hc
  have im := loaded_imm hl k rfl
  have h0 := Offset.val_ofInt (Instr.offsetOk_of_valid hv c.offset (by simp [Instr.rawOffsets]))
  have m1 := Offset.val_ofInt (show offsetOk (-1) = true by decide)
  have p1 := Offset.val_ofInt (show offsetOk 1 = true by decide)
  refine .mk (o := ⟨x, y, Felt.ofInt k, none⟩) f0 hd ?_ (dstA := da) (op0A := s.fp - 1)
    (op1A := s.pc + 1) ?_ ?_ hdv hy ?_ im ?_ ?_ ?_ ?_ ?_
  case refine_2 => simpa [Instr.repr, mkInstruction, h0, CellRef.addr] using hda
  all_goals (try cases inc) <;> simp [Instr.repr, DerefOrImm.toRes, ResOperand.desc, mkInstruction,
    extensionHolds, m1, p1, Registers.base, addr_link dummy.1, op1Address, op1AddressOf, addr_pc_one,
    vmRes, computeRes, opcodeHolds, nextPc, nextAp, nextFp, incApUpdate, incApBy, Instruction.size]

/-- A `call` steps as soon as the two link cells hold what it asserts. -/
theorem step_call {k : Int} {m : Memory} {s : Registers} (hl : Loaded m s.pc (callInstr k).words)
    (h0 : m s.ap = some (Felt.ofNat' s.fp)) (h1 : m (s.ap + 1) = some (Felt.ofNat' (s.pc + 2))) :
    Step m s ⟨(s.pc + (Felt.ofInt k).val) % PRIME, s.ap + 2, s.ap + 2⟩ := by
  obtain ⟨w, f0, hd⟩ := fetch hl
  have im := loaded_imm hl k rfl
  have z0 := Offset.val_ofInt (show offsetOk 0 = true by decide)
  have p1 := Offset.val_ofInt (show offsetOk 1 = true by decide)
  have a0 : Casm.addr s.ap 0 = some s.ap := by rw [addr_eq (by omega)]; congr 1
  refine .mk (o := ⟨Felt.ofNat' s.fp, Felt.ofNat' (s.pc + 2), Felt.ofInt k, some (Felt.ofInt k)⟩) f0 hd ?_
    (dstA := s.ap) (op0A := s.ap + 1) (op1A := s.pc + 1) ?_ ?_ h0 h1 ?_ im ?_ ?_ ?_ ?_ ?_
  all_goals simp [callInstr, Instr.repr, DerefOrImm.toRes, ResOperand.desc, mkInstruction,
    extensionHolds, z0, p1, a0, Registers.base, op1Address, op1AddressOf, addr_pc_one, vmRes,
    computeRes, opcodeHolds, nextPc, nextAp, nextFp, Instruction.size]

end HairyCairoSpec.Target
