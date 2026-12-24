import HairyCairoSpec.Casm.Step
import CairoVM.Decode.Decoder

/-!
# The two decoders

`decode_iff`: `decodeInstruction` of cairo-vm-lean accepts a word exactly if `Casm.decode` does and the
instruction is `Strict`, and then both read the same instruction. `Strict` is the whole difference.
cairo-vm-lean fixes the operands of `call` and `ret` in the decoder, and the flags of the opcode extensions.
-/

namespace VMAgreement

open HairyCairoSpec
open CairoVM (DecodedInstruction decodeInstruction)

/-- Read an instruction of cairo-vm-lean as one of `Casm`. -/
def instr (i : DecodedInstruction) : Casm.Instruction where
  off0 := ⟨i.offDstBits⟩
  off1 := ⟨i.offOp0Bits⟩
  off2 := ⟨i.offOp1Bits⟩
  dstRegister := match i.dstRegister with | .ap => .ap | .fp => .fp
  op0Register := match i.op0Register with | .ap => .ap | .fp => .fp
  op1Addr := match i.op1Addr with | .op0 => .op0 | .imm => .imm | .fp => .fp | .ap => .ap
  res := match i.res with | .op1 => .op1 | .add => .add | .mul => .mul | .unconstrained => .unconstrained
  pcUpdate := match i.pcUpdate with
    | .regular => .regular | .jump => .jump | .jumpRel => .jumpRel | .jnz => .jnz
  apUpdate := match i.apUpdate with | .regular => .regular | .add => .add | .add1 => .add1 | .add2 => .add2
  opcode := match i.opcode with | .nop => .nop | .call => .call | .ret => .ret | .assertEq => .assertEq
  opcodeExtension := match i.opcodeExtension with
    | .stone => .stone | .blake => .blake2s | .blakeFinalize => .blake2sFinalize | .qm31Operation => .qm31

/-- The way back. Well-formed instructions lose nothing (`instr_back`). -/
def back (j : Casm.Instruction) : DecodedInstruction where
  offDstBits := j.off0.biased
  offOp0Bits := j.off1.biased
  offOp1Bits := j.off2.biased
  dstRegister := match j.dstRegister with | .ap => .ap | .fp => .fp
  op0Register := match j.op0Register with | .ap => .ap | .fp => .fp
  op1Addr := match j.op1Addr with | .op0 => .op0 | .imm => .imm | .fp => .fp | .ap => .ap
  resultFlag := match j.res with | .op1 | .unconstrained => .default | .add => .add | .mul => .mul
  pcUpdate := match j.pcUpdate with
    | .regular => .regular | .jump => .jump | .jumpRel => .jumpRel | .jnz => .jnz
  apFlag := match j.apUpdate with | .regular | .add2 => .default | .add => .add | .add1 => .add1
  opcode := match j.opcode with | .nop => .nop | .call => .call | .ret => .ret | .assertEq => .assertEq
  opcodeExtension := match j.opcodeExtension with
    | .stone => .stone | .blake2s => .blake | .blake2sFinalize => .blakeFinalize | .qm31 => .qm31Operation

/-- What cairo-vm-lean demands of a decoded instruction and `Casm.decode` does not. -/
structure Strict (j : Casm.Instruction) : Prop where
  /-- `call` writes `[ap]` and `[ap + 1]`. -/
  call : j.opcode = .call → j.off0.val = 0 ∧ j.off1.val = 1 ∧ j.dstRegister = .ap ∧ j.op0Register = .ap
  /-- `ret` is `jmp abs [fp - 1]` with the new `fp` in `[fp - 2]`. -/
  ret : j.opcode = .ret → j.off0.val = -2 ∧ j.off2.val = -1 ∧ j.dstRegister = .fp ∧ j.op1Addr = .fp ∧
    j.res = .op1 ∧ j.pcUpdate = .jump
  /-- The flags of a Blake2s instruction. -/
  blake : j.opcodeExtension = .blake2s ∨ j.opcodeExtension = .blake2sFinalize →
    j.opcode = .nop ∧ (j.op1Addr = .fp ∨ j.op1Addr = .ap) ∧ j.res = .op1 ∧ Casm.extUpdates j
  /-- The flags of a packed operation. -/
  packed : j.opcodeExtension = .qm31 →
    (j.res = .add ∨ j.res = .mul) ∧ j.op1Addr ≠ .op0 ∧ j.opcode = .assertEq ∧ Casm.extUpdates j

theorem instr_back {j : Casm.Instruction} (wf : j.WellFormed) : instr (back j) = j := by
  obtain ⟨o0, o1, o2, dr, r0, a1, res, pc, ap, op, ext⟩ := j
  obtain ⟨res', ap'⟩ := wf
  simp only at res' ap'
  simp only [instr, back, DecodedInstruction.res, DecodedInstruction.apUpdate]
  congr 1
  · cases dr <;> rfl
  · cases r0 <;> rfl
  · cases a1 <;> rfl
  · cases res <;> cases pc <;> simp_all
  · cases pc <;> rfl
  · cases ap <;> cases op <;> simp_all
  · cases op <;> rfl
  · cases ext <;> rfl

theorem back_instr (i : DecodedInstruction) : back (instr i) = i := by
  obtain ⟨o0, o1, o2, dr, r0, a1, res, pc, ap, op, ext⟩ := i
  simp only [instr, back, DecodedInstruction.res, DecodedInstruction.apUpdate]
  congr 1
  · cases dr <;> rfl
  · cases r0 <;> rfl
  · cases a1 <;> rfl
  · cases res <;> cases pc <;> rfl
  · cases pc <;> rfl
  · cases ap <;> cases op <;> rfl
  · cases op <;> rfl
  · cases ext <;> rfl

section Codes

variable (j : Casm.Instruction)

/-- The wire fields of `j` in cairo-vm-lean. -/
abbrev wire : CairoVM.Decode.Fields := CairoVM.Decode.fieldsOf (back j)

theorem wire_dst : (wire j).dst.val = j.dstRegister.code := by
  cases h : j.dstRegister <;> simp only [CairoVM.Decode.fieldsOf, back, h] <;> rfl
theorem wire_op0 : (wire j).op0.val = j.op0Register.code := by
  cases h : j.op0Register <;> simp only [CairoVM.Decode.fieldsOf, back, h] <;> rfl
theorem wire_op1 : (wire j).op1.val = j.op1Addr.code := by
  cases h : j.op1Addr <;> simp only [CairoVM.Decode.fieldsOf, back, h] <;> rfl
theorem wire_res : (wire j).res.val = j.res.code := by
  cases h : j.res <;> simp only [CairoVM.Decode.fieldsOf, back, h] <;> rfl
theorem wire_pc : (wire j).pc.val = j.pcUpdate.code := by
  cases h : j.pcUpdate <;> simp only [CairoVM.Decode.fieldsOf, back, h] <;> rfl
theorem wire_ap : (wire j).ap.val = j.apUpdate.code := by
  cases h : j.apUpdate <;> simp only [CairoVM.Decode.fieldsOf, back, h] <;> rfl
theorem wire_opcode : (wire j).opcode.val = j.opcode.code := by
  cases h : j.opcode <;> simp only [CairoVM.Decode.fieldsOf, back, h] <;> rfl
theorem wire_extension : (wire j).extension = j.opcodeExtension.code := by
  cases h : j.opcodeExtension <;> simp only [CairoVM.Decode.fieldsOf, back, h] <;> rfl

/-- The same number. -/
theorem encode_back : (back j).encode = Casm.encode j := by
  have flags : (wire j).flags = j.flags := by
    change (wire j).dst.val + 2 * ((wire j).op0.val + 2 * ((wire j).op1.val + 8 * ((wire j).res.val +
      4 * ((wire j).pc.val + 8 * ((wire j).ap.val + 4 * (wire j).opcode.val))))) = _
    rw [wire_dst, wire_op0, wire_op1, wire_res, wire_pc, wire_ap, wire_opcode]
    rfl
  rw [DecodedInstruction.encode, CairoVM.Decode.Fields.pack_eq, flags, wire_extension]
  change j.off0.biased.val + 2 ^ 16 * j.off1.biased.val + 2 ^ 32 * j.off2.biased.val + _ + _ = _
  unfold Casm.encode
  omega

/-- A biased offset and its value. -/
theorem biased_iff (o : Casm.Offset) (k : Int) : o.val = k ↔ (o.biased.val : Int) = k + 32768 := by
  unfold Casm.Offset.val
  omega

theorem ext_codes (e : Casm.OpcodeExtension) : (e.code = 1 ↔ e = .blake2s) ∧
    (e.code = 2 ↔ e = .blake2sFinalize) ∧ (e.code = 3 ↔ e = .qm31) := by cases e <;> decide
theorem op_codes (o : Casm.Opcode) : (o.code = 0 ↔ o = .nop) ∧ (o.code = 1 ↔ o = .call) ∧
    (o.code = 2 ↔ o = .ret) ∧ (o.code = 4 ↔ o = .assertEq) := by cases o <;> decide
theorem op1_codes (a : Casm.Op1Addr) : (a.code = 0 ↔ a = .op0) ∧ (a.code = 2 ↔ a = .fp) ∧
    (a.code = 4 ↔ a = .ap) := by cases a <;> decide
theorem res_codes (r : Casm.Res) : (r.code = 0 ↔ r = .op1 ∨ r = .unconstrained) ∧
    (r.code = 1 ↔ r = .add) ∧ (r.code = 2 ↔ r = .mul) := by cases r <;> decide
theorem pc_codes (p : Casm.PcUpdate) : (p.code = 0 ↔ p = .regular) ∧ (p.code = 1 ↔ p = .jump) := by
  cases p <;> decide
theorem ap_codes (a : Casm.ApUpdate) : (a.code = 0 ↔ a = .regular ∨ a = .add2) ∧
    (a.code = 2 ↔ a = .add1) := by cases a <;> decide
theorem reg_codes (r : Casm.Register) : (r.code = 0 ↔ r = .ap) ∧ (r.code = 1 ↔ r = .fp) := by
  cases r <;> decide

/-- The rules of the other decoder are `Strict`. -/
theorem valid_iff {j : Casm.Instruction} (wf : j.WellFormed) : (back j).Valid ↔ Strict j := by
  have extension : (wire j).extension < 4 := by rw [wire_extension]; exact j.opcodeExtension.code_lt
  have op1 : CairoVM.Decode.Fields.oneHotOrZero (wire j).op1 := by
    unfold CairoVM.Decode.Fields.oneHotOrZero; rw [wire_op1]; cases j.op1Addr <;> decide
  have pc : CairoVM.Decode.Fields.oneHotOrZero (wire j).pc := by
    unfold CairoVM.Decode.Fields.oneHotOrZero; rw [wire_pc]; cases j.pcUpdate <;> decide
  have opcode : CairoVM.Decode.Fields.oneHotOrZero (wire j).opcode := by
    unfold CairoVM.Decode.Fields.oneHotOrZero; rw [wire_opcode]; cases j.opcode <;> decide
  have result : (wire j).resultOK := by
    unfold CairoVM.Decode.Fields.resultOK
    rw [wire_res, wire_pc]
    have := wf.1
    cases h : j.res <;> cases h' : j.pcUpdate <;> simp_all <;> decide
  have ap : (wire j).apOK := by
    unfold CairoVM.Decode.Fields.apOK
    rw [wire_ap, wire_opcode]
    have := wf.2
    cases h : j.apUpdate <;> cases h' : j.opcode <;> simp_all <;> decide
  have pcs : j.pcUpdate = .regular → j.res ≠ .unconstrained := by
    intro h e; rw [wf.1.mp e] at h; cases h
  have aps : j.opcode ≠ .call → j.apUpdate ≠ .add2 := fun h e => h (wf.2.mp e)
  have blake : (wire j).blakeOK ↔ (j.opcodeExtension = .blake2s ∨ j.opcodeExtension = .blake2sFinalize →
      j.opcode = .nop ∧ (j.op1Addr = .fp ∨ j.op1Addr = .ap) ∧ j.res = .op1 ∧ Casm.extUpdates j) := by
    unfold CairoVM.Decode.Fields.blakeOK Casm.extUpdates
    rw [wire_extension, wire_opcode, wire_op1, wire_res, wire_pc, wire_ap]
    simp only [ext_codes, op_codes, op1_codes, res_codes, pc_codes, ap_codes]
    refine imp_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨op, src, res, pc, ap⟩
      exact ⟨op, src, res.resolve_right (pcs pc), pc,
        ap.imp_left fun h => h.resolve_right (aps (by simp [op]))⟩
    · rintro ⟨op, src, res, pc, ap⟩
      exact ⟨op, src, .inl res, pc, ap.imp_left .inl⟩
  have packed : (wire j).qm31OK ↔ (j.opcodeExtension = .qm31 →
      (j.res = .add ∨ j.res = .mul) ∧ j.op1Addr ≠ .op0 ∧ j.opcode = .assertEq ∧ Casm.extUpdates j) := by
    unfold CairoVM.Decode.Fields.qm31OK Casm.extUpdates
    rw [wire_extension, wire_opcode, wire_op1, wire_res, wire_pc, wire_ap]
    simp only [ext_codes, op_codes, op1_codes, res_codes, pc_codes, ap_codes, ne_eq]
    refine imp_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨res, src, pc, op, ap⟩
      exact ⟨res, src, op, pc, ap.imp_left fun h => h.resolve_right (aps (by simp [op]))⟩
    · rintro ⟨res, src, op, pc, ap⟩
      exact ⟨res, src, pc, op, ap.imp_left .inl⟩
  have offsets : (wire j).offsetsOK ↔
      (j.opcode = .call → j.off0.val = 0 ∧ j.off1.val = 1 ∧ j.dstRegister = .ap ∧ j.op0Register = .ap) ∧
      (j.opcode = .ret → j.off0.val = -2 ∧ j.off2.val = -1 ∧ j.dstRegister = .fp ∧ j.op1Addr = .fp ∧
        j.res = .op1 ∧ j.pcUpdate = .jump) := by
    unfold CairoVM.Decode.Fields.offsetsOK
    rw [wire_opcode, wire_op1, wire_res, wire_pc, wire_dst, wire_op0]
    have o0 : (wire j).off0 = j.off0.biased := rfl
    have o1 : (wire j).off1 = j.off1.biased := rfl
    have o2 : (wire j).off2 = j.off2.biased := rfl
    simp only [op_codes, op1_codes, res_codes, pc_codes, reg_codes, o0, o1, o2, biased_iff]
    refine and_congr (imp_congr_right fun _ => ?_) (imp_congr_right fun _ => ?_)
    · refine and_congr (by omega) (and_congr (by omega) Iff.rfl)
    · refine and_congr (by omega) (and_congr (by omega) (and_congr_right fun _ => and_congr_right fun _ => ?_))
      constructor
      · rintro ⟨res, pc⟩
        exact ⟨res.resolve_right fun e => by simp [wf.1.mp e] at pc, pc⟩
      · exact fun h => ⟨.inl h.1, h.2⟩
  unfold DecodedInstruction.Valid CairoVM.Decode.Fields.WellFormed
  rw [blake, packed, offsets]
  simp only [op1, pc, opcode, result, ap, extension, true_and]
  exact ⟨fun h => ⟨h.2.2.1, h.2.2.2, h.1, h.2.1⟩, fun h => ⟨h.blake, h.packed, h.call, h.ret⟩⟩

theorem wellFormed_instr {i : DecodedInstruction} (valid : i.Valid) : (instr i).WellFormed := by
  obtain ⟨-, -, result, -, -, -, -, update, -⟩ := valid
  have jnz := result.2
  have call := update.2
  clear result update
  obtain ⟨o0, o1, o2, dr, r0, a1, res, pc, ap, op, ext⟩ := i
  constructor
  · cases pc <;> cases res <;>
      first
      | cases (show (1 : Nat) = 0 from jnz rfl)
      | cases (show (2 : Nat) = 0 from jnz rfl)
      | simp [instr, DecodedInstruction.res]
  · cases op <;> cases ap <;>
      first
      | cases (show (1 : Nat) = 0 from call rfl)
      | cases (show (2 : Nat) = 0 from call rfl)
      | simp [instr, DecodedInstruction.apUpdate]

/-- **The decoders differ by `Strict` and nothing else.** -/
theorem decode_iff (w : Nat) (j : Casm.Instruction) :
    (∃ i, decodeInstruction w = .ok i ∧ instr i = j) ↔ Casm.decode w = some j ∧ Strict j := by
  constructor
  · rintro ⟨i, ok, rfl⟩
    obtain ⟨valid, eq⟩ := (CairoVM.decodeInstruction_ok_iff w i).mp ok
    have wf := wellFormed_instr valid
    refine ⟨?_, (valid_iff wf).mp (by rwa [back_instr])⟩
    rw [← eq, ← back_instr i, encode_back, back_instr]
    exact Casm.decode_encode _ wf
  · rintro ⟨dec, strict⟩
    obtain ⟨eq, wf⟩ := Casm.encode_decode dec
    exact ⟨back j, (CairoVM.decodeInstruction_ok_iff w _).mpr ⟨(valid_iff wf).mpr strict,
      (encode_back j).trans eq⟩, instr_back wf⟩

end Codes

/-- For the opcode extensions `Casm` checks the flags in the step. So the two clauses `Strict.blake` and
`Strict.packed` remove no step. `Strict.call` and `Strict.ret` do (`Differences.loose_call`, `loose_ret`). -/
theorem strict_of_step {mem : Casm.Memory} {s t : Casm.Registers} (step : Casm.Step mem s t) :
    ∃ w j, mem s.pc = some w ∧ Casm.decode w.val = some j ∧
      ((j.opcode = .call ∨ j.opcode = .ret) ∨ Strict j) := by
  cases step with
  | @mk w j o _ _ _ fetch dec ext =>
    refine ⟨w, j, fetch, dec, ?_⟩
    by_cases call : j.opcode = .call
    · exact .inl (.inl call)
    by_cases ret : j.opcode = .ret
    · exact .inl (.inr ret)
    refine .inr ⟨fun h => (call h).elim, fun h => (ret h).elim, fun h => ?_, fun h => ?_⟩
    · unfold Casm.extensionHolds at ext
      rcases h with h | h <;>
        · rw [h] at ext
          obtain ⟨updates, op, res, src, -⟩ := ext
          exact ⟨op, src.symm, res, updates⟩
    · unfold Casm.extensionHolds at ext
      rw [h] at ext
      obtain ⟨updates, op, src, holds⟩ := ext
      refine ⟨?_, src, op, updates⟩
      obtain ⟨_, _, _, _, holds⟩ := holds
      cases res : j.res <;> simp_all

end VMAgreement
