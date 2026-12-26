import CairoVM.Execution.Dispatch
import HairyCairoSpec.Casm.Deterministic
import VMAgreement.Blake
import VMAgreement.Flat
import VMAgreement.Packed

/-!
# Every step of cairo-vm-lean is a step of `Casm`

`step_flat` covers the whole dispatcher of cairo-vm-lean: ordinary instructions with deduced operands, both
Blake2s instructions and packed arithmetic. The flat memory holds the cells that are assigned *after* the
step. The conditions on the placement are in `Fits`. `Conditions` shows that each of them is needed.
-/

namespace VMAgreement

open HairyCairoSpec
open CairoVM (Address MemoryView Store Value DecodedInstruction MachineState ExecutionProfile)
open CairoVM.Execution
open CairoVM.Execution.Base (RegistersValid Offset FieldOffset ValueOffset Advances Op1At OperandsIn
  ValueSum ResultRule Asserts FpRule ApRule PcRule Operands registerAddress)

/-- A placement of segments of up to `2 ^ 64` cells. No address is zero, and none wraps around the prime. -/
structure Fits (β : Bases) : Prop where
  positive : ∀ s, 0 < β s
  small : ∀ s, β s + 2 ^ 64 ≤ PRIME

variable {β : Bases}

/-! ## Addresses -/

theorem Fits.loc_lt (fits : Fits β) {a : Address} (h : a.offset < 2 ^ 64) : loc β a < PRIME := by
  have := fits.small a.segment
  unfold loc
  omega

theorem Fits.loc_val (fits : Fits β) {a : Address} (h : a.offset < 2 ^ 64) :
    (val β (.relocatable a)).val = loc β a := by
  change (Felt.ofNat' (loc β a)).val = _
  rw [Felt.val_ofNat', Nat.mod_eq_of_lt (fits.loc_lt h)]

theorem Fits.zero_iff (fits : Fits β) {v : Value} (valid : v.Valid64) : val β v = 0 ↔ v = .felt 0 := by
  cases v with
  | felt x => exact ⟨fun h => congrArg Value.felt h, fun h => Value.felt.inj h⟩
  | relocatable a =>
    refine ⟨fun h => ?_, nofun⟩
    have eq := fits.loc_val (a := a) valid.2.2
    rw [h] at eq
    have := fits.positive a.segment
    have : loc β a = 0 := eq.symm
    unfold loc at this
    omega

theorem addr_offset {a b : Address} {k : Int} (h : Offset a k b) :
    Casm.addr (loc β a) k = some (loc β b) := by
  obtain ⟨-, low, -, rfl⟩ := h
  rw [Casm.addr_eq (by unfold loc; omega)]
  unfold loc
  simp only [Option.some.injEq]
  omega

/-- Moving an address by a field element moves the flat address by it, modulo the prime. -/
theorem loc_field {a b : Address} {x : HairyCairoSpec.Felt} (h : FieldOffset a x b) :
    loc β b % PRIME = (loc β a + x.val) % PRIME := by
  obtain ⟨-, -, rfl⟩ := h
  have eq : (Fin.ofNat CairoVM.feltModulus a.offset + (show CairoVM.Felt from x)).val =
      (a.offset % PRIME + x.val) % PRIME := Felt.val_add (Felt.ofNat' a.offset) x
  change (β a.segment + (Fin.ofNat CairoVM.feltModulus a.offset + (show CairoVM.Felt from x)).val) % PRIME =
    (β a.segment + a.offset + x.val) % PRIME
  rw [eq, Nat.add_mod_mod, ← Nat.add_assoc, Nat.add_mod, Nat.add_mod (β a.segment), Nat.mod_mod,
    ← Nat.add_mod (β a.segment), ← Nat.add_mod]

theorem Fits.loc_move (fits : Fits β) {a b : Address} {x : HairyCairoSpec.Felt} (h : FieldOffset a x b) :
    (loc β a + x.val) % PRIME = loc β b := by
  rw [← loc_field h, Nat.mod_eq_of_lt (fits.loc_lt (by obtain ⟨-, small, rfl⟩ := h; exact small))]

theorem val_move {a b : Address} {x : HairyCairoSpec.Felt} (h : FieldOffset a x b) :
    val β (.relocatable b) = val β (.relocatable a) + x := by
  apply Fin.ext
  change (Felt.ofNat' (loc β b)).val = (Felt.ofNat' (loc β a) + x).val
  rw [Felt.val_add, Felt.val_ofNat', Felt.val_ofNat', loc_field h, Nat.mod_add_mod]

theorem loc_advance {r : CairoVM.Registers} {i : DecodedInstruction} {b : Address} (h : Advances r i b) :
    loc β b = loc β r.pc + i.size := by
  obtain ⟨-, -, rfl⟩ := h
  exact (Nat.add_assoc ..).symm

theorem val_sum {x y z : Value} (h : ValueSum x y z) : val β z = val β x + val β y := by
  cases x <;> cases y
  case felt.felt => cases h; rfl
  case felt.relocatable =>
    obtain ⟨b, move, rfl⟩ := h
    rw [val_move move]
    exact add_comm (G := ZMod CairoVM.feltModulus) _ _
  case relocatable.felt =>
    obtain ⟨b, move, rfl⟩ := h
    exact val_move move
  case relocatable.relocatable => exact h.elim

/-! ## One instruction -/

theorem size_instr (i : DecodedInstruction) : (instr i).size = i.size := by
  cases h : i.op1Addr <;> simp [instr, Casm.Instruction.size, DecodedInstruction.size, h]

/-- Flat operands. -/
def flatOps (β : Bases) (o : Operands) (res : Option Value) : Casm.Operands :=
  ⟨val β o.dst, val β o.op0, val β o.op1, res.map (val β)⟩

/-- What a step does to the frame pointer, on the final memory `m`. The flat value `x` is the one of
`Casm.Step`. It can differ from the frame pointer of cairo-vm-lean only after a `ret`. -/
inductive Frame (β : Bases) (m : MemoryView) (s t : CairoVM.Registers) (x : Nat) : Prop where
  /-- Any other instruction. -/
  | keep (same : t.fp = s.fp) (flat : x = loc β t.fpAddr)
  /-- A `call` saves the old frame pointer under the new one. -/
  | call (low : 2 ≤ t.fp) (saved : m ⟨1, t.fp - 2⟩ = some (.relocatable s.fpAddr)) (flat : x = loc β t.fpAddr)
  /-- A `ret` jumps to the address in `[fp - 1]`, and `Casm.Step` takes the whole value of `[fp - 2]`. -/
  | ret (d : Value) (saved : m ⟨1, s.fp - 2⟩ = some d) (back : m ⟨1, s.fp - 1⟩ = some (.relocatable t.pc))
      (flat : x = (val β d).val) (offset : ∀ a, d = .relocatable a → t.fp = a.offset)

theorem strict_instr {i : DecodedInstruction} (valid : i.Valid) : Strict (instr i) :=
  (valid_iff (wellFormed_instr valid)).mp (by rwa [back_instr])

section Rules

variable {r t : CairoVM.Registers} {i : DecodedInstruction} {o : Operands} {res : Option Value}

theorem op1_flat (fits : Fits β) {a : Address} (valid : o.op0.Valid64) (h : Op1At r i o.op0 a) :
    Casm.op1Address (instr i) (regs β r) (val β o.op0) = some (loc β a) := by
  unfold Casm.op1Address Casm.op1AddressOf
  cases src : i.op1Addr <;> simp only [Op1At, src] at h <;> simp only [instr, src]
  · obtain ⟨b, eq, off⟩ := h
    rw [eq] at valid
    rw [eq, fits.loc_val valid.2.2]
    exact addr_offset off
  · exact addr_offset h.2
  · exact addr_offset h
  · exact addr_offset h

theorem res_flat (h : ResultRule i o res) :
    res.map (val β) = Casm.computeRes (instr i).res (val β o.op0) (val β o.op1) := by
  unfold ResultRule at h
  cases kind : i.res <;> simp only [kind] at h <;> simp only [instr, kind, Casm.computeRes]
  · rw [h]; rfl
  · obtain ⟨v, sum, rfl⟩ := h
    exact congrArg some (val_sum sum)
  · obtain ⟨a, b, ha, hb, rfl⟩ := h
    rw [ha, hb]
    rfl
  · rw [h]; rfl

theorem pc_flat (fits : Fits β) (valid : RegistersValid t) (dst : o.dst.Valid64) (h : PcRule r i o res t.pc) :
    Casm.nextPc (instr i) (regs β r) (flatOps β o res) = some (loc β t.pc) := by
  unfold PcRule at h
  unfold Casm.nextPc
  cases kind : i.pcUpdate <;> simp only [kind] at h <;> simp only [instr, kind]
  · rw [loc_advance h, ← size_instr]; rfl
  · subst h
    exact congrArg some (fits.loc_val valid.1.2.2)
  · obtain ⟨x, rfl, move⟩ := h
    exact congrArg some (fits.loc_move move)
  · refine congrArg some ?_
    rcases h with ⟨zero, adv⟩ | ⟨ne, move⟩
    · rw [if_pos (show (flatOps β o res).dst = 0 from (fits.zero_iff dst).mpr zero), loc_advance adv,
        ← size_instr]
      rfl
    · rw [if_neg (show ¬ (flatOps β o res).dst = 0 from fun e => ne ((fits.zero_iff dst).mp e))]
      cases op : o.op1 with
      | relocatable => rw [op] at move; exact move.elim
      | felt x =>
        rw [op] at move
        simp only [flatOps, op]
        exact fits.loc_move move

theorem ap_flat (fits : Fits β) (h : ApRule r i res t.ap) :
    Casm.nextAp (instr i) (regs β r) (flatOps β o res) = some (loc β t.apAddr) := by
  unfold ApRule at h
  unfold Casm.nextAp
  cases kind : i.apUpdate <;> simp only [kind] at h <;> simp only [instr, kind]
  · simp only [loc, regs, CairoVM.Registers.apAddr, h]
  · obtain ⟨v, b, rfl, move, eq⟩ := h
    cases v with
    | relocatable => exact move.elim
    | felt x =>
      have seg : b = t.apAddr := by
        obtain ⟨-, -, rfl⟩ := move
        exact congrArg (Address.mk 1) eq.symm
      exact congrArg some (seg ▸ fits.loc_move move)
  · simp only [loc, regs, CairoVM.Registers.apAddr, h.1, Nat.add_assoc]
  · simp only [loc, regs, CairoVM.Registers.apAddr, h.1, Nat.add_assoc]

theorem asserts_flat (h : Asserts r i o res) :
    Casm.opcodeHolds (instr i) (regs β r) (flatOps β o res) := by
  unfold Asserts at h
  unfold Casm.opcodeHolds
  cases kind : i.opcode <;> simp only [kind] at h <;> simp only [instr, kind]
  · obtain ⟨b, adv, op0, dst⟩ := h
    simp only [flatOps, op0, dst]
    refine ⟨rfl, ?_⟩
    change Felt.ofNat' (loc β b) = _
    rw [loc_advance adv, ← size_instr]
    rfl
  · rw [h]; rfl

theorem frame_flat {m : Store} (valid : i.Valid) (ops : OperandsIn m r i o) (rule : ResultRule i o res ∨ i.opcode ≠ .ret)
    (asserts : Asserts r i o res) (fp : FpRule r i o.dst t.fp) (pc : PcRule r i o res t.pc) :
    Frame β m.read r t (Casm.nextFp (instr i) (regs β r) (flatOps β o res)) := by
  obtain ⟨ad, a0, a1, offD, -, readD, -, off1, read1⟩ := ops
  have strict := strict_instr valid
  unfold FpRule DecodedInstruction.fpUpdate at fp
  unfold Casm.nextFp
  cases kind : i.opcode <;> simp only [kind] at fp
  · have kind' : (instr i).opcode = .nop := by simp only [instr, kind]
    simp only [kind']; exact .keep fp (by rw [CairoVM.Registers.fpAddr, fp]; rfl)
  · have kind' : (instr i).opcode = .call := by simp only [instr, kind]
    obtain ⟨off0, -, reg, -⟩ := strict.call kind'
    simp only [kind']
    have base : registerAddress r i.dstRegister = r.apAddr := by
      cases h : i.dstRegister
      · rfl
      · simp [instr, h] at reg
    have zero : i.off0 = 0 := off0
    rw [base, zero] at offD
    obtain ⟨-, -, -, rfl⟩ := offD
    simp only [Asserts, kind] at asserts
    obtain ⟨-, -, -, dst⟩ := asserts
    refine .call (by omega) ?_ (by simp only [regs, loc, CairoVM.Registers.fpAddr, CairoVM.Registers.apAddr, fp.1, Nat.add_assoc])
    rw [← dst, ← readD, fp.1]
    simp [CairoVM.Registers.apAddr]
  · have kind' : (instr i).opcode = .ret := by simp only [instr, kind]
    obtain ⟨off0, off2, reg, src, kindRes, jump⟩ := strict.ret kind'
    simp only [kind']
    have base : registerAddress r i.dstRegister = r.fpAddr := by
      cases h : i.dstRegister
      · simp [instr, h] at reg
      · rfl
    have two : i.off0 = -2 := off0
    have one : i.off2 = -1 := off2
    have src' : i.op1Addr = .fp := by cases h : i.op1Addr <;> simp [instr, h] at src ⊢
    have res' : i.res = .op1 := by cases h : i.res <;> simp [instr, h] at kindRes ⊢
    have jump' : i.pcUpdate = .jump := by cases h : i.pcUpdate <;> simp [instr, h] at jump ⊢
    rw [base, two] at offD
    simp only [Op1At, src', one] at off1
    obtain ⟨-, lowD, -, rfl⟩ := offD
    obtain ⟨-, low1, -, rfl⟩ := off1
    have rule := rule.resolve_right (fun h => h kind)
    simp only [ResultRule, res'] at rule
    simp only [PcRule, jump', rule, Option.some.injEq] at pc
    simp only [CairoVM.Registers.fpAddr] at readD read1 lowD low1
    refine .ret o.dst ?_ ?_ rfl ?_
    · rw [← readD]; congr 2; omega
    · rw [← pc, ← read1]; congr 2; omega
    · rintro a eq
      rw [eq] at fp
      exact fp
  · have kind' : (instr i).opcode = .assertEq := by simp only [instr, kind]
    simp only [kind']; exact .keep fp (by rw [CairoVM.Registers.fpAddr, fp]; rfl)

end Rules

/-- The common part of all instructions. `extra` is the clause of the opcode extension. -/
theorem lift (fits : Fits β) {m : Store} {mem : Casm.Memory} (cover : Covers β m.read mem)
    {r t : CairoVM.Registers} {w : HairyCairoSpec.Felt} {i : DecodedInstruction} {o : Operands} {res : Option Value}
    (word : m.read r.pc = some (.felt w)) (valid : i.Valid) (enc : i.encode = w.val)
    (ops : OperandsIn m r i o) (rule : ResultRule i o res ∨ i.opcode ≠ .ret)
    (value : res.map (val β) = Casm.vmRes (instr i).opcodeExtension (instr i).res (flatOps β o res))
    (extra : Casm.extensionHolds mem (instr i) (regs β r) (flatOps β o res))
    (after : RegistersValid t) (asserts : Asserts r i o res) (fp : FpRule r i o.dst t.fp)
    (ap : ApRule r i res t.ap) (pc : PcRule r i o res t.pc) :
    ∃ x, Casm.Step mem (regs β r) ⟨loc β t.pc, loc β t.apAddr, x⟩ ∧ Frame β m.read r t x := by
  refine ⟨_, ?_, frame_flat valid ops rule asserts fp pc⟩
  obtain ⟨ad, a0, a1, offD, off0, readD, read0, off1, read1⟩ := ops
  have dec := ((decode_iff w.val (instr i)).mp ⟨i, (CairoVM.decodeInstruction_ok_iff ..).mpr ⟨valid, enc⟩, rfl⟩).1
  refine .mk (o := flatOps β o res) (cover _ _ word) dec extra (dstA := loc β ad) (op0A := loc β a0) ?_ ?_
    (cover _ _ readD) (cover _ _ read0) (op1_flat fits (Store.valid_of_read read0).2 off1) (cover _ _ read1)
    value (asserts_flat asserts) (pc_flat fits after (Store.valid_of_read readD).2 pc) (ap_flat fits ap) rfl
  · rw [← addr_offset offD]
    cases h : i.dstRegister <;> simp only [instr, h] <;> rfl
  · rw [← addr_offset off0]
    cases h : i.op0Register <;> simp only [instr, h] <;> rfl

/-! ## The dispatcher -/

theorem Covers.mono {small big : MemoryView} {mem : Casm.Memory} (cover : Covers β big mem)
    (le : big.Extends small) : Covers β small mem := fun a v h => cover a v (le h)

/-- An ordinary step with assigned operands. -/
theorem base_flat (fits : Fits β) {p : ExecutionProfile} {s t : MachineState Store} {mem : Casm.Memory}
    (step : Base.Transition p s t) (cover : Covers β s.memory.read mem) :
    ∃ x, Casm.Step mem (regs β s.regs) ⟨loc β t.regs.pc, loc β t.regs.apAddr, x⟩ ∧
      Frame β s.memory.read s.regs t.regs x := by
  have after := Base.transition_registers_valid step
  obtain ⟨-, -, w, i, o, res, word, valid, enc, stone, -, ops, rule, asserts, fp, ap, pc⟩ := step
  have ext : (instr i).opcodeExtension = .stone := by simp only [instr, stone]
  exact lift fits cover word valid enc ops (.inl rule) (by rw [ext]; exact res_flat rule)
    (by unfold Casm.extensionHolds; rw [ext]; trivial) after asserts fp ap pc

theorem regular_valid {r t : CairoVM.Registers} {i : DecodedInstruction} {o : Operands}
    {res : Option Value} (before : RegistersValid r) (pcs : i.pcUpdate = .regular)
    (aps : i.apUpdate = .regular ∨ i.apUpdate = .add1) (fps : i.fpUpdate = .regular)
    (fp : FpRule r i o.dst t.fp) (ap : ApRule r i res t.ap) (pc : PcRule r i o res t.pc) :
    RegistersValid t := by
  simp only [PcRule, pcs] at pc
  simp only [FpRule, fps] at fp
  refine ⟨?_, ?_, fp ▸ before.2.2⟩
  · obtain ⟨⟨a, b, -⟩, c, eq⟩ := pc
    rw [← eq]
    exact ⟨a, b, c⟩
  · rcases aps with h | h <;> simp only [ApRule, h] at ap
    · exact ap ▸ before.2.1
    · exact ap.2

/-- A packed operation. -/
theorem packed_flat (fits : Fits β) {p : ExecutionProfile} {s t : MachineState Store} {mem : Casm.Memory}
    (step : QM31.Transition p s t) (cover : Covers β t.memory.read mem) :
    ∃ x, Casm.Step mem (regs β s.regs) ⟨loc β t.regs.pc, loc β t.regs.apAddr, x⟩ ∧
      Frame β t.memory.read s.regs t.regs x := by
  obtain ⟨before, -, le, w, i, op, o, res, word, valid, enc, tag, selects, ops, eqn, asserts, fp, ap, pc, -⟩ := step
  obtain ⟨assertEq, notOp0, -, pcs, aps, fps⟩ := QM31.valid_flags valid tag
  have ext : (instr i).opcodeExtension = .qm31 := by simp only [instr, tag]
  have eq : res = o.dst := by
    simp only [Asserts, assertEq, Option.some.injEq] at asserts
    exact asserts
  subst eq
  have updates := ((strict_instr valid).packed ext)
  refine lift fits cover (le word) valid enc ops (.inr (by simp [assertEq])) (by rw [ext]; rfl) ?_
    (regular_valid before pcs aps fps fp ap pc) asserts fp ap pc
  unfold Casm.extensionHolds
  rw [ext]
  refine ⟨updates.2.2.2, updates.2.2.1, updates.2.1, ?_⟩
  obtain ⟨x, y, hx, hy, hz⟩ := id eqn
  have flat0 : val β o.op0 = CairoVM.Execution.QM31.pack x := by rw [hx]; rfl
  have flat1 : val β o.op1 = CairoVM.Execution.QM31.pack y := by rw [hy]; rfl
  have flatD : val β o.dst = CairoVM.Execution.QM31.pack (op.spec x y) := by rw [hz]; rfl
  change Casm.Packed.Holds (instr i).res (val β o.op0) (val β o.op1) (val β o.dst)
  rw [flat0, flat1, flatD]
  cases op <;> have kind : i.res = _ := selects <;> simp only [instr, kind]
  · exact (Packed.packed_iff _ _ _ o.dst).1.mpr ⟨x, y, rfl, rfl, rfl⟩
  · exact (Packed.packed_iff _ _ _ o.dst).2.mpr ⟨x, y, rfl, rfl, rfl⟩

private theorem words_flat (fits : Fits β) {m : Store} {mem : Casm.Memory} (cover : Covers β m.read mem)
    {a : Address} {n : Nat} {ws : Vector UInt32 n} (valid : a.Valid64) (h : CairoVM.Execution.Blake.WordsAt m a ws) :
    Casm.Blake.Words mem (val β (.relocatable a)) (Blake.words ws) := by
  intro j
  have read := cover _ _ (h j).2
  rw [fits.loc_val valid.2.2]
  refine ⟨_, (show loc β a + j.val = loc β (CairoVM.Execution.Blake.atOffset a j) from Nat.add_assoc ..) ▸ read, ?_⟩
  have small : ws[j].toNat < PRIME := Nat.lt_trans ws[j].toNat_lt (by decide)
  change (Felt.ofNat' ws[j].toNat).val = _
  rw [Felt.val_ofNat', Nat.mod_eq_of_lt small]
  simp [Blake.words, Vector.get]

/-- A Blake2s instruction. -/
theorem blake_flat (fits : Fits β) {last : Bool} {s t : MachineState Store} {i : DecodedInstruction}
    {mem : Casm.Memory} (before : RegistersValid s.regs) (fetched : CairoVM.Execution.Blake.Fetched s i)
    (tag : i.opcodeExtension = CairoVM.Execution.Blake.blockExtension last)
    (step : CairoVM.Execution.Blake.DecodedEffect last s t i) (cover : Covers β t.memory.read mem) :
    ∃ x, Casm.Step mem (regs β s.regs) ⟨loc β t.regs.pc, loc β t.regs.apAddr, x⟩ ∧
      Frame β s.memory.read s.regs t.regs x := by
  obtain ⟨w, word, valid, enc⟩ := fetched
  obtain ⟨o, res, ops, block, rule, asserts, fp, ap, pc⟩ := step
  obtain ⟨-, -, -, pcs, aps, fps, -⟩ := CairoVM.Execution.Blake.valid_flags valid tag
  obtain ⟨count, a, b, c, h, msg, hd, h0, h1, readH, readM, readO, le, written, -⟩ := block
  have old := cover.mono le
  have operands := ops
  obtain ⟨_, _, _, _, _, _, read0, _, read1⟩ := operands
  rw [h0] at read0
  rw [h1] at read1
  have ext : (instr i).opcodeExtension = if last then .blake2sFinalize else .blake2s := by
    cases last <;> simp only [instr, tag, CairoVM.Execution.Blake.blockExtension] <;> rfl
  have strict := (strict_instr valid).blake (by rw [ext]; cases last <;> simp)
  have holds : Casm.blakeStep mem (instr i) (regs β s.regs) (flatOps β o res) last := by
    refine ⟨strict.2.2.2, strict.1, strict.2.2.1, strict.2.1.symm, _, old _ _ readO,
      Blake.words h, Blake.words msg, count.toBitVec, ?_, ?_, ?_, ?_⟩
    · simp only [flatOps, h0]
      exact words_flat fits old (Store.valid_of_read read0).2 readH
    · simp only [flatOps, h1]
      exact words_flat fits old (Store.valid_of_read read1).2 readM
    · simp only [flatOps, hd]
      change (Felt.ofNat' count.toNat).val = _
      rw [Felt.val_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans count.toNat_lt (by decide))]
      rfl
    · rw [← Blake.compress_eq, CairoVM.Execution.Blake.compress_eq_spec]
      exact words_flat fits cover (Store.valid_of_read readO).2 written
  refine lift fits old word valid enc ops (.inl rule) ?_ ?_ (regular_valid before pcs aps fps fp ap pc)
    asserts fp ap pc
  · rw [ext]; cases last <;> exact res_flat rule
  · unfold Casm.extensionHolds; rw [ext]; cases last <;> exact holds

theorem Frame.mono {small big : MemoryView} {s t : CairoVM.Registers} {x : Nat} (le : big.Extends small)
    (h : Frame β small s t x) : Frame β big s t x := by
  cases h with
  | keep same flat => exact .keep same flat
  | call low saved flat => exact .call low (le saved) flat
  | ret d saved back flat offset => exact .ret d (le saved) (le back) flat offset

theorem dispatch_extends {p : ExecutionProfile} {s t : MachineState Store} (step : Dispatch.LegacyTransition p s t) :
    t.memory.read.Extends s.memory.read := by
  obtain ⟨i, -, -, rule⟩ := step
  cases tag : i.opcodeExtension <;> rw [tag] at rule
  · exact rule.1
  · obtain ⟨-, -, _, -, -, _, _, -, ⟨_, _, _, _, _, _, -, -, -, -, -, -, le, -⟩, -⟩ := rule
    exact le
  · obtain ⟨-, -, _, -, -, _, _, -, ⟨_, _, _, _, _, _, -, -, -, -, -, -, le, -⟩, -⟩ := rule
    exact le
  · exact rule.2.2.1

/-- **Every step of the dispatcher is a step of `Casm`** on every flat memory that covers the store after it. The
program counter and the allocation pointer always agree. `Frame` describes the frame pointer. -/
theorem step_flat (fits : Fits β) {p : ExecutionProfile} {s t : MachineState Store} {mem : Casm.Memory}
    (step : Dispatch.LegacyTransition p s t) (cover : Covers β t.memory.read mem) :
    ∃ x, Casm.Step mem (regs β s.regs) ⟨loc β t.regs.pc, loc β t.regs.apAddr, x⟩ ∧
      Frame β t.memory.read s.regs t.regs x := by
  have le := dispatch_extends step
  obtain ⟨i, -, -, rule⟩ := step
  cases tag : i.opcodeExtension <;> rw [tag] at rule
  · exact base_flat fits rule.2.2 cover
  · obtain ⟨before, -, j, fetched, ext, effect⟩ := rule
    obtain ⟨x, step, frame⟩ := blake_flat (last := false) fits before fetched ext effect cover
    exact ⟨x, step, frame.mono le⟩
  · obtain ⟨before, -, j, fetched, ext, effect⟩ := rule
    obtain ⟨x, step, frame⟩ := blake_flat (last := true) fits before fetched ext effect cover
    exact ⟨x, step, frame.mono le⟩
  · exact packed_flat fits rule cover

/-- If this step is a `ret`, the saved frame pointer is an address in the execution segment. -/
def Returns (m : MemoryView) (s t : CairoVM.Registers) : Prop :=
  m ⟨1, s.fp - 1⟩ = some (.relocatable t.pc) → ∀ d, m ⟨1, s.fp - 2⟩ = some d → ∃ n, d = .relocatable ⟨1, n⟩

theorem Frame.agrees (fits : Fits β) {m : Store} {s t : CairoVM.Registers} {x : Nat}
    (frame : Frame β m.read s t x) (home : Returns m.read s t) : x = loc β t.fpAddr := by
  cases frame with
  | keep _ flat => exact flat
  | call _ _ flat => exact flat
  | ret d saved back flat offset =>
    obtain ⟨n, rfl⟩ := home back d saved
    rw [flat, fits.loc_val (Store.valid_of_read saved).2.2.2, CairoVM.Registers.fpAddr, offset _ rfl]

/-- **The machines agree wherever cairo-vm-lean has a step** and a `ret` stays in the execution segment: its
successor is the one and only successor in `Casm`. -/
theorem step_iff (fits : Fits β) {p : ExecutionProfile} {s t : MachineState Store} {mem : Casm.Memory}
    (step : Dispatch.LegacyTransition p s t) (cover : Covers β t.memory.read mem)
    (home : Returns t.memory.read s.regs t.regs) (u : Casm.Registers) :
    Casm.Step mem (regs β s.regs) u ↔ u = regs β t.regs := by
  obtain ⟨x, flat, frame⟩ := step_flat fits step cover
  cases frame.agrees fits home
  exact ⟨fun other => other.det flat, fun eq => eq ▸ flat⟩

end VMAgreement
