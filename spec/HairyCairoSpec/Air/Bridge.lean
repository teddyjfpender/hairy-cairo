import HairyCairoSpec.Air.Step
import HairyCairoSpec.Casm.Access
import HairyCairoSpec.Casm.Deterministic

/-!
# `Casm.Step` and `Air.Step`, one step at a time

`Casm.Step` counts addresses in the natural numbers. `State.of` reduces its registers to the field, and
`Memory.lower` repeats a field memory with period `PRIME`. Then:

* `Step.of_casm`: every step of `Casm.Step` is a step of `Air.Step`, without conditions.
* `Step.to_casm`: the converse, if the word decodes (`Casm.decode`), the instruction gives every
  register a value (`Determined`), no operand lies below address zero (`Above`), and the registers are
  `Narrow` at an extended instruction (`Near`).
* `Step.casm_iff`: the first three conditions are also necessary. Without the last one, some allowed steps
  come from `Casm.Step` and others do not.

A sum that passes `PRIME` needs no condition, because the lowered memory repeats. It matters only if
the registers of `Casm.Step` must be canonical (`Step.to_casm_canonical`). `Air/Controls.lean`
has a counterexample for each condition.
-/

namespace HairyCairoSpec.Air

open HairyCairoSpec.Casm (Offset Registers Instruction addr decode encode)

/-! ## Numbers and field elements -/

/-- Reduce the registers to the field. -/
def State.of (s : Registers) : State := ⟨Felt.ofNat' s.pc, Felt.ofNat' s.ap, Felt.ofNat' s.fp⟩

/-- The canonical representatives. -/
def State.regs (s : State) : Registers := ⟨s.pc.val, s.ap.val, s.fp.val⟩

/-- The field memory at every natural number, repeating with period `PRIME`. It is total. -/
def Memory.lower (m : Memory) : Casm.Memory := fun a => some (m (Felt.ofNat' a))

theorem ofNat'_val (x : Felt) : Felt.ofNat' x.val = x := by
  apply Fin.ext
  rw [Felt.val_ofNat', Nat.mod_eq_of_lt x.isLt]

theorem ofNat'_add (a b : Nat) : Felt.ofNat' (a + b) = Felt.ofNat' a + Felt.ofNat' b := by
  apply Fin.ext
  simp only [Felt.val_add, Felt.val_ofNat', Nat.add_mod_mod, Nat.mod_add_mod]

theorem ofNat'_mod (a : Nat) : Felt.ofNat' (a % PRIME) = Felt.ofNat' a := by
  apply Fin.ext
  simp only [Felt.val_ofNat', Nat.mod_mod]

theorem ofNat'_add_val (a : Nat) (x : Felt) : Felt.ofNat' (a + x.val) = Felt.ofNat' a + x := by
  rw [ofNat'_add, ofNat'_val]

/-- A number at or above zero is the field address. -/
theorem ofNat'_offset {base a : Nat} {off : Int} (h : addr base off = some a) :
    Felt.ofNat' a = Felt.ofNat' base + Felt.ofInt off := by
  unfold addr at h
  simp only at h
  split at h
  · cases h
  · cases h
    apply Fin.ext
    rw [Felt.val_add, Felt.val_ofInt, Felt.val_ofNat', Felt.val_ofNat']
    simp only [PRIME_eq]
    omega

theorem State.of_regs (s : State) : State.of s.regs = s := by
  cases s
  simp [State.of, State.regs, ofNat'_val]

theorem State.base_of (s : Registers) (r : Casm.Register) :
    (State.of s).base r = Felt.ofNat' (s.base r) := by cases r <;> rfl

theorem Memory.lower_at (m : Memory) {base a : Nat} {off : Offset}
    (h : addr base off.val = some a) : m.lower a = some (m.at (Felt.ofNat' base) off) := by
  simp [Memory.lower, Memory.at, ofNat'_offset h]

/-! ## Words -/

/-- The bits of a decoded instruction. -/
def Word.of (i : Instruction) : Word where
  offDst := ⟨i.off0.biased⟩
  offOp0 := ⟨i.off1.biased⟩
  offOp1 := ⟨i.off2.biased⟩
  dstReg := i.dstRegister = .fp
  op0Reg := i.op0Register = .fp
  op1Imm := i.op1Addr = .imm
  op1Fp := i.op1Addr = .fp
  op1Ap := i.op1Addr = .ap
  resAdd := i.res = .add
  resMul := i.res = .mul
  pcJumpAbs := i.pcUpdate = .jump
  pcJumpRel := i.pcUpdate = .jumpRel
  pcJnz := i.pcUpdate = .jnz
  apAdd := i.apUpdate = .add
  apAdd1 := i.apUpdate = .add1
  opcodeCall := i.opcode = .call
  opcodeRet := i.opcode = .ret
  opcodeAssertEq := i.opcode = .assertEq

theorem Word.flags_lt (w : Word) : w.flags < 2 ^ 15 := by
  have b := fun x : Bool => x.toNat_le
  have := b w.dstReg; have := b w.op0Reg; have := b w.op1Imm; have := b w.op1Fp
  have := b w.op1Ap; have := b w.resAdd; have := b w.resMul; have := b w.pcJumpAbs
  have := b w.pcJumpRel; have := b w.pcJnz; have := b w.apAdd; have := b w.apAdd1
  have := b w.opcodeCall; have := b w.opcodeRet; have := b w.opcodeAssertEq
  unfold Word.flags
  omega

theorem Word.toNat_lt (w : Word) : w.toNat < 2 ^ 63 := by
  have := w.flags_lt
  have := w.offDst.isLt; have := w.offOp0.isLt; have := w.offOp1.isLt
  unfold Word.toNat
  omega

/-- A cell holds at most one instruction. -/
theorem Word.toNat_inj {v w : Word} (h : v.toNat = w.toNat) : v = w := by
  have fv := v.flags_lt
  have fw := w.flags_lt
  have := v.offDst.isLt; have := v.offOp0.isLt; have := v.offOp1.isLt
  have := w.offDst.isLt; have := w.offOp0.isLt; have := w.offOp1.isLt
  unfold Word.toNat at h
  have e0 : v.offDst.toNat = w.offDst.toNat := by omega
  have e1 : v.offOp0.toNat = w.offOp0.toNat := by omega
  have e2 : v.offOp1.toNat = w.offOp1.toNat := by omega
  have ef : v.flags = w.flags := by omega
  clear h
  have b := fun x : Bool => x.toNat_le
  have bit : ∀ x y : Bool, x.toNat = y.toNat → x = y := by decide
  obtain ⟨_, _, _, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := v
  obtain ⟨_, _, _, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14⟩ := w
  simp only [Word.flags] at ef
  have := b a0; have := b b0
  have h0 : a0.toNat = b0.toNat := by omega
  have := b a1; have := b b1
  have h1 : a1.toNat = b1.toNat := by omega
  have := b a2; have := b b2
  have h2 : a2.toNat = b2.toNat := by omega
  have := b a3; have := b b3
  have h3 : a3.toNat = b3.toNat := by omega
  have := b a4; have := b b4
  have h4 : a4.toNat = b4.toNat := by omega
  have := b a5; have := b b5
  have h5 : a5.toNat = b5.toNat := by omega
  have := b a6; have := b b6
  have h6 : a6.toNat = b6.toNat := by omega
  have := b a7; have := b b7
  have h7 : a7.toNat = b7.toNat := by omega
  have := b a8; have := b b8
  have h8 : a8.toNat = b8.toNat := by omega
  have := b a9; have := b b9
  have h9 : a9.toNat = b9.toNat := by omega
  have := b a10; have := b b10
  have h10 : a10.toNat = b10.toNat := by omega
  have := b a11; have := b b11
  have h11 : a11.toNat = b11.toNat := by omega
  have := b a12; have := b b12
  have h12 : a12.toNat = b12.toNat := by omega
  have := b a13; have := b b13
  have h13 : a13.toNat = b13.toNat := by omega
  have h14 : a14.toNat = b14.toNat := by omega
  simp only at e0 e1 e2
  rw [BitVec.eq_of_toNat_eq e0, BitVec.eq_of_toNat_eq e1, BitVec.eq_of_toNat_eq e2,
    bit _ _ h0, bit _ _ h1, bit _ _ h2, bit _ _ h3, bit _ _ h4, bit _ _ h5, bit _ _ h6,
    bit _ _ h7, bit _ _ h8, bit _ _ h9, bit _ _ h10, bit _ _ h11, bit _ _ h12, bit _ _ h13,
    bit _ _ h14]

theorem Word.flags_of (i : Instruction) : (Word.of i).flags = i.flags := by
  obtain ⟨_, _, _, d, p, q, r, c, a, o, _⟩ := i
  have hd : (decide (d = .fp)).toNat = d.code := by cases d <;> rfl
  have hp : (decide (p = .fp)).toNat = p.code := by cases p <;> rfl
  have hq : (decide (q = .imm)).toNat + 2 * (decide (q = .fp)).toNat +
      4 * (decide (q = .ap)).toNat = q.code := by cases q <;> rfl
  have hr : (decide (r = .add)).toNat + 2 * (decide (r = .mul)).toNat = r.code := by
    cases r <;> rfl
  have hc : (decide (c = .jump)).toNat + 2 * (decide (c = .jumpRel)).toNat +
      4 * (decide (c = .jnz)).toNat = c.code := by cases c <;> rfl
  have ha : (decide (a = .add)).toNat + 2 * (decide (a = .add1)).toNat = a.code := by
    cases a <;> rfl
  have ho : (decide (o = .call)).toNat + 2 * (decide (o = .ret)).toNat +
      4 * (decide (o = .assertEq)).toNat = o.code := by cases o <;> rfl
  simp only [Word.flags, Word.of, Instruction.flags]
  omega

/-- Both encodings give the same number. -/
theorem Word.toNat_of {i : Instruction} (stone : i.opcodeExtension = .stone) :
    (Word.of i).toNat = encode i := by
  have h0 : (Word.of i).offDst.toNat = i.off0.biased.val := rfl
  have h1 : (Word.of i).offOp0.toNat = i.off1.biased.val := rfl
  have h2 : (Word.of i).offOp1.toNat = i.off2.biased.val := rfl
  simp only [Word.toNat, Word.flags_of, h0, h1, h2, encode, stone, Casm.OpcodeExtension.code]
  omega

/-- A decoded cell holds exactly the bits of its instruction. -/
theorem Word.eq_of {x : Felt} {i : Instruction} {w : Word} (dec : decode x.val = some i)
    (fetch : x = Felt.ofNat' w.toNat) : i.opcodeExtension = .stone ∧ w = Word.of i := by
  have lt := w.toNat_lt
  have val : x.val = w.toNat := by
    rw [fetch, Felt.val_ofNat', Nat.mod_eq_of_lt (by rw [PRIME_eq]; omega)]
  have enc := (Casm.encode_decode dec).1
  have stone : i.opcodeExtension = .stone := by
    have := i.off0.biased.isLt; have := i.off1.biased.isLt; have := i.off2.biased.isLt
    have := i.flags_lt
    unfold encode at enc
    generalize he : i.opcodeExtension = e at *
    cases e <;> simp only [Casm.OpcodeExtension.code] at enc <;> first | rfl | omega
  exact ⟨stone, toNat_inj (by rw [toNat_of stone, enc, val])⟩

/-! ## The parts of a well-formed instruction -/

theorem Word.dst_of (i : Instruction) (m : Memory) (s : State) :
    (Word.of i).dst m s = m.at (s.base i.dstRegister) i.off0 := by
  unfold Word.dst Word.of
  cases i.dstRegister <;> rfl

theorem Word.op0_of (i : Instruction) (m : Memory) (s : State) :
    (Word.of i).op0 m s = m.at (s.base i.op0Register) i.off1 := by
  unfold Word.op0 Word.of
  cases i.op0Register <;> rfl

theorem Word.op1_of (i : Instruction) (m : Memory) (s : State) :
    (Word.of i).op1 m s = some (operand1 m i s) := by
  simp only [Word.op1, Word.op0_of, operand1]
  unfold Word.of
  cases i.op1Addr <;> rfl

/-- The operands that `Casm.Step` reads, from field addresses. -/
def operands (m : Memory) (i : Instruction) (s : State) : Casm.Operands where
  dst := m.at (s.base i.dstRegister) i.off0
  op0 := m.at (s.base i.op0Register) i.off1
  op1 := operand1 m i s
  res := Casm.computeRes i.res (m.at (s.base i.op0Register) i.off1) (operand1 m i s)

theorem Word.res_of {i : Instruction} (wf : i.WellFormed) (m : Memory) (s : State) :
    (Word.of i).res m s = (operands m i s).res := by
  have w := wf.1
  simp only [Word.res, Word.resAux, Word.op0_of, Word.op1_of, operands]
  unfold Word.of
  cases hr : i.res <;> cases hp : i.pcUpdate <;> simp_all [Casm.computeRes]

theorem Word.size_of (i : Instruction) : (Word.of i).size = Felt.ofNat' i.size := by
  unfold Word.size Word.of Instruction.size
  cases i.op1Addr <;> rfl

theorem Word.nextPc_of {i : Instruction} (wf : i.WellFormed) (m : Memory) (s : Registers) :
    (Word.of i).nextPc m (.of s) =
      (Casm.nextPc i s (operands m i (.of s))).map Felt.ofNat' := by
  simp only [Word.nextPc, Word.res_of wf, Word.size_of, Word.dst_of, Word.op1_of]
  unfold Word.of Casm.nextPc
  cases i.pcUpdate
  · simp [State.of, ofNat'_add]
  · cases h : (operands m i (.of s)).res <;> simp [ofNat'_val]
  · cases h : (operands m i (.of s)).res <;> simp [State.of, ofNat'_mod, ofNat'_add_val]
  · have pc : (State.of s).pc = Felt.ofNat' s.pc := rfl
    by_cases h : m.at ((State.of s).base i.dstRegister) i.off0 = 0 <;>
      simp [operands, h, pc, ofNat'_mod, ofNat'_val, ofNat'_add]

theorem Word.nextAp_of {i : Instruction} (wf : i.WellFormed) (m : Memory) (s : Registers) :
    (Word.of i).nextAp m (.of s) =
      (Casm.nextAp i s (operands m i (.of s))).map Felt.ofNat' := by
  have w := wf.2
  have one : Felt.ofNat' 1 = 1 := rfl
  have two : Felt.ofNat' 2 = 2 := rfl
  simp only [Word.nextAp, Word.nextApAux, Word.res_of wf]
  unfold Word.of Casm.nextAp
  cases ho : i.opcode <;> cases ha : i.apUpdate <;>
    cases h : (operands m i (.of s)).res <;>
    simp_all [State.of, ofNat'_mod, ofNat'_val, ofNat'_add]

theorem Word.nextFp_of (i : Instruction) (m : Memory) (s : Registers) :
    (Word.of i).nextFp m (.of s) =
      some (Felt.ofNat' (Casm.nextFp i s (operands m i (.of s)))) := by
  have two : Felt.ofNat' 2 = 2 := rfl
  simp only [Word.nextFp, Word.dst_of]
  unfold Word.of Casm.nextFp
  cases i.opcode <;> simp [State.of, ofNat'_add, ofNat'_val, operands, two]

/-- Only a comparison with an undefined result is stricter in `Casm.Step`. -/
theorem Word.asserts_of {i : Instruction} (wf : i.WellFormed) (m : Memory) (s : Registers) :
    (Word.of i).Asserts m (.of s) ↔ Casm.opcodeHolds i s (operands m i (.of s)) ∨
      (i.opcode = .assertEq ∧ i.pcUpdate = .jnz) := by
  have w := wf.1
  simp only [Word.Asserts, Word.dst_of, Word.op0_of, Word.res_of wf, Word.size_of]
  unfold Word.of Casm.opcodeHolds
  cases ho : i.opcode
  · simp
  · cases hr : i.res <;> cases hp : i.pcUpdate <;>
      simp_all [operands, Casm.computeRes, Agrees]
  · simp [operands, State.of, ofNat'_add, and_comm]
  · simp

/-! ## The conditions -/

/-- The instruction gives every register and assertion a value. Well-formed words exist without
this: a conditional jump has no result, so it cannot use one. -/
def Determined (i : Instruction) : Prop :=
  i.pcUpdate = .jnz → i.opcode ≠ .assertEq ∧ i.apUpdate ≠ .add

instance (i : Instruction) : Decidable (Determined i) := by unfold Determined; infer_instance

/-- At an extended instruction the registers are `Narrow`. Nothing is asked of the original ones. -/
def Near (i : Instruction) (s : Registers) : Prop := i.opcodeExtension ≠ .stone → (State.of s).Narrow

instance (i : Instruction) (s : Registers) : Decidable (Near i s) := by unfold Near; infer_instance

theorem Near.of_lt {i : Instruction} {s : Registers} (ap : s.ap < 2 ^ 29) (fp : s.fp < 2 ^ 29) :
    Near i s := by
  have big : (2 : Nat) ^ 29 < PRIME := by rw [PRIME_eq]; decide
  intro _
  simp only [State.Narrow, State.of, Felt.val_ofNat']
  rw [Nat.mod_eq_of_lt (Nat.lt_trans ap big), Nat.mod_eq_of_lt (Nat.lt_trans fp big)]
  exact ⟨ap, fp⟩

/-- No operand address lies below zero. The last clause matters for `[[ap + a] + b]` with a pointer that
the prover may choose. -/
structure Above (m : Memory) (i : Instruction) (s : Registers) : Prop where
  /-- Destination. -/
  dst : 0 ≤ (s.base i.dstRegister : Int) + i.off0.val
  /-- First operand. -/
  op0 : 0 ≤ (s.base i.op0Register : Int) + i.off1.val
  /-- Second operand. -/
  op1 : 0 ≤ (match i.op1Addr with
    | .imm => (s.pc : Int)
    | .ap => s.ap
    | .fp => s.fp
    | .op0 => (m.at ((State.of s).base i.op0Register) i.off1).val) + i.off2.val

theorem Above.op1Address {m : Memory} {i : Instruction} {s : Registers} (h : Above m i s) :
    ∃ a, Casm.op1Address i s (operands m i (.of s)).op0 = some a ∧
      m.lower a = some (operand1 m i (.of s)) := by
  have h1 := h.op1
  unfold Casm.op1Address Casm.op1AddressOf operand1
  cases hq : i.op1Addr <;> simp only [hq] at h1 ⊢
  · exact ⟨_, Casm.addr_eq h1, Memory.lower_at m (Casm.addr_eq h1)⟩
  · exact ⟨_, Casm.addr_eq h1, Memory.lower_at m (Casm.addr_eq h1)⟩
  · exact ⟨_, Casm.addr_eq h1, Memory.lower_at m (Casm.addr_eq h1)⟩
  · exact ⟨_, Casm.addr_eq h1, by
      simpa [ofNat'_val, operands] using Memory.lower_at m (Casm.addr_eq h1)⟩

/-! ## The extensions -/

theorem words_iff (m : Memory) (p : Felt) {n : Nat} (ws : Vector Casm.Blake.Word n) :
    Casm.Blake.Words m.lower p ws ↔ Words m p ws := by
  simp only [Casm.Blake.Words, Words, Memory.lower, Option.some.injEq, exists_eq_left',
    ofNat'_add, ofNat'_val]

theorem blake_iff (m : Memory) (i : Instruction) (s : Registers) (last : Bool)
    {o : Casm.Operands} (dst : o.dst = (operands m i (.of s)).dst)
    (op0 : o.op0 = (operands m i (.of s)).op0) (op1 : o.op1 = (operands m i (.of s)).op1) :
    Casm.blakeStep m.lower i s o last ↔ Casm.extUpdates i ∧ Blake m i (.of s) last := by
  have cell : m.lower s.ap = some (m (State.of s).ap) := rfl
  simp only [Casm.blakeStep, Blake, Casm.Blake.Holds, words_iff, cell, Option.some.injEq,
    exists_eq_left', dst, op0, op1, operands]

theorem extension_iff {m : Memory} {i : Instruction} {s : Registers}
    (not : i.opcodeExtension ≠ .stone)
    {o : Casm.Operands} (dst : o.dst = (operands m i (.of s)).dst)
    (op0 : o.op0 = (operands m i (.of s)).op0) (op1 : o.op1 = (operands m i (.of s)).op1) :
    Casm.extensionHolds m.lower i s o ↔ Casm.extUpdates i ∧ Extension m i (.of s) := by
  unfold Casm.extensionHolds Extension
  cases h : i.opcodeExtension
  · exact (not h).elim
  · simp only [blake_iff m i s false dst op0 op1]
  · simp only [blake_iff m i s true dst op0 op1]
  · simp only [dst, op0, op1, operands]

/-- Every step of an extended instruction updates the registers in the same simple way. -/
theorem extended_of {i : Instruction} (upd : Casm.extUpdates i)
    (op : i.opcode ≠ .call ∧ i.opcode ≠ .ret) (s : Registers) (o : Casm.Operands) :
    ∃ t, Casm.nextPc i s o = some t.pc ∧ Casm.nextAp i s o = some t.ap ∧
      Casm.nextFp i s o = t.fp ∧ State.of t = extended i (.of s) := by
  have one : Felt.ofNat' 1 = 1 := rfl
  have zero : ∀ x : Felt, x + 0 = x := Fin.add_zero
  obtain ⟨pc, ap⟩ := upd
  refine ⟨⟨s.pc + i.size, if i.apUpdate = .add1 then s.ap + 1 else s.ap, s.fp⟩, ?_, ?_, ?_, ?_⟩
  · simp [Casm.nextPc, pc]
  · rcases ap with h | h <;> simp [Casm.nextAp, h]
  · unfold Casm.nextFp
    cases h : i.opcode <;> simp_all
  · rcases ap with h | h <;> simp [State.of, extended, h, ofNat'_add, one, zero]

theorem Extension.opcode {m : Memory} {i : Instruction} {s : State} (h : Extension m i s) :
    i.opcodeExtension ≠ .stone ∧ i.opcode ≠ .call ∧ i.opcode ≠ .ret := by
  unfold Extension at h
  cases e : i.opcodeExtension <;> simp only [e] at h
  · simp [h.1]
  · simp [h.1]
  · simp [h.1]

/-! ## One step -/

/-- What a step of `Casm.Step` reads in a lowered memory. -/
theorem operands_eq {m : Memory} {i : Instruction} {s : Registers} {o : Casm.Operands}
    {dstA op0A op1A : Nat}
    (dstAddr : addr (s.base i.dstRegister) i.off0.val = some dstA)
    (op0Addr : addr (s.base i.op0Register) i.off1.val = some op0A)
    (dstVal : m.lower dstA = some o.dst) (op0Val : m.lower op0A = some o.op0)
    (op1Addr : Casm.op1Address i s o.op0 = some op1A) (op1Val : m.lower op1A = some o.op1) :
    o.dst = (operands m i (.of s)).dst ∧ o.op0 = (operands m i (.of s)).op0 ∧
      o.op1 = (operands m i (.of s)).op1 ∧ Above m i s := by
  have low : ∀ {b a : Nat} {off : Int}, addr b off = some a → 0 ≤ (b : Int) + off := by
    intro b a off h
    unfold addr at h
    simp only at h
    split at h
    · cases h
    · omega
  have e0 : o.dst = m.at ((State.of s).base i.dstRegister) i.off0 := by
    rw [m.lower_at dstAddr] at dstVal
    rw [State.base_of]
    exact (Option.some.inj dstVal).symm
  have e1 : o.op0 = m.at ((State.of s).base i.op0Register) i.off1 := by
    rw [m.lower_at op0Addr] at op0Val
    rw [State.base_of]
    exact (Option.some.inj op0Val).symm
  have e2 : o.op1 = operand1 m i (.of s) ∧ Above m i s := by
    unfold Casm.op1Address Casm.op1AddressOf at op1Addr
    have a0 := low dstAddr
    have a1 := low op0Addr
    cases hq : i.op1Addr <;> simp only [hq] at op1Addr <;>
      refine ⟨?_, a0, a1, ?_⟩ <;>
      first
      | (rw [m.lower_at op1Addr] at op1Val
         simp only [operand1, hq, ← e1]
         simpa [State.of, ofNat'_val] using (Option.some.inj op1Val).symm)
      | (simp only [hq, ← e1]; exact low op1Addr)
  exact ⟨e0, e1, e2⟩

/-- A step of `Casm.Step` in a lowered memory is an `Air.Step`, and the conditions hold. -/
theorem Step.of_lower {m : Memory} {s t : Registers} (h : Casm.Step m.lower s t) :
    Step m (.of s) (.of t) ∧
      ∃ i, decode (m (State.of s).pc).val = some i ∧ Determined i ∧ Above m i s := by
  cases h with
  | @mk w i o dstA op0A op1A fetch dec ext dstAddr op0Addr dstVal op0Val op1Addr op1Val resDef
      asserts pc ap fp =>
  cases (Option.some.inj fetch : m (State.of s).pc = w)
  have wf := (Casm.encode_decode dec).2
  obtain ⟨e0, e1, e2, above⟩ := operands_eq dstAddr op0Addr dstVal op0Val op1Addr op1Val
  by_cases stone : i.opcodeExtension = .stone
  · have e : o = operands m i (.of s) := by
      obtain ⟨d, a, b, r⟩ := o
      simp only at e0 e1 e2 resDef
      subst e0 e1 e2
      rw [resDef, stone]
      rfl
    subst e
    have det : Determined i := by
      intro jnz
      have none : i.res = .unconstrained := wf.1.mpr jnz
      constructor
      · intro eq
        simp [Casm.opcodeHolds, eq, operands, none, Casm.computeRes] at asserts
      · intro eq
        simp [Casm.nextAp, eq, operands, none, Casm.computeRes] at ap
    refine ⟨.cpu (.of i) ?_ ⟨?_, ?_, ?_, ?_⟩, i, dec, det, above⟩
    · rw [Word.toNat_of stone, (Casm.encode_decode dec).1, ofNat'_val]
    · rw [Word.nextPc_of wf, pc]; rfl
    · rw [Word.nextAp_of wf, ap]; rfl
    · rw [Word.nextFp_of, fp]; rfl
    · exact (Word.asserts_of wf m s).mpr (.inl asserts)
  · obtain ⟨upd, holds⟩ := (extension_iff stone e0 e1 e2).mp ext
    obtain ⟨t', pc', ap', fp', eq⟩ := extended_of upd holds.opcode.2 s o
    have same : t = t' := by
      cases t; cases t'
      rw [pc] at pc'; rw [ap] at ap'; rw [fp] at fp'
      simp_all
    refine ⟨?_, i, dec, ?_, above⟩
    · rw [same, eq]
      exact .ext dec upd holds
    · intro jnz
      rw [upd.1] at jnz
      cases jnz

/-- **Every step of `Casm.Step` is allowed.** Any partial memory that agrees with the field memory will
do. -/
theorem Step.of_casm {m : Memory} {mem : Casm.Memory} (le : mem.Le m.lower) {s t : Registers}
    (h : Casm.Step mem s t) : Step m (.of s) (.of t) :=
  (of_lower (h.mono le)).1

/-- **The converse.** From registers `s`, every allowed next state is the reduction of a successor in
`Casm.Step`, if the word decodes, the instruction is determined, no operand lies below zero, and the
registers are narrow at an extended instruction. -/
theorem Step.to_casm {m : Memory} {s : Registers} {b : State} (h : Step m (.of s) b)
    {i : Instruction} (dec : decode (m (State.of s).pc).val = some i) (det : Determined i)
    (above : Above m i s) (near : Near i s) : ∃ t, Casm.Step m.lower s t ∧ State.of t = b := by
  have wf := (Casm.encode_decode dec).2
  obtain ⟨op1A, op1Addr, op1Val⟩ := above.op1Address
  have dstAddr := Casm.addr_eq above.dst
  have op0Addr := Casm.addr_eq above.op0
  have dstVal := m.lower_at dstAddr
  have op0Val := m.lower_at op0Addr
  rw [← State.base_of] at dstVal op0Val
  cases h with
  | cpu w fetch next =>
    obtain ⟨stone, rfl⟩ := Word.eq_of dec fetch
    obtain ⟨pc, ap, fp, asserts⟩ := next
    rw [Word.nextPc_of wf] at pc
    rw [Word.nextAp_of wf] at ap
    rw [Word.nextFp_of] at fp
    have holds := ((Word.asserts_of wf m s).mp asserts).resolve_right
      fun both => (det both.2).1 both.1
    have defined : i.pcUpdate ≠ .jnz → ∃ r, (operands m i (.of s)).res = some r := by
      intro no
      have : i.res ≠ .unconstrained := fun e => no (wf.1.mp e)
      simp only [operands]
      cases hr : i.res <;> simp_all [Casm.computeRes]
    obtain ⟨x, hx⟩ : ∃ x, Casm.nextPc i s (operands m i (.of s)) = some x := by
      unfold Casm.nextPc
      cases hp : i.pcUpdate
      · simp only [Option.some.injEq, exists_eq']
      · obtain ⟨r, hr⟩ := defined (by simp [hp]); simp [hr]
      · obtain ⟨r, hr⟩ := defined (by simp [hp]); simp [hr]
      · simp only [Option.some.injEq, exists_eq']
    obtain ⟨y, hy⟩ : ∃ y, Casm.nextAp i s (operands m i (.of s)) = some y := by
      unfold Casm.nextAp
      cases ha : i.apUpdate
      · exact ⟨_, rfl⟩
      · obtain ⟨r, hr⟩ := defined fun e => (det e).2 ha
        simp [hr]
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
    rw [hx] at pc
    rw [hy] at ap
    refine ⟨⟨x, y, Casm.nextFp i s (operands m i (.of s))⟩, .mk (o := operands m i (.of s)) rfl dec
      (by simp [Casm.extensionHolds, stone]) dstAddr op0Addr dstVal op0Val op1Addr op1Val
      (by simp [operands, Casm.vmRes, stone]) holds hx hy rfl, ?_⟩
    exact State.ext pc ap fp
  | ext dec' upd holds =>
    cases dec.symm.trans dec'
    obtain ⟨stone, op⟩ := holds.opcode
    let o : Casm.Operands :=
      { operands m i (.of s) with res := Casm.vmRes i.opcodeExtension i.res (operands m i (.of s)) }
    obtain ⟨t, pc, ap, fp, eq⟩ := extended_of upd op s o
    refine ⟨t, .mk (o := o) rfl dec ((extension_iff stone rfl rfl rfl).mpr ⟨upd, holds⟩) dstAddr
      op0Addr dstVal op0Val op1Addr op1Val rfl ?_ pc ap fp, eq⟩
    unfold Extension at holds
    cases hx : i.opcodeExtension <;> simp only [hx] at holds
    · simp [Casm.opcodeHolds, holds.1]
    · simp [Casm.opcodeHolds, holds.1]
    · simp [Casm.opcodeHolds, holds.1, o, Casm.vmRes, hx]
  | wide dec' extended far =>
    cases dec.symm.trans dec'
    exact (far (near extended)).elim

/-- With `Near`, the other conditions are exact: an allowed step comes from `Casm.Step` if and only if they
hold. -/
theorem Step.casm_iff {m : Memory} {s : Registers} {b : State} (h : Step m (.of s) b)
    (near : ∀ i, decode (m (State.of s).pc).val = some i → Near i s) :
    (∃ t, Casm.Step m.lower s t ∧ State.of t = b) ↔
      ∃ i, decode (m (State.of s).pc).val = some i ∧ Determined i ∧ Above m i s :=
  ⟨fun ⟨_, st, _⟩ => (of_lower st).2, fun ⟨_, dec, det, above⟩ => h.to_casm dec det above (near _ dec)⟩

/-- Under the same conditions there is at most one next state. -/
theorem Step.det {m : Memory} {s : Registers} {b c : State} (h : Step m (.of s) b)
    (h' : Step m (.of s) c) {i : Instruction} (dec : decode (m (State.of s).pc).val = some i)
    (det : Determined i) (above : Above m i s) (near : Near i s) : b = c := by
  obtain ⟨t, st, rfl⟩ := h.to_casm dec det above near
  obtain ⟨t', st', rfl⟩ := h'.to_casm dec det above near
  rw [st.det st']

/-- The converse between canonical registers. It also needs that no register of the successor
reaches `PRIME`. -/
theorem Step.to_casm_canonical {m : Memory} {a b : State} (h : Step m a b) {i : Instruction}
    (dec : decode (m a.pc).val = some i) (det : Determined i) (above : Above m i a.regs)
    (near : Near i a.regs)
    (small : ∀ t, Casm.Step m.lower a.regs t → t.pc < PRIME ∧ t.ap < PRIME ∧ t.fp < PRIME) :
    Casm.Step m.lower a.regs b.regs := by
  rw [← State.of_regs a] at h dec
  obtain ⟨t, st, rfl⟩ := h.to_casm dec det above near
  obtain ⟨h1, h2, h3⟩ := small t st
  have : (State.of t).regs = t := by
    cases t
    simp only [State.regs, State.of, Felt.val_ofNat', Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2,
      Nat.mod_eq_of_lt h3]
  rwa [this]

end HairyCairoSpec.Air
