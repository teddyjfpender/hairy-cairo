import HairyCairoSpec.Casm.Step

/-!
# One step over field elements

`Air.Step` is a model of the transitions that a Cairo AIR allows. Registers, addresses and values
are field elements, memory is a total function, and an ill-formed instruction may have many
successors. `Casm.Step` differs in all of this. `Air/Bridge.lean` relates the two.

**This is a definition to review, not a verified AIR.** Nothing here is derived from constraints.
Sources, by the tag used at each clause:

* `[Cpu]`, `[Instruction]`, `[Util]`: files in `Verification/Semantics` of
  `starkware-libs/formal-proofs`, commit `d0dd8279612a248cbc6bf6d286030bf0bb2a37ff`. They are the
  Lean 4 version of the semantics in J. Avigad et al., "A verified algebraic representation of Cairo
  program execution", CPP 2022, arXiv 2109.14534, section 3. Its authors prove that their Stone
  constraints imply `NextState` (`AirEncoding/FinalCorrectness.lean`). The same commit has a proof with
  the same `NextState` for the S-two opcode components (`Stwo/.../FinalSoundness.lean`,
  `trace_sound`), which excludes the opcode extensions. This repository checks neither proof.
* `[S-two]`: Rust source of `starkware-libs/stwo-cairo`, commit
  `2b1fb4ded5496fb2db4e8261cd5ee5ef6b710839`, in `crates/cairo-air/src/components`. Used for the opcode
  extensions, for which we know no published proof.

The source works in any field of characteristic at least `2^63`. Here it is the Cairo field.
-/

namespace HairyCairoSpec.Air

open HairyCairoSpec.Casm (Offset)

/-- `F → F` in the source. The prover chooses it, and every cell has a value. `[Cpu]`, section 3. -/
abbrev Memory := Felt → Felt

/-- `RegisterState`. `[Cpu]` -/
@[ext] structure State where
  /-- Program counter. -/
  pc : Felt
  /-- Allocation pointer. -/
  ap : Felt
  /-- Frame pointer. -/
  fp : Felt
  deriving DecidableEq, Repr

/-- `Option.Agrees`: an undefined value agrees with everything. `[Util]` -/
def Agrees {α : Type} : Option α → α → Prop
  | some a, b => a = b
  | none, _ => True

instance {α : Type} [DecidableEq α] (x : Option α) (y : α) : Decidable (Agrees x y) := by
  cases x <;> unfold Agrees <;> infer_instance

/-- `Instruction`: three offsets and fifteen independent bits. Any combination of bits is an
instruction, also one that `Casm.decode` rejects. `[Instruction]`, section 3. -/
@[ext] structure Word where
  /-- `offDst`. -/
  offDst : BitVec 16
  /-- `offOp0`. -/
  offOp0 : BitVec 16
  /-- `offOp1`. -/
  offOp1 : BitVec 16
  /-- Bit 0: the destination is relative to `fp`. -/
  dstReg : Bool
  /-- Bit 1: the first operand is relative to `fp`. -/
  op0Reg : Bool
  /-- Bit 2: the second operand is relative to `pc`. -/
  op1Imm : Bool
  /-- Bit 3: the second operand is relative to `fp`. -/
  op1Fp : Bool
  /-- Bit 4: the second operand is relative to `ap`. -/
  op1Ap : Bool
  /-- Bit 5: the result is a sum. -/
  resAdd : Bool
  /-- Bit 6: the result is a product. -/
  resMul : Bool
  /-- Bit 7: absolute jump. -/
  pcJumpAbs : Bool
  /-- Bit 8: relative jump. -/
  pcJumpRel : Bool
  /-- Bit 9: conditional jump. -/
  pcJnz : Bool
  /-- Bit 10: add the result to `ap`. -/
  apAdd : Bool
  /-- Bit 11: add one to `ap`. -/
  apAdd1 : Bool
  /-- Bit 12. -/
  opcodeCall : Bool
  /-- Bit 13. -/
  opcodeRet : Bool
  /-- Bit 14. -/
  opcodeAssertEq : Bool
  deriving DecidableEq, Repr

namespace Word

variable (i : Word) (m : Memory) (s : State)

/-- `flags.toNat`: the bits in order, the first one lowest. `[Instruction]` -/
def flags : Nat :=
  i.dstReg.toNat + 2 ^ 1 * i.op0Reg.toNat + 2 ^ 2 * i.op1Imm.toNat + 2 ^ 3 * i.op1Fp.toNat +
    2 ^ 4 * i.op1Ap.toNat + 2 ^ 5 * i.resAdd.toNat + 2 ^ 6 * i.resMul.toNat +
    2 ^ 7 * i.pcJumpAbs.toNat + 2 ^ 8 * i.pcJumpRel.toNat + 2 ^ 9 * i.pcJnz.toNat +
    2 ^ 10 * i.apAdd.toNat + 2 ^ 11 * i.apAdd1.toNat + 2 ^ 12 * i.opcodeCall.toNat +
    2 ^ 13 * i.opcodeRet.toNat + 2 ^ 14 * i.opcodeAssertEq.toNat

/-- `toNat`: the word as a number below `2^63`. `[Instruction]` -/
def toNat : Nat :=
  i.offDst.toNat + 2 ^ 16 * i.offOp0.toNat + 2 ^ 32 * i.offOp1.toNat + 2 ^ 48 * i.flags

/-- `BitVec.toBiased16`, cast to the field. A negative offset is a large field element. `[Util]` -/
def offset (o : BitVec 16) : Felt := Felt.ofInt ((o.toNat : Int) - 2 ^ 15)

/-- `size`. `[Cpu]` -/
def size : Felt := Felt.ofNat' (i.op1Imm.toNat + 1)

/-- `op0`. The address is a sum in the field, so it wraps around in both directions. `[Cpu]` -/
def op0 : Felt := bif i.op0Reg then m (s.fp + offset i.offOp0) else m (s.ap + offset i.offOp0)

/-- `op1`. Undefined for two sources at once. `[Cpu]` -/
def op1 : Option Felt :=
  match i.op1Imm, i.op1Fp, i.op1Ap with
  | false, false, false => some (m (i.op0 m s + offset i.offOp1))
  | true, false, false => some (m (s.pc + offset i.offOp1))
  | false, true, false => some (m (s.fp + offset i.offOp1))
  | false, false, true => some (m (s.ap + offset i.offOp1))
  | _, _, _ => none

/-- `resAux`. `[Cpu]` -/
def resAux : Option Felt :=
  match i.op1 m s, i.resAdd, i.resMul with
  | some op1, false, false => some op1
  | some op1, true, false => some (i.op0 m s + op1)
  | some op1, false, true => some (i.op0 m s * op1)
  | _, _, _ => none

/-- `res`. Undefined for every conditional jump. `[Cpu]` -/
def res : Option Felt :=
  match i.pcJumpAbs, i.pcJumpRel, i.pcJnz with
  | false, false, false => i.resAux m s
  | true, false, false => i.resAux m s
  | false, true, false => i.resAux m s
  | _, _, _ => none

/-- `dst`. `[Cpu]` -/
def dst : Felt := bif i.dstReg then m (s.fp + offset i.offDst) else m (s.ap + offset i.offDst)

/-- `nextPc`. `[Cpu]` -/
def nextPc : Option Felt :=
  match i.pcJumpAbs, i.pcJumpRel, i.pcJnz with
  | false, false, false => some (s.pc + i.size)
  | true, false, false => i.res m s
  | false, true, false =>
    match i.res m s with
    | some res => some (s.pc + res)
    | none => none
  | false, false, true =>
    if i.dst m s = 0 then some (s.pc + i.size)
    else
      match i.op1 m s with
      | some op1 => some (s.pc + op1)
      | none => none
  | _, _, _ => none

/-- `nextApAux`. `[Cpu]` -/
def nextApAux : Option Felt :=
  match i.apAdd, i.apAdd1 with
  | false, false => some s.ap
  | true, false =>
    match i.res m s with
    | some res => some (s.ap + res)
    | none => none
  | false, true => some (s.ap + 1)
  | _, _ => none

/-- `nextAp`. `[Cpu]` -/
def nextAp : Option Felt :=
  match i.opcodeCall, i.opcodeRet, i.opcodeAssertEq with
  | false, false, false => i.nextApAux m s
  | true, false, false =>
    match i.apAdd, i.apAdd1 with
    | false, false => some (s.ap + 2)
    | _, _ => none
  | false, true, false => i.nextApAux m s
  | false, false, true => i.nextApAux m s
  | _, _, _ => none

/-- `nextFp`. `[Cpu]` -/
def nextFp : Option Felt :=
  match i.opcodeCall, i.opcodeRet, i.opcodeAssertEq with
  | false, false, false => some s.fp
  | true, false, false => some (s.ap + 2)
  | false, true, false => some (i.dst m s)
  | false, false, true => some s.fp
  | _, _, _ => none

/-- `Asserts`. An equality with an undefined result asserts nothing. `[Cpu]` -/
def Asserts : Prop :=
  match i.opcodeCall, i.opcodeRet, i.opcodeAssertEq with
  | false, false, false => True
  | true, false, false => i.op0 m s = s.pc + i.size ∧ i.dst m s = s.fp
  | false, true, false => True
  | false, false, true => Agrees (i.res m s) (i.dst m s)
  | _, _, _ => True

instance : Decidable (i.Asserts m s) := by unfold Asserts; split <;> infer_instance

/-- `Instruction.NextState`: `t` is a possible next state. `[Cpu]` -/
def Next (t : State) : Prop :=
  Agrees (i.nextPc m s) t.pc ∧ Agrees (i.nextAp m s) t.ap ∧ Agrees (i.nextFp m s) t.fp ∧
    i.Asserts m s

end Word

/-! ## Opcode extensions

Words from `2^63` are not instructions in the first source: its AIR has no step for them. S-two has
two more components. They accept fixed combinations of flags, which `Casm.decode` can name.

**This part is not independent of `Casm.Step`.** `Step.ext` uses the same `Casm.decode`,
`Casm.extUpdates`, `Casm.Packed.Holds` and `Casm.Blake.compress`. An error in one of them is on both
sides, and no theorem of `Air/Bridge` can show it. `Step.cpu` shares only the field arithmetic of `Felt`.

Two differences from the components:
* They also bound pointers by `2^29` and fix the offset of an immediate. Leaving this out allows more.
* They compute addresses and registers modulo `2^31 - 1`, not in the Cairo field. With a register close to
  that modulus an address wraps, and the row reads a cell that `ext` does not. Therefore `ext` alone
  allows too little. `wide` allows every next state if a register is `2^29` or more.

`make test-vm-agreement` proves, outside the main build and under the premises listed in
docs/spec/23-machine-models.md, section 23.6, that every accepted row of the two components is a `Step`. -/

/-- Both registers are addresses that a memory table of S-two can supply. No sum of one of them and an
instruction offset passes `2^31 - 1`. `[S-two]`, the shape of `memory_address_to_id.rs` -/
def State.Narrow (s : State) : Prop := s.ap.val < 2 ^ 29 ∧ s.fp.val < 2 ^ 29

instance (s : State) : Decidable s.Narrow := by unfold State.Narrow; infer_instance

section

variable (m : Memory) (i : Casm.Instruction) (s : State)

/-- The base register as a field element. -/
def State.base (s : State) : Casm.Register → Felt
  | .ap => s.ap
  | .fp => s.fp

/-- The cell at a signed offset from a field address. -/
def Memory.at (m : Memory) (base : Felt) (off : Offset) : Felt := m (base + Felt.ofInt off.val)

/-- The second operand, by its source. -/
def operand1 : Felt :=
  match i.op1Addr with
  | .imm => m.at s.pc i.off2
  | .ap => m.at s.ap i.off2
  | .fp => m.at s.fp i.off2
  | .op0 => m.at (m.at (s.base i.op0Register) i.off1) i.off2

/-- Consecutive cells hold these 32-bit words. `[S-two]`, `subroutines/read_u_32.rs` -/
def Words (p : Felt) {n : Nat} (ws : Vector Casm.Blake.Word n) : Prop :=
  ∀ k : Fin n, (m (p + Felt.ofNat' k.val)).val = (ws.get k).toNat

/-- One Blake2s compression with pointers to state, message and output, and a byte count.
`[S-two]`, `blake_compress_opcode.rs`, `subroutines/decode_blake_opcode.rs` -/
def Blake (last : Bool) : Prop :=
  i.opcode = .nop ∧ i.res = .op1 ∧ (i.op1Addr = .ap ∨ i.op1Addr = .fp) ∧
    ∃ (h : Casm.Blake.State) (b : Casm.Blake.Block) (t : Casm.Blake.Word),
      Words m (m.at (s.base i.op0Register) i.off1) h ∧ Words m (operand1 m i s) b ∧
      (m.at (s.base i.dstRegister) i.off0).val = t.toNat ∧
      Words m (m s.ap) (Casm.Blake.compress h b t last)

/-- The assertion of an extended instruction. `[S-two]`, and `qm_31_add_mul_opcode.rs` for the
packed sum or product of reduced operands. -/
def Extension : Prop :=
  match i.opcodeExtension with
  | .stone => False
  | .qm31 => i.opcode = .assertEq ∧ i.op1Addr ≠ .op0 ∧
      Casm.Packed.Holds i.res (m.at (s.base i.op0Register) i.off1) (operand1 m i s)
        (m.at (s.base i.dstRegister) i.off0)
  | .blake2s => Blake m i s false
  | .blake2sFinalize => Blake m i s true

/-- Registers after an extended instruction: the next one, and `ap` plus one or unchanged.
`[S-two]`, last lookup of both components. -/
def extended : State where
  pc := s.pc + Felt.ofNat' i.size
  ap := s.ap + if i.apUpdate = .add1 then 1 else 0
  fp := s.fp

end

/-- One transition. -/
inductive Step (m : Memory) (s : State) : State → Prop where
  /-- `NextState`: the cell at `pc` holds an instruction, and `t` is possible for it. `[Cpu]` -/
  | cpu {t : State} (i : Word) (fetch : m s.pc = Felt.ofNat' i.toNat) (next : i.Next m s t) :
      Step m s t
  /-- An extended instruction. `[S-two]` -/
  | ext {i : Casm.Instruction} (dec : Casm.decode (m s.pc).val = some i)
      (upd : Casm.extUpdates i) (holds : Extension m i s) : Step m s (extended i s)
  /-- An extended instruction with a register that is not `Narrow`. Its row may read other cells than `ext`
  and wrap a register, so nothing is claimed about the next state. `[S-two]` -/
  | wide {i : Casm.Instruction} {t : State} (dec : Casm.decode (m s.pc).val = some i)
      (extended : i.opcodeExtension ≠ .stone) (far : ¬ s.Narrow) : Step m s t

end HairyCairoSpec.Air
