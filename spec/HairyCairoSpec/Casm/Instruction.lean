/-! # CASM instructions

The decoded form of one instruction word. Field names follow the Cairo paper (Goldberg, Papini,
Riabzev, "Cairo – a Turing-complete STARK-friendly CPU architecture", 2021, section 4.4): `off0`
addresses the destination, `off1` the first operand and `off2` the second operand.

The Rust (`rs/hc-casm`) and Haskell (`hs/hc-casm`) models mirror these definitions; this file is
normative.
-/

namespace HairyCairoSpec.Casm

/-- An address register. -/
inductive Register where
  /-- Allocation pointer. -/
  | ap
  /-- Frame pointer. -/
  | fp
  deriving DecidableEq, Repr

/-- Where the second operand is read from. -/
inductive Op1Addr where
  /-- The immediate word after the instruction. -/
  | imm
  /-- `[ap + off2]`. -/
  | ap
  /-- `[fp + off2]`. -/
  | fp
  /-- `[op0 + off2]`. -/
  | op0
  deriving DecidableEq, Repr

/-- Result logic. -/
inductive Res where
  /-- `res = op1`. -/
  | op1
  /-- `res = op0 + op1`. -/
  | add
  /-- `res = op0 * op1`. -/
  | mul
  /-- No result; only with `jnz`. -/
  | unconstrained
  deriving DecidableEq, Repr

/-- Program counter update. -/
inductive PcUpdate where
  /-- `pc += size`. -/
  | regular
  /-- `pc = res`. -/
  | jump
  /-- `pc += res`. -/
  | jumpRel
  /-- `pc += dst = 0 ? size : op1`. -/
  | jnz
  deriving DecidableEq, Repr

/-- Allocation pointer update. -/
inductive ApUpdate where
  /-- Unchanged. -/
  | regular
  /-- `ap += res`. -/
  | add
  /-- `ap += 1`. -/
  | add1
  /-- `ap += 2`; exactly `call`. -/
  | add2
  deriving DecidableEq, Repr

/-- Opcode. -/
inductive Opcode where
  /-- No assertion. -/
  | nop
  /-- `assert dst = res`. -/
  | assertEq
  /-- Push return frame and jump. -/
  | call
  /-- Return. -/
  | ret
  deriving DecidableEq, Repr

/-- Opcode extension (bits 63 and 64 of the word). -/
inductive OpcodeExtension where
  /-- The original instruction set. -/
  | stone
  /-- Blake2s compression. -/
  | blake2s
  /-- Blake2s finalisation. -/
  | blake2sFinalize
  /-- QM31 arithmetic. -/
  | qm31
  deriving DecidableEq, Repr

/-- A 16-bit signed offset, stored biased by `2^15` so that it is a plain bounded natural. -/
structure Offset where
  /-- `offset + 2^15`. -/
  biased : Fin 65536
  deriving DecidableEq, Repr

namespace Offset

/-- The signed value. -/
def val (o : Offset) : Int := (o.biased.val : Int) - 32768

/-- Builds an offset from a signed value, reducing into range. -/
def ofInt (i : Int) : Offset := ⟨Fin.ofNat 65536 (i + 32768).toNat⟩

end Offset

/-- One decoded instruction. -/
structure Instruction where
  /-- Destination offset. -/
  off0 : Offset
  /-- First operand offset. -/
  off1 : Offset
  /-- Second operand offset. -/
  off2 : Offset
  /-- Destination base register. -/
  dstRegister : Register
  /-- First operand base register. -/
  op0Register : Register
  /-- Second operand source. -/
  op1Addr : Op1Addr
  /-- Result logic. -/
  res : Res
  /-- Program counter update. -/
  pcUpdate : PcUpdate
  /-- Allocation pointer update. -/
  apUpdate : ApUpdate
  /-- Opcode. -/
  opcode : Opcode
  /-- Opcode extension. -/
  opcodeExtension : OpcodeExtension
  deriving DecidableEq, Repr

namespace Instruction

/-- Words occupied: two when an immediate follows. -/
def size (i : Instruction) : Nat := if i.op1Addr = .imm then 2 else 1

/-- The side conditions every encodable instruction satisfies (the upstream encoder asserts
them). -/
def WellFormed (i : Instruction) : Prop :=
  (i.res = .unconstrained ↔ i.pcUpdate = .jnz) ∧ (i.apUpdate = .add2 ↔ i.opcode = .call)

instance (i : Instruction) : Decidable i.WellFormed := by
  unfold WellFormed; exact inferInstance

end Instruction

end HairyCairoSpec.Casm
