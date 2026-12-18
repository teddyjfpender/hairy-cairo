import HairyCairoSpec.Casm.Encoding
import HairyCairoSpec.Casm.Memory
import HairyCairoSpec.Casm.Packed
import HairyCairoSpec.Casm.Blake

/-! # One VM step

`Step mem s s'` holds when the instruction at `s.pc` in `mem`, executed from registers `s`, may
lead to registers `s'`. Stone instructions follow the Cairo paper, section 4.5.
The extended opcode flags and arithmetic follow cairo-vm 3.2.0 (ADR 0029).
-/

namespace HairyCairoSpec.Casm

/-- The base register value selected by `r`. -/
def Registers.base (s : Registers) : Register → Nat
  | .ap => s.ap
  | .fp => s.fp

/-- Address of the second operand from its source, the first operand's value and `off2`. -/
def op1AddressOf (src : Op1Addr) (s : Registers) (op0 : Felt) (off2 : Int) : Option Nat :=
  match src with
  | .imm => addr s.pc off2
  | .ap => addr s.ap off2
  | .fp => addr s.fp off2
  | .op0 => addr op0.val off2

/-- Address of the second operand, given the value of the first operand. -/
def op1Address (i : Instruction) (s : Registers) (op0 : Felt) : Option Nat :=
  op1AddressOf i.op1Addr s op0 i.off2.val

/-- The result value, if the result logic defines one. -/
def computeRes (r : Res) (op0 op1 : Felt) : Option Felt :=
  match r with
  | .op1 => some op1
  | .add => some (op0 + op1)
  | .mul => some (op0 * op1)
  | .unconstrained => none

/-- The operands an instruction reads. -/
structure Operands where
  /-- Destination value. -/
  dst : Felt
  /-- First operand. -/
  op0 : Felt
  /-- Second operand. -/
  op1 : Felt
  /-- Result, when defined. -/
  res : Option Felt

/-- Next program counter. -/
def nextPc (i : Instruction) (s : Registers) (o : Operands) : Option Nat :=
  match i.pcUpdate, o.res with
  | .regular, _ => some (s.pc + i.size)
  | .jump, some r => some r.val
  | .jumpRel, some r => some ((s.pc + r.val) % PRIME)
  | .jnz, _ => some (if o.dst = 0 then s.pc + i.size else (s.pc + o.op1.val) % PRIME)
  | _, none => none

/-- Next allocation pointer. -/
def nextAp (i : Instruction) (s : Registers) (o : Operands) : Option Nat :=
  match i.apUpdate, o.res with
  | .regular, _ => some s.ap
  | .add, some r => some ((s.ap + r.val) % PRIME)
  | .add1, _ => some (s.ap + 1)
  | .add2, _ => some (s.ap + 2)
  | .add, none => none

/-- Next frame pointer. -/
def nextFp (i : Instruction) (s : Registers) (o : Operands) : Nat :=
  match i.opcode with
  | .call => s.ap + 2
  | .ret => o.dst.val
  | _ => s.fp

/-- Opcode assertions. -/
def opcodeHolds (i : Instruction) (s : Registers) (o : Operands) : Prop :=
  match i.opcode with
  | .assertEq => o.res = some o.dst
  | .call => o.dst = Felt.ofNat' s.fp ∧ o.op0 = Felt.ofNat' (s.pc + i.size)
  | _ => True

/-- Packed assertions check their result in the extension field.
The other opcode extensions use the ordinary result computation. -/
def vmRes (ext : OpcodeExtension) (r : Res) (o : Operands) : Option Felt :=
  match ext with
  | .qm31 => some o.dst
  | _ => computeRes r o.op0 o.op1

/-- Only ordinary AP increments or an unchanged AP are permitted. -/
def extUpdates (i : Instruction) : Prop :=
  i.pcUpdate = .regular ∧ (i.apUpdate = .regular ∨ i.apUpdate = .add1)

/-- Three direct input cells and an output pointer at the current AP. -/
def blakeStep (mem : Memory) (i : Instruction) (s : Registers) (o : Operands) (last : Bool) : Prop :=
  extUpdates i ∧ i.opcode = .nop ∧ i.res = .op1 ∧
    (i.op1Addr = .ap ∨ i.op1Addr = .fp) ∧
    ∃ p, mem s.ap = some p ∧ Blake.Holds mem last o.op0 o.op1 o.dst p

/-- Extra assertions associated with the extension bits. Validity for
packed operations also follows from the two cases of `Packed.Holds`. -/
def extensionHolds (mem : Memory) (i : Instruction) (s : Registers) (o : Operands) : Prop :=
  match i.opcodeExtension with
  | .stone => True
  | .qm31 => extUpdates i ∧ i.opcode = .assertEq ∧ i.op1Addr ≠ .op0 ∧
      Packed.Holds i.res o.op0 o.op1 o.dst
  | .blake2s => blakeStep mem i s o false
  | .blake2sFinalize => blakeStep mem i s o true

/-- One VM step, including the selected opcode extension. -/
inductive Step (mem : Memory) : Registers → Registers → Prop where
  /-- Fetch, decode, read operands, check assertions, update registers. -/
  | mk {s s' : Registers} {w : Felt} {i : Instruction} {o : Operands}
      {dstA op0A op1A : Nat}
      (fetch : mem s.pc = some w)
      (dec : decode w.val = some i)
      (ext : extensionHolds mem i s o)
      (dstAddr : addr (s.base i.dstRegister) i.off0.val = some dstA)
      (op0Addr : addr (s.base i.op0Register) i.off1.val = some op0A)
      (dstVal : mem dstA = some o.dst)
      (op0Val : mem op0A = some o.op0)
      (op1Addr : op1Address i s o.op0 = some op1A)
      (op1Val : mem op1A = some o.op1)
      (resDef : o.res = vmRes i.opcodeExtension i.res o)
      (asserts : opcodeHolds i s o)
      (pc : nextPc i s o = some s'.pc)
      (ap : nextAp i s o = some s'.ap)
      (fp : nextFp i s o = s'.fp) :
      Step mem s s'

/-- Reflexive-transitive closure: a run of `n` steps. -/
inductive Run (mem : Memory) : Nat → Registers → Registers → Prop where
  /-- No steps. -/
  | refl (s : Registers) : Run mem 0 s s
  /-- One step, then a run. -/
  | step {n : Nat} {s t u : Registers} : Step mem s t → Run mem n t u → Run mem (n + 1) s u

end HairyCairoSpec.Casm
