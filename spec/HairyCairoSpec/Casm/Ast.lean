import HairyCairoSpec.Casm.Encoding

/-! # CASM assembly syntax

The instruction syntax the compiler emits, mirroring upstream `cairo-lang-casm-2.19.6`:
`operand.rs` (`CellRef`, `DerefOrImmediate`, `ResOperand`, `BinOpOperand`) and `instructions.rs`
(`InstructionBody`, `Instruction`). `Instr.assemble` mirrors `assembler.rs`
(`Instruction::assemble` and `ResOperand::to_res_description`) field for field, so that
`Instr.words` is the upstream bytecode for the instruction.

Hints are not part of an instruction here: they have no semantics (the VM treats every cell a
hint writes as arbitrary) and live in the side table of the CASM artifact. Certificates refer to
them by pc (`docs/spec/04-certificates.md` §4.4).

The extended instruction forms restrict their operand choices before
assembly. A QM31 assertion takes an addition or multiplication. A
BLAKE2s operation takes three direct references and advances AP.
-/

namespace HairyCairoSpec.Casm

/-- `[reg + offset]`. Offsets are signed 16-bit values; `assemble` rejects any other. -/
structure CellRef where
  /-- Base register. -/
  register : Register
  /-- Signed offset. -/
  offset : Int
  deriving DecidableEq, Repr

/-- A cell or an immediate (upstream `DerefOrImmediate`). -/
inductive DerefOrImm where
  /-- `[reg + off]`. -/
  | deref (c : CellRef)
  /-- A constant, as the signed integer upstream writes in the bytecode. -/
  | imm (v : Int)
  deriving DecidableEq, Repr

/-- Instruction-level arithmetic (upstream `Operation`). -/
inductive Operation where
  /-- `a + b`. -/
  | add
  /-- `a * b`. -/
  | mul
  deriving DecidableEq, Repr

/-- The right-hand side of an assertion or `ap +=` (upstream `ResOperand`). -/
inductive ResOperand where
  /-- `[c]`. -/
  | deref (c : CellRef)
  /-- `[[c] + off]`. -/
  | doubleDeref (c : CellRef) (off : Int)
  /-- A constant. -/
  | imm (v : Int)
  /-- `[a] op b`. -/
  | binOp (op : Operation) (a : CellRef) (b : DerefOrImm)
  deriving DecidableEq, Repr

/-- An instruction body (upstream `InstructionBody`). -/
inductive Body where
  /-- `ap += r`. -/
  | addAp (r : ResOperand)
  /-- `a = r`. -/
  | assertEq (a : CellRef) (r : ResOperand)
  /-- A packed sum or product assertion. -/
  | qm31 (dst : CellRef) (op : Operation) (lhs : CellRef) (rhs : DerefOrImm)
  /-- One BLAKE2s block. The output pointer is at AP. -/
  | blake (state count block : CellRef) (last : Bool)
  /-- `call rel t` / `call abs t`. -/
  | call (target : DerefOrImm) (relative : Bool)
  /-- `jmp rel t` / `jmp abs t`. -/
  | jump (target : DerefOrImm) (relative : Bool)
  /-- `jmp rel off if cond != 0`. -/
  | jnz (offset : DerefOrImm) (cond : CellRef)
  /-- `ret`. -/
  | ret
  deriving DecidableEq, Repr

/-- An instruction: a body and the `ap++` flag. -/
structure Instr where
  /-- What the instruction does. -/
  body : Body
  /-- Whether `ap` is incremented (`, ap++`). -/
  incAp : Bool := false
  deriving DecidableEq, Repr

/-! ## Assembly -/

/-- Fits a signed 16-bit offset. -/
def offsetOk (i : Int) : Bool := -32768 ≤ i && i < 32768

/-- Upstream `Register::to_op1_addr`. -/
def Register.toOp1Addr : Register → Op1Addr
  | .ap => .ap
  | .fp => .fp

/-- Upstream `Operation::to_res`. -/
def Operation.toRes : Operation → Res
  | .add => .add
  | .mul => .mul

/-- Upstream `ResDescription`: the operand part of an instruction. -/
structure ResDesc where
  /-- `off1`. -/
  off1 : Int
  /-- `off2`. -/
  off2 : Int
  /-- The immediate word, if any. -/
  imm : Option Int
  /-- Base register of `op0`. -/
  op0Register : Register
  /-- Source of `op1`. -/
  op1Addr : Op1Addr
  /-- Result logic. -/
  res : Res

/-- Upstream `ResOperand::to_res_description`. -/
def ResOperand.desc : ResOperand → ResDesc
  | .deref c => ⟨-1, c.offset, none, .fp, c.register.toOp1Addr, .op1⟩
  | .doubleDeref c k => ⟨c.offset, k, none, c.register, .op0, .op1⟩
  | .imm v => ⟨-1, 1, some v, .fp, .imm, .op1⟩
  | .binOp op a (.deref b) => ⟨a.offset, b.offset, none, a.register, b.register.toOp1Addr, op.toRes⟩
  | .binOp op a (.imm v) => ⟨a.offset, 1, some v, a.register, .imm, op.toRes⟩

/-- `DerefOrImmediate::to_res_description`. -/
def DerefOrImm.toRes : DerefOrImm → ResOperand
  | .deref c => .deref c
  | .imm v => .imm v

/-- Builds the decoded instruction from its parts (upstream `InstructionRepr`). -/
def mkInstruction (off0 off1 off2 : Int) (dst op0 : Register) (op1 : Op1Addr) (res : Res)
    (pc : PcUpdate) (ap : ApUpdate) (opcode : Opcode) : Instruction where
  off0 := .ofInt off0
  off1 := .ofInt off1
  off2 := .ofInt off2
  dstRegister := dst
  op0Register := op0
  op1Addr := op1
  res
  pcUpdate := pc
  apUpdate := ap
  opcode
  opcodeExtension := .stone

/-- `ap++` as an `ApUpdate`. -/
def incApUpdate (incAp : Bool) : ApUpdate := if incAp then .add1 else .regular

/-- The decoded instruction and immediate, before range checks (upstream
`Instruction::assemble`, without its panics). -/
def Instr.repr (ins : Instr) : Instruction × Option Int :=
  match ins.body with
  | .addAp r =>
    let d := r.desc
    (mkInstruction (-1) d.off1 d.off2 .fp d.op0Register d.op1Addr d.res .regular .add .nop, d.imm)
  | .assertEq a r =>
    let d := r.desc
    (mkInstruction a.offset d.off1 d.off2 a.register d.op0Register d.op1Addr d.res .regular
      (incApUpdate ins.incAp) .assertEq, d.imm)
  | .qm31 dst op lhs rhs =>
    let d := rhs.toRes.desc
    let i := mkInstruction dst.offset lhs.offset d.off2 dst.register lhs.register d.op1Addr
      op.toRes .regular (incApUpdate ins.incAp) .assertEq
    ({ i with opcodeExtension := .qm31 }, d.imm)
  | .blake state count block last =>
    let i := mkInstruction count.offset state.offset block.offset count.register state.register
      block.register.toOp1Addr .op1 .regular (incApUpdate ins.incAp) .nop
    ({ i with opcodeExtension := if last then .blake2sFinalize else .blake2s }, none)
  | .call t rel =>
    let d := t.toRes.desc
    (mkInstruction 0 1 d.off2 .ap .ap d.op1Addr .op1 (if rel then .jumpRel else .jump) .add2 .call,
      d.imm)
  | .jump t rel =>
    let d := t.toRes.desc
    (mkInstruction (-1) d.off1 d.off2 .fp .fp d.op1Addr .op1 (if rel then .jumpRel else .jump)
      (incApUpdate ins.incAp) .nop, d.imm)
  | .jnz t c =>
    let d := t.toRes.desc
    (mkInstruction c.offset (-1) d.off2 c.register .fp d.op1Addr .unconstrained .jnz
      (incApUpdate ins.incAp) .nop, d.imm)
  | .ret => (mkInstruction (-2) (-1) (-1) .fp .fp .fp .op1 .jump .regular .ret, none)

/-- The three raw offsets of `repr`, for the range check. -/
def Instr.rawOffsets (ins : Instr) : List Int :=
  match ins.body with
  | .addAp r => [-1, r.desc.off1, r.desc.off2]
  | .assertEq a r => [a.offset, r.desc.off1, r.desc.off2]
  | .qm31 dst _ a b => [dst.offset, a.offset, b.toRes.desc.off2]
  | .blake state count block _ => [count.offset, state.offset, block.offset]
  | .call t _ => [0, 1, t.toRes.desc.off2]
  | .jump t _ => [-1, t.toRes.desc.off1, t.toRes.desc.off2]
  | .jnz t c => [c.offset, -1, t.toRes.desc.off2]
  | .ret => [-2, -1, -1]

/-- Upstream asserts: `ap++` is not allowed on `ap +=`, `call` or `ret`; offsets are 16-bit. -/
def Instr.valid (ins : Instr) : Bool :=
  ins.rawOffsets.all offsetOk &&
  match ins.body with
  | .addAp _ | .call _ _ | .ret => !ins.incAp
  | .blake .. => ins.incAp
  | _ => true

/-- Words occupied. -/
def Instr.size (ins : Instr) : Nat := if ins.repr.2.isSome then 2 else 1

/-- The bytecode of one instruction: the instruction word, then the immediate if any. Upstream
writes immediates as signed integers; the VM reads them through `Felt.ofInt`. -/
def Instr.words (ins : Instr) : List Int :=
  (encode ins.repr.1 : Int) :: (match ins.repr.2 with | some v => [v] | none => [])

/-- The bytecode of a straight sequence of instructions. -/
def wordsOf (code : List Instr) : List Int := code.flatMap Instr.words

/-- Total size of a sequence. -/
def codeSize (code : List Instr) : Nat := (code.map Instr.size).sum

/-! ## Facts -/

theorem Offset.val_ofInt {i : Int} (h : offsetOk i = true) : (Offset.ofInt i).val = i := by
  simp only [offsetOk, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [Offset.ofInt, Offset.val, Fin.ofNat]
  omega

theorem ResOperand.desc_res_ne (r : ResOperand) : r.desc.res ≠ .unconstrained := by
  cases r with
  | binOp op a b => cases op <;> cases b <;> simp [ResOperand.desc, Operation.toRes]
  | _ => simp [ResOperand.desc]

theorem Instr.repr_wellFormed (ins : Instr) : ins.repr.1.WellFormed := by
  rcases ins with ⟨b, inc⟩
  cases b with
  | jump t rel => cases rel <;> cases inc <;> simp [Instr.repr, mkInstruction,
      Instruction.WellFormed, incApUpdate]
  | call t rel => cases rel <;> simp [Instr.repr, mkInstruction, Instruction.WellFormed]
  | addAp r => simp [Instr.repr, mkInstruction, Instruction.WellFormed, r.desc_res_ne]
  | assertEq a r => cases inc <;> simp [Instr.repr, mkInstruction, Instruction.WellFormed,
      r.desc_res_ne, incApUpdate]
  | qm31 _ op _ _ => cases op <;> cases inc <;>
      simp [Instr.repr, mkInstruction, Operation.toRes, Instruction.WellFormed, incApUpdate]
  | blake _ _ _ _ => cases inc <;> simp [Instr.repr, mkInstruction, Instruction.WellFormed, incApUpdate]
  | jnz t c => cases inc <;> simp [Instr.repr, mkInstruction, Instruction.WellFormed, incApUpdate]
  | ret => simp [Instr.repr, mkInstruction, Instruction.WellFormed]

theorem Instr.words_length (ins : Instr) : ins.words.length = ins.size := by
  unfold Instr.words Instr.size
  cases ins.repr.2 <;> rfl

theorem Register.toOp1Addr_ne_imm (r : Register) : r.toOp1Addr ≠ .imm := by
  cases r <;> simp [Register.toOp1Addr]

theorem ResOperand.desc_imm_isSome (r : ResOperand) :
    r.desc.imm.isSome = true ↔ r.desc.op1Addr = .imm := by
  cases r with
  | binOp op a b => cases b <;> simp [ResOperand.desc, Register.toOp1Addr_ne_imm]
  | _ => simp [ResOperand.desc, Register.toOp1Addr_ne_imm]

theorem Instr.size_eq (ins : Instr) : ins.size = ins.repr.1.size := by
  rcases ins with ⟨b, inc⟩
  cases b with
  | addAp r =>
    simp only [Instr.size, Instr.repr, Instruction.size, mkInstruction, r.desc_imm_isSome]
    split <;> simp_all
  | assertEq a r =>
    simp only [Instr.size, Instr.repr, Instruction.size, mkInstruction, r.desc_imm_isSome]
    split <;> simp_all
  | qm31 _ _ _ t =>
    simp only [Instr.size, Instr.repr, Instruction.size, mkInstruction, t.toRes.desc_imm_isSome]
    split <;> simp_all
  | blake _ _ block _ =>
    simp [Instr.size, Instr.repr, Instruction.size, mkInstruction, block.register.toOp1Addr_ne_imm]
  | call t _ =>
    simp only [Instr.size, Instr.repr, Instruction.size, mkInstruction, t.toRes.desc_imm_isSome]
    split <;> simp_all
  | jump t _ =>
    simp only [Instr.size, Instr.repr, Instruction.size, mkInstruction, t.toRes.desc_imm_isSome]
    split <;> simp_all
  | jnz t _ =>
    simp only [Instr.size, Instr.repr, Instruction.size, mkInstruction, t.toRes.desc_imm_isSome]
    split <;> simp_all
  | ret => rfl

end HairyCairoSpec.Casm
