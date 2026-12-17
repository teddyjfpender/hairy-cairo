//! The decoded form of one CASM instruction word.

/// An address register.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Register {
    /// Allocation pointer.
    Ap,
    /// Frame pointer.
    Fp,
}

/// Where the second operand is read from.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Op1Addr {
    /// The immediate word following the instruction.
    Imm,
    /// `[ap + off2]`.
    Ap,
    /// `[fp + off2]`.
    Fp,
    /// `[op0 + off2]`.
    Op0,
}

/// How the result is computed from the operands.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Res {
    /// `res = op1`.
    Op1,
    /// `res = op0 + op1`.
    Add,
    /// `res = op0 * op1`.
    Mul,
    /// No result constraint; only legal with [`PcUpdate::Jnz`].
    Unconstrained,
}

/// How `pc` advances.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum PcUpdate {
    /// `pc += size`.
    Regular,
    /// `pc = res`.
    Jump,
    /// `pc += res`.
    JumpRel,
    /// `pc += (dst == 0) ? size : op1`.
    Jnz,
}

/// How `ap` advances.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ApUpdate {
    /// Unchanged.
    Regular,
    /// `ap += res`.
    Add,
    /// `ap += 1`.
    Add1,
    /// `ap += 2`; exactly the `call` opcode.
    Add2,
}

/// The instruction's opcode.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Opcode {
    /// No assertion.
    Nop,
    /// `assert dst == res`.
    AssertEq,
    /// Push frame and jump.
    Call,
    /// Pop frame and return.
    Ret,
}

/// The opcode extension stored above bit 63.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum OpcodeExtension {
    /// The original Cairo instruction set.
    Stone,
    /// Blake2s compression.
    Blake2s,
    /// Blake2s finalisation.
    Blake2sFinalize,
    /// QM31 arithmetic.
    Qm31,
}

/// One decoded instruction. Field names follow the Cairo paper (off0 = dst, off1 = op0, off2 = op1).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Instruction {
    /// Destination offset.
    pub off0: i16,
    /// First operand offset.
    pub off1: i16,
    /// Second operand offset.
    pub off2: i16,
    /// Base register of the destination.
    pub dst_register: Register,
    /// Base register of the first operand.
    pub op0_register: Register,
    /// Source of the second operand.
    pub op1_addr: Op1Addr,
    /// Result logic.
    pub res: Res,
    /// Program counter update.
    pub pc_update: PcUpdate,
    /// Allocation pointer update.
    pub ap_update: ApUpdate,
    /// Opcode.
    pub opcode: Opcode,
    /// Opcode extension.
    pub opcode_extension: OpcodeExtension,
}

impl Instruction {
    /// Number of words the instruction occupies: two when it carries an immediate.
    pub fn size(&self) -> u8 {
        if self.op1_addr == Op1Addr::Imm { 2 } else { 1 }
    }
}
