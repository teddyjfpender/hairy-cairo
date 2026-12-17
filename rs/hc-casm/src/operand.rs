//! Operands of assembly-level CASM instructions, rendered as upstream renders them
//! (`cairo-lang-casm-2.19.6/src/operand.rs`, cited, not copied).

use std::fmt;

use num_bigint::BigInt;

use crate::instruction::Register;

/// `[ap + k]` or `[fp + k]`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct CellRef {
    /// Base register.
    pub register: Register,
    /// Offset.
    pub offset: i16,
}

impl CellRef {
    /// `[ap + k]`.
    pub fn ap(offset: i16) -> Self {
        Self { register: Register::Ap, offset }
    }

    /// `[fp + k]`.
    pub fn fp(offset: i16) -> Self {
        Self { register: Register::Fp, offset }
    }
}

impl fmt::Display for CellRef {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let reg = if self.register == Register::Ap { "ap" } else { "fp" };
        write!(f, "[{reg} + {}]", self.offset)
    }
}

/// A memory cell or an immediate. Immediates stay unreduced and possibly negative, because the
/// bytecode prints them that way.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum DerefOrImm {
    /// `[c]`.
    Deref(CellRef),
    /// A constant.
    Imm(BigInt),
}

impl fmt::Display for DerefOrImm {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Deref(c) => c.fmt(f),
            Self::Imm(v) => v.fmt(f),
        }
    }
}

/// The two operations the VM's `res` computes.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Operation {
    /// `+`.
    Add,
    /// `*`.
    Mul,
}

/// The right-hand side of an `assert_eq` (and the operand of `ap +=`).
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ResOperand {
    /// `[c]`.
    Deref(CellRef),
    /// `[[c] + k]`.
    DoubleDeref(CellRef, i16),
    /// A constant.
    Imm(BigInt),
    /// `[a] op b`.
    BinOp(Operation, CellRef, DerefOrImm),
}

impl fmt::Display for ResOperand {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Deref(c) => c.fmt(f),
            Self::DoubleDeref(c, k) => write!(f, "[{c} + {k}]"),
            Self::Imm(v) => v.fmt(f),
            Self::BinOp(op, a, b) => {
                write!(f, "{a} {} {b}", if *op == Operation::Add { "+" } else { "*" })
            }
        }
    }
}

impl From<DerefOrImm> for ResOperand {
    fn from(value: DerefOrImm) -> Self {
        match value {
            DerefOrImm::Deref(c) => Self::Deref(c),
            DerefOrImm::Imm(v) => Self::Imm(v),
        }
    }
}
