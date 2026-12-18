//! Cell expressions: what a Sierra variable is in CASM terms, possibly not yet materialised
//! (deferred). Behaviour follows upstream `cairo-lang-casm-2.19.6/src/cell_expression.rs` and
//! `ap_change.rs` (cited, not copied).

use std::fmt;

use hc_casm::{CellRef, DerefOrImm, Register, ResOperand};
use num_bigint::BigInt;
use num_traits::Zero;

/// The four operators a deferred expression may carry.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CellOperator {
    /// `+`.
    Add,
    /// `-`.
    Sub,
    /// `*`.
    Mul,
    /// `/`.
    Div,
}

/// A value expressed in terms of memory cells.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CellExpr {
    /// `[c]`.
    Deref(CellRef),
    /// `[[c] + k]`.
    DoubleDeref(CellRef, i16),
    /// A constant.
    Imm(BigInt),
    /// `[a] op b`.
    BinOp(CellOperator, CellRef, DerefOrImm),
}

/// How far `ap` moved.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ApChange {
    /// By a known amount.
    Known(usize),
    /// By an unknown amount.
    Unknown,
}

/// Rebases an `ap`-relative cell after `ap` moved forward `n`; `None` on `i16` overflow.
pub fn cell_apply_known(n: usize, c: CellRef) -> Option<CellRef> {
    match c.register {
        Register::Fp => Some(c),
        Register::Ap => {
            let n = i16::try_from(n).ok()?;
            Some(CellRef::ap(c.offset.checked_sub(n)?))
        }
    }
}

fn d_or_i_apply_known(n: usize, d: &DerefOrImm) -> Option<DerefOrImm> {
    Some(match d {
        DerefOrImm::Deref(c) => DerefOrImm::Deref(cell_apply_known(n, *c)?),
        DerefOrImm::Imm(v) => DerefOrImm::Imm(v.clone()),
    })
}

/// [`cell_apply_known`] on a `res` operand.
pub fn res_apply_known(n: usize, r: &ResOperand) -> Option<ResOperand> {
    Some(match r {
        ResOperand::Deref(c) => ResOperand::Deref(cell_apply_known(n, *c)?),
        ResOperand::DoubleDeref(c, k) => ResOperand::DoubleDeref(cell_apply_known(n, *c)?, *k),
        ResOperand::Imm(v) => ResOperand::Imm(v.clone()),
        ResOperand::BinOp(op, a, b) => {
            ResOperand::BinOp(*op, cell_apply_known(n, *a)?, d_or_i_apply_known(n, b)?)
        }
    })
}

impl CellExpr {
    /// [`cell_apply_known`] on every cell.
    pub fn apply_known(&self, n: usize) -> Option<Self> {
        Some(match self {
            Self::Deref(c) => Self::Deref(cell_apply_known(n, *c)?),
            Self::DoubleDeref(c, k) => Self::DoubleDeref(cell_apply_known(n, *c)?, *k),
            Self::Imm(v) => Self::Imm(v.clone()),
            Self::BinOp(op, a, b) => {
                Self::BinOp(*op, cell_apply_known(n, *a)?, d_or_i_apply_known(n, b)?)
            }
        })
    }

    /// Survives an unknown `ap` change: mentions no `ap` cell.
    pub fn can_apply_unknown(&self) -> bool {
        let fp_only = |c: &CellRef| c.register == Register::Fp;
        match self {
            Self::Deref(c) | Self::DoubleDeref(c, _) => fp_only(c),
            Self::Imm(_) => true,
            Self::BinOp(_, a, b) => {
                fp_only(a)
                    && match b {
                        DerefOrImm::Deref(c) => fp_only(c),
                        DerefOrImm::Imm(_) => true,
                    }
            }
        }
    }

    /// Upstream `ApplyApChange::apply_ap_change`; `None` if it cannot follow the change.
    pub fn apply_ap_change(&self, change: ApChange) -> Option<Self> {
        match change {
            ApChange::Unknown => self.can_apply_unknown().then(|| self.clone()),
            ApChange::Known(n) => self.apply_known(n),
        }
    }

    /// The cell, if a plain deref.
    pub fn to_deref(&self) -> Option<CellRef> {
        match self {
            Self::Deref(c) => Some(*c),
            _ => None,
        }
    }

    /// The operand, if a deref or an immediate.
    pub fn to_deref_or_imm(&self) -> Option<DerefOrImm> {
        match self {
            Self::Deref(c) => Some(DerefOrImm::Deref(*c)),
            Self::Imm(v) => Some(DerefOrImm::Imm(v.clone())),
            _ => None,
        }
    }

    /// `[c]` or `[c] + k` (k an `i32`) as a base cell and offset.
    pub(crate) fn to_deref_with_offset(&self) -> Option<(CellRef, i64)> {
        match self {
            Self::Deref(c) => Some((*c, 0)),
            Self::BinOp(CellOperator::Add, c, DerefOrImm::Imm(k)) => {
                let k = i32::try_from(k).ok()?;
                Some((*c, i64::from(k)))
            }
            _ => None,
        }
    }

    /// A buffer pointer that can be advanced `slack` more times without leaving `i16`.
    pub fn to_buffer(&self, slack: i64) -> Option<Self> {
        let (base, k) = self.to_deref_with_offset()?;
        let fits = |x: i64| i16::try_from(x).is_ok();
        (fits(k) && fits(k + slack)).then(|| add_with_const(base, &BigInt::from(k)))
    }
}

/// `[c] + k`, simplified to `[c]` when `k = 0`.
pub fn add_with_const(c: CellRef, k: &BigInt) -> CellExpr {
    if k.is_zero() {
        CellExpr::Deref(c)
    } else {
        CellExpr::BinOp(CellOperator::Add, c, DerefOrImm::Imm(k.clone()))
    }
}

impl fmt::Display for CellExpr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Deref(c) => c.fmt(f),
            Self::DoubleDeref(c, k) => write!(f, "[{c} + {k}]"),
            Self::Imm(v) => v.fmt(f),
            Self::BinOp(op, a, b) => {
                let op = match op {
                    CellOperator::Add => "+",
                    CellOperator::Sub => "-",
                    CellOperator::Mul => "*",
                    CellOperator::Div => "/",
                };
                write!(f, "{a} {op} {b}")
            }
        }
    }
}
