//! Core hints: prover-supplied values attached to an instruction, kept structured (name, named
//! inputs, named output cells) so a certificate can say which cells a hint writes.
//!
//! Both of upstream's renderings are reproduced, so a CASM artifact matches the oracle's field for
//! field: [`Hint::debug`] is Rust's `Debug` of `Hint::Core(CoreHintBase::Core(..))` (the artifact's
//! `hints`), and [`Hint::python`] is `PythonicHint::get_pythonic_hint`
//! (`cairo-lang-casm-2.19.6/src/hints/mod.rs`, cited, not copied), which prefixes the
//! instruction's `text`.

use crate::instruction::Register;
use crate::operand::{CellRef, DerefOrImm, Operation, ResOperand};

/// A core hint, e.g. `TestLessThan { lhs, rhs } into { dst }`. For every hint the compiler emits,
/// upstream's field order is the inputs followed by the outputs.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Hint {
    /// Upstream's variant name, e.g. `TestLessThan`.
    pub name: &'static str,
    /// Named inputs.
    pub inputs: Vec<(&'static str, ResOperand)>,
    /// Named output cells.
    pub outputs: Vec<(&'static str, CellRef)>,
}

fn cell_debug(c: CellRef) -> String {
    let reg = if c.register == Register::Ap { "AP" } else { "FP" };
    format!("CellRef {{ register: {reg}, offset: {} }}", c.offset)
}

fn deref_or_imm_debug(d: &DerefOrImm) -> String {
    match d {
        DerefOrImm::Deref(c) => format!("Deref({})", cell_debug(*c)),
        DerefOrImm::Imm(v) => format!("Immediate(BigIntAsHex {{ value: {v} }})"),
    }
}

fn res_debug(r: &ResOperand) -> String {
    match r {
        ResOperand::Deref(c) => deref_or_imm_debug(&DerefOrImm::Deref(*c)),
        ResOperand::DoubleDeref(c, k) => format!("DoubleDeref({}, {k})", cell_debug(*c)),
        ResOperand::Imm(v) => deref_or_imm_debug(&DerefOrImm::Imm(v.clone())),
        ResOperand::BinOp(op, a, b) => format!(
            "BinOp(BinOpOperand {{ op: {}, a: {}, b: {} }})",
            if *op == Operation::Add { "Add" } else { "Mul" },
            cell_debug(*a),
            deref_or_imm_debug(b)
        ),
    }
}

/// Hints of upstream's `StarknetHint` (the rest are `CoreHint`s).
const STARKNET_HINTS: [&str; 1] = ["SystemCall"];

/// Upstream's `ResOperandAsAddressFormatter`.
fn as_address(r: &ResOperand) -> String {
    match r {
        ResOperand::Deref(c) => memory(*c),
        ResOperand::DoubleDeref(c, k) => format!("memory[{} + {k}]", memory(*c)),
        ResOperand::Imm(v) => v.to_string(),
        ResOperand::BinOp(op, a, b) => {
            let b = match b {
                DerefOrImm::Deref(c) => memory(*c),
                DerefOrImm::Imm(v) => v.to_string(),
            };
            let op = if *op == Operation::Add { " + " } else { " * " };
            format!("{}{op}{b}", memory(*a))
        }
    }
}

/// Upstream's `formatdoc!` blocks: each line after a newline, and a final newline.
fn block(lines: &[String]) -> String {
    let mut out = String::new();
    for l in lines {
        out.push('\n');
        out.push_str(l);
    }
    out.push('\n');
    out
}

fn memory(c: CellRef) -> String {
    format!("memory{c}")
}

/// Upstream's `ResOperandAsIntegerFormatter`.
fn as_integer(r: &ResOperand) -> String {
    match r {
        ResOperand::Deref(c) => memory(*c),
        ResOperand::DoubleDeref(c, k) => format!("memory[{} + {k}]", memory(*c)),
        ResOperand::Imm(v) => v.to_string(),
        ResOperand::BinOp(op, a, b) => {
            let b = match b {
                DerefOrImm::Deref(c) => memory(*c),
                DerefOrImm::Imm(v) => v.to_string(),
            };
            let op = if *op == Operation::Add { " + " } else { " * " };
            format!("({}{op}{b}) % PRIME", memory(*a))
        }
    }
}

impl Hint {
    /// The cells the hint writes.
    pub fn output_cells(&self) -> impl Iterator<Item = CellRef> + '_ {
        self.outputs.iter().map(|(_, c)| *c)
    }

    /// Rust's `Debug` rendering, e.g.
    /// `Core(Core(AllocSegment { dst: CellRef { register: AP, offset: 0 } }))`.
    pub fn debug(&self) -> String {
        let fields: Vec<String> = self
            .inputs
            .iter()
            .map(|(n, r)| format!("{n}: {}", res_debug(r)))
            .chain(self.outputs.iter().map(|(n, c)| format!("{n}: {}", cell_debug(*c))))
            .collect();
        if STARKNET_HINTS.contains(&self.name) {
            format!("Starknet({} {{ {} }})", self.name, fields.join(", "))
        } else {
            format!("Core(Core({} {{ {} }}))", self.name, fields.join(", "))
        }
    }

    /// Upstream's Python rendering, or `None` for a hint this module does not know.
    pub fn python(&self) -> Option<String> {
        let ins: Vec<&ResOperand> = self.inputs.iter().map(|(_, r)| r).collect();
        let outs: Vec<CellRef> = self.output_cells().collect();
        let pair = |a: CellRef, b: CellRef| format!("({}, {})", memory(a), memory(b));
        Some(match (self.name, ins.as_slice(), outs.as_slice()) {
            ("AllocSegment", [], [dst]) => format!("{} = segments.add()", memory(*dst)),
            ("TestLessThan", [lhs, rhs], [dst]) => {
                format!("{} = {} < {}", memory(*dst), as_integer(lhs), as_integer(rhs))
            }
            ("TestLessThanOrEqual", [lhs, rhs], [dst]) => {
                format!("{} = {} <= {}", memory(*dst), as_integer(lhs), as_integer(rhs))
            }
            ("WideMul128", [lhs, rhs], [high, low]) => format!(
                "{} = divmod({} * {}, 2**128)",
                pair(*high, *low),
                as_integer(lhs),
                as_integer(rhs)
            ),
            ("DivMod", [lhs, rhs], [q, r]) => {
                format!("{} = divmod({}, {})", pair(*q, *r), as_integer(lhs), as_integer(rhs))
            }
            ("TestLessThanOrEqualAddress", [lhs, rhs], [dst]) => {
                format!("{} = {} <= {}", memory(*dst), as_address(lhs), as_address(rhs))
            }
            ("SquareRoot", [v], [dst]) => block(&[
                "import math".into(),
                format!("{} = math.isqrt({})", memory(*dst), as_integer(v)),
            ]),
            ("Uint256SquareRoot", [lo, hi], [s0, s1, rl, rh, ge]) => block(&[
                "import math;".into(),
                format!("value = {} + {} * 2**128", as_integer(lo), as_integer(hi)),
                "root = math.isqrt(value)".into(),
                "remainder = value - root ** 2".into(),
                format!("{} = root & 0xFFFFFFFFFFFFFFFF", memory(*s0)),
                format!("{} = root >> 64", memory(*s1)),
                format!("{} = remainder & 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF", memory(*rl)),
                format!("{} = remainder >> 128", memory(*rh)),
                format!("{} = root * 2 - remainder >= 2**128", memory(*ge)),
            ]),
            ("SystemCall", [system], []) => {
                format!("syscall_handler.syscall(syscall_ptr={})", as_address(system))
            }
            ("RandomEcPoint", [], [x, y]) => block(&[
                "from starkware.crypto.signature.signature import ALPHA, BETA, FIELD_PRIME".into(),
                "from starkware.python.math_utils import random_ec_point".into(),
                format!("{} = random_ec_point(FIELD_PRIME, ALPHA, BETA)", pair(*x, *y)),
            ]),
            ("AllocConstantSize", [size], [dst]) => block(&[
                "if '__boxed_segment' not in globals():".into(),
                "    __boxed_segment = segments.add()".into(),
                format!("{} = __boxed_segment", memory(*dst)),
                format!("__boxed_segment += {}", as_integer(size)),
            ]),
            _ => return None,
        })
    }
}
