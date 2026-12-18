//! Non-Stone instructions and their operand layouts. References in
//! cairo-lang-sierra-to-casm 2.19.6: invocations/blake.rs and invocations/qm31.rs.
use super::{Add, Div, Mul, Sub, input_buffer, input_deref, input_deref_or_imm, singles, temp_op};
use crate::builder::{Built, CasmBuilder, Var};
use crate::expression::CellExpr;
use crate::invocation::{Compiled, Ctx, InvocationError, Invoked, build, build_from_casm};
use crate::registry::{FeltOp, u128_bound};
use hc_casm::{Body, CasmInstr, CellRef, Hint, ResOperand};

const RADIX: u64 = 1 << 36;

pub(super) fn blake(ctx: &Ctx<'_>, last: bool) -> Invoked<Compiled> {
    let inputs = singles(ctx, 3)?;
    let ptr = |i: usize| {
        inputs[i].to_deref().ok_or_else(|| {
            InvocationError::InvalidArgument("BLAKE2s expects dereferenced operands".into())
        })
    };
    let mut code =
        CasmInstr::new(Body::Blake { state: ptr(0)?, count: ptr(1)?, block: ptr(2)?, last }, true);
    code.hints.push(Hint {
        name: "AllocConstantSize",
        inputs: vec![("size", ResOperand::Imm(8.into()))],
        outputs: vec![("dst", CellRef::ap(0))],
    });
    build(ctx, vec![code], vec![], vec![vec![vec![CellExpr::Deref(CellRef::ap(-1))]]])
}

pub(super) fn binary(ctx: &Ctx<'_>, operation: FeltOp) -> Invoked<Compiled> {
    let cells = singles(ctx, 2)?;
    let mut b = CasmBuilder::default();
    let lhs = input_deref(&mut b, &cells[0])?;
    let rhs = input_deref_or_imm(&mut b, &cells[1])?;
    let op = match operation {
        FeltOp::Add => Add,
        FeltOp::Sub => Sub,
        FeltOp::Mul => Mul,
        FeltOp::Div => Div,
    };
    let expr = b.bin_op(op, lhs, rhs)?;
    let result = b.tempvar();
    b.qm31_eq(result, expr)?;
    build_from_casm(ctx, b, vec![("Fallthrough", vec![vec![result]], None)])
}

pub(super) fn pack(ctx: &Ctx<'_>) -> Invoked<Compiled> {
    let cells = singles(ctx, 4)?;
    let mut b = CasmBuilder::default();
    let mut acc = input_deref(&mut b, &cells[3])?;
    let radix = b.constant(RADIX);
    for c in cells[..3].iter().rev() {
        let limb = input_deref(&mut b, c)?;
        let scaled = temp_op(&mut b, Mul, acc, radix)?;
        acc = temp_op(&mut b, Add, scaled, limb)?;
    }
    build_from_casm(ctx, b, vec![("Fallthrough", vec![vec![acc]], None)])
}

fn split(b: &mut CasmBuilder, value: Var, radix: Var) -> Built<(Var, Var)> {
    let digit = b.tempvar();
    let rest = b.tempvar();
    b.hint(
        "DivMod",
        &[("lhs", value), ("rhs", radix)],
        &[("quotient", rest), ("remainder", digit)],
    )?;
    Ok((digit, rest))
}

// Reconstruct in descending order. In addition to the four individual
// checks the sum must fit in the space allocated to a single packed limb.
pub(super) fn unpack(ctx: &Ctx<'_>) -> Invoked<Compiled> {
    let input = singles(ctx, 2)?;
    let mut b = CasmBuilder::default();
    let rc = input_buffer(&mut b, 5, &input[0])?;
    let packed = input_deref(&mut b, &input[1])?;
    let radix = b.constant(RADIX);
    let (lo, first) = split(&mut b, packed, radix)?;
    let (mid_lo, second) = split(&mut b, first, radix)?;
    let (mid_hi, hi) = split(&mut b, second, radix)?;
    for (whole, high, low) in [(second, hi, mid_hi), (first, second, mid_lo), (packed, first, lo)] {
        let scaled = temp_op(&mut b, Mul, high, radix)?;
        b.assert_bin_op(whole, Add, scaled, low)?;
    }
    let limbs = [lo, mid_lo, mid_hi, hi];
    for digit in limbs {
        b.buffer_write_and_inc(rc, digit)?;
    }
    let left = temp_op(&mut b, Add, lo, mid_lo)?;
    let right = temp_op(&mut b, Add, mid_hi, hi)?;
    let sum = temp_op(&mut b, Add, left, right)?;
    let offset = b.constant(u128_bound() - RADIX);
    let bound = temp_op(&mut b, Add, sum, offset)?;
    b.buffer_write_and_inc(rc, bound)?;
    let outputs = std::iter::once(rc).chain(limbs).map(|v| vec![v]).collect();
    build_from_casm(ctx, b, vec![("Fallthrough", outputs, None)])
}
