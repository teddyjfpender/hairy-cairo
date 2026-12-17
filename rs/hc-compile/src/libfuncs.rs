//! The libfunc bodies of the supported subset.
//!
//! Each body follows its upstream counterpart statement for statement, because the order of
//! allocations, assertions and labels decides the bytes. Upstream files, under
//! `cairo-lang-sierra-to-casm-2.19.6/src/invocations/` (cited, not copied): `felt252.rs`,
//! `misc.rs`, `mem.rs`, `function_call.rs`, `const_type.rs`, `structure.rs`, `enm.rs`,
//! `int/mod.rs`, `int/unsigned.rs`, `int/unsigned128.rs`, `int/bounded.rs` (`build_div_rem`),
//! `casts.rs` and `array.rs`.

// Variable names follow the upstream bodies (`a`, `b`, `q`, `r`, ...) so the two read side by side.
#![allow(clippy::many_single_char_names)]
use hc_casm::{Body, CasmInstr, CellRef, DerefOrImm, ResOperand};
use hc_sierra::{BranchTarget, TypeId};
use num_bigint::BigInt;

use num_traits::{One, Zero};

use crate::builder::{Built, CasmBuilder, Var};
use crate::expression::{CellExpr, CellOperator};
use crate::invocation::{
    Compiled, Ctx, InvocationError, Invoked, Reloc, build, build_from_casm, internal,
    non_fallthrough_target, references_on_stack,
};
use crate::registry::{FeltOp, Kind, Range, UintWidth, prime, u128_bound, variant_selector};

use CellOperator::{Add, Div, Mul, Sub};

/// Compiles one invocation (upstream `compile_invocation`).
pub fn compile_invocation(ctx: &Ctx<'_>) -> Invoked<Compiled> {
    match &ctx.lf.kind {
        Kind::FeltBinOp(op) => felt_bin_op(ctx, *op, None),
        Kind::FeltBinOpConst(op, c) => felt_bin_op(ctx, *op, Some(c)),
        Kind::FeltConst(c) | Kind::UintConst(c) => {
            build(ctx, vec![], vec![], vec![vec![vec![CellExpr::Imm(c.clone())]]])
        }
        Kind::FeltIsZero | Kind::UintIsZero => is_zero(ctx),
        Kind::StoreTemp(t) => store_temp(ctx, *t),
        Kind::Rename | Kind::UintToFelt | Kind::Upcast | Kind::UnwrapNonZero => identity(ctx),
        Kind::Drop | Kind::EnableApTracking | Kind::DisableApTracking | Kind::RevokeApTracking => {
            build(ctx, vec![], vec![], vec![vec![]])
        }
        Kind::Dup | Kind::SnapshotTake => duplicate(ctx),
        Kind::Jump => unconditional_jump(ctx),
        Kind::BranchAlign => branch_align(ctx),
        Kind::FunctionCall(f) => function_call(ctx, *f),
        Kind::ConstAsImmediate(c) => {
            let values = ctx.reg.const_values(*c).map_err(InvocationError::InvalidArgument)?;
            build(ctx, vec![], vec![], vec![vec![values.into_iter().map(CellExpr::Imm).collect()]])
        }
        Kind::StructConstruct => build(ctx, vec![], vec![], vec![vec![ref_cells(ctx).concat()]]),
        Kind::StructDeconstruct(t) => struct_deconstruct(ctx, *t),
        Kind::EnumInit(idx, n) => enum_init(ctx, *idx, *n),
        Kind::EnumMatch(t) => enum_match(ctx, *t),
        Kind::UintWideMul => small_wide_mul(ctx),
        Kind::UintOverflowingAdd(UintWidth::U128) => u128_overflowing_add(ctx),
        Kind::UintOverflowingAdd(w) => small_overflowing_add(ctx, &w.limit()),
        Kind::UintOverflowingSub(w) => small_diff(ctx, &w.limit()),
        Kind::UintEq => cell_eq(ctx),
        Kind::UintDivmod(w) => div_rem(ctx, &Range::new(0, w.limit()), &Range::new(1, w.limit())),
        Kind::U128GuaranteeMul => u128_guarantee_mul(ctx),
        Kind::U128MulGuaranteeVerify => u128_mul_guarantee_verify(ctx),
        Kind::Downcast(to, above, below) => downcast(ctx, to, *above, *below),
        Kind::ArrayNew => array_new(ctx),
        Kind::ArrayAppend => array_append(ctx),
    }
}

fn ref_cells(ctx: &Ctx<'_>) -> Vec<Vec<CellExpr>> {
    ctx.refs.iter().map(|r| r.cells.clone()).collect()
}

/// Exactly `n` single-cell arguments.
fn singles(ctx: &Ctx<'_>, n: usize) -> Invoked<Vec<CellExpr>> {
    if ctx.refs.len() != n {
        return Err(InvocationError::InvalidArgument(format!("expected {n} arguments")));
    }
    ctx.refs
        .iter()
        .map(|r| match r.cells.as_slice() {
            [c] => Ok(c.clone()),
            _ => Err(InvocationError::InvalidArgument("expected a single-cell argument".into())),
        })
        .collect()
}

fn sized(ctx: &Ctx<'_>, t: TypeId) -> Invoked<usize> {
    ctx.reg.type_size(t).map_or_else(|| internal("unsized type"), Ok)
}

fn unmet<T>() -> Built<T> {
    Err(crate::builder::BuildError(
        "one of the arguments does not satisfy the libfunc's requirements".into(),
    ))
}

/// `deref x;`
fn input_deref(b: &mut CasmBuilder, e: &CellExpr) -> Built<Var> {
    match e.to_deref() {
        Some(c) => Ok(b.add_var(CellExpr::Deref(c))),
        None => unmet(),
    }
}

/// `deref_or_immediate x;`
fn input_deref_or_imm(b: &mut CasmBuilder, e: &CellExpr) -> Built<Var> {
    match e.to_deref_or_imm() {
        Some(DerefOrImm::Deref(c)) => Ok(b.add_var(CellExpr::Deref(c))),
        Some(DerefOrImm::Imm(v)) => Ok(b.add_var(CellExpr::Imm(v))),
        None => unmet(),
    }
}

/// `buffer(slack) x;`
fn input_buffer(b: &mut CasmBuilder, slack: i64, e: &CellExpr) -> Built<Var> {
    match e.to_buffer(slack) {
        Some(x) => Ok(b.add_var(x)),
        None => unmet(),
    }
}

fn identity(ctx: &Ctx<'_>) -> Invoked<Compiled> {
    build(ctx, vec![], vec![], vec![ref_cells(ctx)])
}

fn duplicate(ctx: &Ctx<'_>) -> Invoked<Compiled> {
    match ref_cells(ctx).as_slice() {
        [e] => build(ctx, vec![], vec![], vec![vec![e.clone(), e.clone()]]),
        _ => Err(InvocationError::InvalidArgument("dup takes one argument".into())),
    }
}

fn struct_deconstruct(ctx: &Ctx<'_>, t: TypeId) -> Invoked<Compiled> {
    let cells = ref_cells(ctx);
    let ([cells], [branch]) = (cells.as_slice(), ctx.lf.sig.branches.as_slice()) else {
        return Err(InvocationError::InvalidArgument(
            "struct_deconstruct takes one argument".into(),
        ));
    };
    if cells.len() != sized(ctx, t)? {
        return Err(InvocationError::InvalidArgument("struct size mismatch".into()));
    }
    let mut rest = cells.as_slice();
    let mut parts = Vec::with_capacity(branch.vars.len());
    for v in &branch.vars {
        let n = sized(ctx, v.ty)?.min(rest.len());
        parts.push(rest[..n].to_vec());
        rest = &rest[n..];
    }
    build(ctx, vec![], vec![], vec![parts])
}

fn enum_init(ctx: &Ctx<'_>, idx: usize, n: usize) -> Invoked<Compiled> {
    let cells = ref_cells(ctx);
    let sig = &ctx.lf.sig;
    let ([cells], [variant], [branch]) =
        (cells.as_slice(), sig.params.as_slice(), sig.branches.as_slice())
    else {
        return internal("malformed enum_init");
    };
    let [enum_out] = branch.vars.as_slice() else { return internal("malformed enum_init") };
    let variant_size = sized(ctx, *variant)?;
    if cells.len() != variant_size {
        return Err(InvocationError::InvalidArgument("enum variant size mismatch".into()));
    }
    let enum_size = sized(ctx, enum_out.ty)?;
    let mut out = vec![CellExpr::Imm(BigInt::from(variant_selector(n, idx)))];
    let padding = enum_size
        .checked_sub(1 + variant_size)
        .ok_or_else(|| InvocationError::Internal("enum smaller than its variant".into()))?;
    out.extend(std::iter::repeat_n(CellExpr::Imm(BigInt::zero()), padding));
    out.extend(cells.iter().cloned());
    build(ctx, vec![], vec![], vec![vec![out]])
}

fn enum_match(ctx: &Ctx<'_>, t: TypeId) -> Invoked<Compiled> {
    let cells = ref_cells(ctx);
    let [cells] = cells.as_slice() else {
        return Err(InvocationError::InvalidArgument("enum_match takes one argument".into()));
    };
    let size = sized(ctx, t)?;
    if cells.len() != size || size == 0 {
        return Err(InvocationError::InvalidArgument("enum size mismatch".into()));
    }
    let selector = cells[0]
        .to_deref()
        .ok_or_else(|| InvocationError::InvalidArgument("enum selector is not a deref".into()))?;
    let inner = &cells[1..];
    let mut outputs = Vec::new();
    for b in &ctx.lf.sig.branches {
        let [o] = b.vars.as_slice() else { return internal("enum_match branches have one output") };
        let s = sized(ctx, o.ty)?;
        let start = inner
            .len()
            .checked_sub(s)
            .ok_or_else(|| InvocationError::Internal("variant".into()))?;
        outputs.push(vec![inner[start..].to_vec()]);
    }
    let targets = ctx.inv.branches[1..]
        .iter()
        .map(|b| match b.target {
            BranchTarget::Statement(s) => Ok(s),
            BranchTarget::Fallthrough => internal("malformed invocation"),
        })
        .collect::<Invoked<Vec<usize>>>()?;
    let zero = || DerefOrImm::Imm(BigInt::zero());
    if ctx.inv.branches.len() <= 2 {
        match targets.as_slice() {
            [] => build(ctx, vec![], vec![], outputs),
            [t1] => build(
                ctx,
                vec![CasmInstr::new(Body::Jnz { condition: selector, target: zero() }, false)],
                vec![Reloc { instruction: 0, statement: *t1 }],
                outputs,
            ),
            _ => internal("unreachable"),
        }
    } else {
        let mut instrs = vec![CasmInstr::new(
            Body::Jump { relative: true, target: DerefOrImm::Deref(selector) },
            false,
        )];
        instrs.extend(
            targets
                .iter()
                .map(|_| CasmInstr::new(Body::Jump { relative: true, target: zero() }, false)),
        );
        let relocs = targets
            .iter()
            .rev()
            .enumerate()
            .map(|(i, s)| Reloc { instruction: i + 1, statement: *s })
            .collect();
        build(ctx, instrs, relocs, outputs)
    }
}

fn store_temp(ctx: &Ctx<'_>, t: TypeId) -> Invoked<Compiled> {
    let cells = ref_cells(ctx);
    let [cells] = cells.as_slice() else {
        return Err(InvocationError::InvalidArgument("store_temp takes one argument".into()));
    };
    let size = sized(ctx, t)?;
    let dst = CellRef::ap(0);
    let mut instrs = Vec::with_capacity(cells.len());
    for (k, cell) in cells.iter().enumerate() {
        let e = cell
            .apply_known(k)
            .ok_or_else(|| InvocationError::Internal("ap overflow in store_temp".into()))?;
        let body = match e {
            CellExpr::Deref(c) => Body::AssertEq(dst, ResOperand::Deref(c)),
            CellExpr::DoubleDeref(c, o) => Body::AssertEq(dst, ResOperand::DoubleDeref(c, o)),
            CellExpr::Imm(v) => Body::AssertEq(dst, ResOperand::Imm(v)),
            CellExpr::BinOp(Add, a, b) => {
                Body::AssertEq(dst, ResOperand::BinOp(hc_casm::Operation::Add, a, b))
            }
            CellExpr::BinOp(Mul, a, b) => {
                Body::AssertEq(dst, ResOperand::BinOp(hc_casm::Operation::Mul, a, b))
            }
            CellExpr::BinOp(Sub, a, b) => {
                Body::AssertEq(a, ResOperand::BinOp(hc_casm::Operation::Add, dst, b))
            }
            CellExpr::BinOp(Div, a, b) => {
                Body::AssertEq(a, ResOperand::BinOp(hc_casm::Operation::Mul, dst, b))
            }
        };
        instrs.push(CasmInstr::new(body, true));
    }
    let size =
        i16::try_from(size).map_err(|_| InvocationError::Internal("type too large".into()))?;
    let out = (-size..0).map(|i| CellExpr::Deref(CellRef::ap(i))).collect();
    build(ctx, instrs, vec![], vec![vec![out]])
}

fn unconditional_jump(ctx: &Ctx<'_>) -> Invoked<Compiled> {
    let [b] = ctx.inv.branches.as_slice() else { return internal("malformed invocation") };
    let BranchTarget::Statement(s) = b.target else { return internal("malformed invocation") };
    let mut builder = CasmBuilder::default();
    builder.jump("Target")?;
    build_from_casm(ctx, builder, vec![("Target", vec![], Some(s))])
}

fn branch_align(ctx: &Ctx<'_>) -> Invoked<Compiled> {
    let fix = ctx.md.variable_values.get(&ctx.idx).copied().unwrap_or(0);
    let instrs = if fix > 0 {
        vec![CasmInstr::new(Body::AddAp(ResOperand::Imm(BigInt::from(fix))), false)]
    } else {
        vec![]
    };
    build(ctx, instrs, vec![], vec![vec![]])
}

fn function_call(ctx: &Ctx<'_>, f: hc_sierra::FunctionId) -> Invoked<Compiled> {
    if !references_on_stack(ctx.refs) {
        return Err(InvocationError::InvalidArgument(
            "function arguments are not on the stack".into(),
        ));
    }
    let ret_types = &ctx.lf.sig.branches[0].vars;
    let sizes = ret_types.iter().map(|v| sized(ctx, v.ty)).collect::<Invoked<Vec<usize>>>()?;
    let entry = ctx
        .reg
        .function_entry(f)
        .ok_or_else(|| InvocationError::Internal("unknown function".into()))?;
    // Results end at [ap - 1], in order.
    let mut offset: i32 = -1;
    let mut refs: Vec<Vec<CellExpr>> = Vec::with_capacity(sizes.len());
    for &s in sizes.iter().rev() {
        let s = i32::try_from(s).map_err(|_| InvocationError::Internal("size".into()))?;
        let cells = (offset - s + 1..=offset)
            .map(|i| i16::try_from(i).map(|i| CellExpr::Deref(CellRef::ap(i))))
            .collect::<Result<Vec<_>, _>>()
            .map_err(|_| InvocationError::Internal("offset".into()))?;
        refs.push(cells);
        offset -= s;
    }
    refs.reverse();
    build(
        ctx,
        vec![CasmInstr::new(
            Body::Call { relative: true, target: DerefOrImm::Imm(BigInt::zero()) },
            false,
        )],
        vec![Reloc { instruction: 0, statement: entry }],
        vec![refs],
    )
}

fn felt_bin_op(ctx: &Ctx<'_>, op: FeltOp, constant: Option<&BigInt>) -> Invoked<Compiled> {
    let cells = singles(ctx, if constant.is_some() { 1 } else { 2 })?;
    let mut b = CasmBuilder::default();
    let (x, y) = match (cells.as_slice(), constant) {
        ([a, c], None) => (input_deref(&mut b, a)?, input_deref_or_imm(&mut b, c)?),
        ([a], Some(c)) => {
            let x = input_deref(&mut b, a)?;
            (x, b.constant(c.clone()))
        }
        _ => return internal("wrong argument count"),
    };
    let res = match op {
        FeltOp::Add => b.bin_op(Add, x, y)?,
        FeltOp::Sub => b.bin_op(Sub, x, y)?,
        FeltOp::Mul => b.bin_op(Mul, x, y)?,
        FeltOp::Div => {
            let r = b.tempvar();
            b.assert_bin_op(r, Div, x, y)?;
            r
        }
    };
    build_from_casm(ctx, b, vec![("Fallthrough", vec![vec![res]], None)])
}

fn is_zero(ctx: &Ctx<'_>) -> Invoked<Compiled> {
    let cells = singles(ctx, 1)?;
    let t = non_fallthrough_target(ctx)?;
    let mut b = CasmBuilder::default();
    let value = input_deref(&mut b, &cells[0])?;
    b.jump_nz(value, "Target")?;
    build_from_casm(
        ctx,
        b,
        vec![("Fallthrough", vec![], None), ("Target", vec![vec![value]], Some(t))],
    )
}

fn cell_eq(ctx: &Ctx<'_>) -> Invoked<Compiled> {
    let cells = singles(ctx, 2)?;
    let t = non_fallthrough_target(ctx)?;
    let mut b = CasmBuilder::default();
    let x = input_deref(&mut b, &cells[0])?;
    let y = input_deref_or_imm(&mut b, &cells[1])?;
    let diff = b.tempvar();
    b.assert_bin_op(diff, Sub, x, y)?;
    b.jump_nz(diff, "NotEqual")?;
    b.jump("Equal")?;
    b.label("NotEqual")?;
    build_from_casm(ctx, b, vec![("Fallthrough", vec![], None), ("Equal", vec![], Some(t))])
}

fn small_wide_mul(ctx: &Ctx<'_>) -> Invoked<Compiled> {
    let cells = singles(ctx, 2)?;
    let mut b = CasmBuilder::default();
    let x = input_deref(&mut b, &cells[0])?;
    let y = input_deref_or_imm(&mut b, &cells[1])?;
    let res = b.bin_op(Mul, x, y)?;
    build_from_casm(ctx, b, vec![("Fallthrough", vec![vec![res]], None)])
}

fn u128_max() -> BigInt {
    u128_bound() - 1
}

fn small_overflowing_add(ctx: &Ctx<'_>, limit: &BigInt) -> Invoked<Compiled> {
    let cells = singles(ctx, 3)?;
    let t = non_fallthrough_target(ctx)?;
    let mut b = CasmBuilder::default();
    let rc = input_buffer(&mut b, 0, &cells[0])?;
    let x = input_deref(&mut b, &cells[1])?;
    let y = input_deref(&mut b, &cells[2])?;
    let no_overflow = b.tempvar();
    let deferred = b.bin_op(Add, x, y)?;
    let limit_fixer = b.constant(u128_max() - limit + 1);
    let limit_v = b.constant(limit.clone());
    b.hint("TestLessThan", &[("lhs", deferred), ("rhs", limit_v)], &[("dst", no_overflow)])?;
    b.jump_nz(no_overflow, "NoOverflow")?;
    let temp_sum = b.tempvar();
    b.assert_eq(temp_sum, deferred)?;
    let fixed = b.tempvar();
    b.assert_bin_op(fixed, Sub, temp_sum, limit_v)?;
    b.buffer_write_and_inc(rc, fixed)?;
    b.jump("Target")?;
    b.label("NoOverflow")?;
    let temp_fixed = b.tempvar();
    let a_plus_b = b.tempvar();
    b.assert_eq(a_plus_b, deferred)?;
    b.assert_bin_op(temp_fixed, Add, a_plus_b, limit_fixer)?;
    b.buffer_write_and_inc(rc, temp_fixed)?;
    build_from_casm(
        ctx,
        b,
        vec![
            ("Fallthrough", vec![vec![rc], vec![a_plus_b]], None),
            ("Target", vec![vec![rc], vec![fixed]], Some(t)),
        ],
    )
}

fn u128_overflowing_add(ctx: &Ctx<'_>) -> Invoked<Compiled> {
    let cells = singles(ctx, 3)?;
    let t = non_fallthrough_target(ctx)?;
    let mut b = CasmBuilder::default();
    let rc = input_buffer(&mut b, 0, &cells[0])?;
    let x = input_deref(&mut b, &cells[1])?;
    let y = input_deref(&mut b, &cells[2])?;
    let no_overflow = b.tempvar();
    let a_plus_b = b.tempvar();
    b.assert_bin_op(a_plus_b, Add, x, y)?;
    let limit_v = b.constant(u128_bound());
    b.hint("TestLessThan", &[("lhs", a_plus_b), ("rhs", limit_v)], &[("dst", no_overflow)])?;
    b.jump_nz(no_overflow, "NoOverflow")?;
    let wrapping = b.tempvar();
    b.assert_bin_op(wrapping, Sub, a_plus_b, limit_v)?;
    b.buffer_write_and_inc(rc, wrapping)?;
    b.jump("Target")?;
    b.label("NoOverflow")?;
    b.buffer_write_and_inc(rc, a_plus_b)?;
    build_from_casm(
        ctx,
        b,
        vec![
            ("Fallthrough", vec![vec![rc], vec![a_plus_b]], None),
            ("Target", vec![vec![rc], vec![wrapping]], Some(t)),
        ],
    )
}

/// Upstream `SmallDiffHelper` with `build_small_diff`.
fn small_diff(ctx: &Ctx<'_>, limit: &BigInt) -> Invoked<Compiled> {
    let cells = singles(ctx, 3)?;
    let t = non_fallthrough_target(ctx)?;
    let mut b = CasmBuilder::default();
    let rc = input_buffer(&mut b, 0, &cells[0])?;
    let x = input_deref(&mut b, &cells[1])?;
    let y = input_deref(&mut b, &cells[2])?;
    let a_ge_b = b.tempvar();
    let a_minus_b = b.tempvar();
    b.assert_bin_op(a_minus_b, Sub, x, y)?;
    let u128_limit = b.constant(u128_bound());
    let limit_v = b.constant(limit.clone());
    b.hint("TestLessThan", &[("lhs", a_minus_b), ("rhs", limit_v)], &[("dst", a_ge_b)])?;
    b.jump_nz(a_ge_b, "NoOverflow")?;
    let fixed = b.tempvar();
    b.assert_bin_op(fixed, Add, a_minus_b, u128_limit)?;
    b.buffer_write_and_inc(rc, fixed)?;
    let wrapping = b.bin_op(Add, a_minus_b, limit_v)?;
    b.jump("Overflow")?;
    b.label("NoOverflow")?;
    b.buffer_write_and_inc(rc, a_minus_b)?;
    let overflow_res = if *limit == u128_bound() { fixed } else { wrapping };
    build_from_casm(
        ctx,
        b,
        vec![
            ("Fallthrough", vec![vec![rc], vec![a_minus_b]], None),
            ("Overflow", vec![vec![rc], vec![overflow_res]], Some(t)),
        ],
    )
}

/// Upstream `BoundedIntDivRemAlgorithm`.
#[allow(clippy::enum_variant_names)]
enum DivRemAlgorithm {
    KnownSmallRhs,
    KnownSmallQuotient(BigInt),
    KnownSmallLhs(BigInt),
}

/// Upstream `BoundedIntDivRemAlgorithm::try_new`.
fn div_rem_algorithm(lhs: &Range, rhs: &Range) -> Option<DivRemAlgorithm> {
    let q_max = (&lhs.upper - 1) / rhs.lower.clone().max(BigInt::one());
    if q_max >= u128_bound() || rhs.upper > u128_bound() + 1 {
        return None;
    }
    if &rhs.upper * u128_bound() < prime() {
        return Some(DivRemAlgorithm::KnownSmallRhs);
    }
    let q_upper = q_max + 1;
    if &q_upper * u128_bound() < prime() {
        return Some(DivRemAlgorithm::KnownSmallQuotient(q_upper));
    }
    let s = lhs.upper.sqrt();
    let root = if &s * &s == lhs.upper { s } else { s + 1 };
    (&root * u128_bound() < prime() && root < u128_bound())
        .then_some(DivRemAlgorithm::KnownSmallLhs(root))
}

fn div_rem(ctx: &Ctx<'_>, lhs: &Range, rhs: &Range) -> Invoked<Compiled> {
    let cells = singles(ctx, 3)?;
    let alg = div_rem_algorithm(lhs, rhs)
        .ok_or_else(|| InvocationError::Internal("no div_rem algorithm".into()))?;
    let q_after = matches!(alg, DivRemAlgorithm::KnownSmallRhs);
    let mut b = CasmBuilder::default();
    let rc = input_buffer(&mut b, if q_after { 2 } else { 3 }, &cells[0])?;
    let x = input_deref(&mut b, &cells[1])?;
    let y = input_deref(&mut b, &cells[2])?;
    let r_plus_1 = b.tempvar();
    let b_minus_r_minus_1 = b.tempvar();
    let (q_is_small, b_or_q) = match alg {
        DivRemAlgorithm::KnownSmallRhs => (None, None),
        DivRemAlgorithm::KnownSmallQuotient(_) => (None, Some(b.tempvar())),
        DivRemAlgorithm::KnownSmallLhs(_) => {
            let s = b.tempvar();
            let v = b.tempvar();
            (Some(s), Some(v))
        }
    };
    let bq = b.tempvar();
    let q = b.tempvar();
    let r = b.tempvar();
    b.hint("DivMod", &[("lhs", x), ("rhs", y)], &[("quotient", q), ("remainder", r)])?;
    if !q_after {
        b.buffer_write_and_inc(rc, q)?;
    }
    b.buffer_write_and_inc(rc, r)?;
    let one = b.constant(1);
    b.assert_bin_op(r_plus_1, Add, r, one)?;
    b.assert_bin_op(b_minus_r_minus_1, Sub, y, r_plus_1)?;
    b.buffer_write_and_inc(rc, b_minus_r_minus_1)?;
    if q_after {
        b.buffer_write_and_inc(rc, q)?;
    }
    match (&alg, q_is_small, b_or_q) {
        (DivRemAlgorithm::KnownSmallRhs, _, _) => {}
        (DivRemAlgorithm::KnownSmallQuotient(q_upper), _, Some(v)) => {
            let c = b.constant(u128_bound() - q_upper);
            b.assert_bin_op(v, Add, q, c)?;
            b.buffer_write_and_inc(rc, v)?;
        }
        (DivRemAlgorithm::KnownSmallLhs(root), Some(small), Some(v)) => {
            let limiter = b.constant(root.clone());
            b.hint("TestLessThan", &[("lhs", q), ("rhs", limiter)], &[("dst", small)])?;
            let c = b.constant(u128_bound() - root);
            b.jump_nz(small, "QIsSmall")?;
            b.assert_bin_op(v, Add, y, c)?;
            b.jump("VerifyBQ")?;
            b.label("QIsSmall")?;
            b.assert_bin_op(v, Add, q, c)?;
            b.label("VerifyBQ")?;
            b.buffer_write_and_inc(rc, v)?;
        }
        _ => return internal("div_rem variables"),
    }
    b.assert_bin_op(bq, Mul, y, q)?;
    b.assert_bin_op(x, Add, bq, r)?;
    build_from_casm(ctx, b, vec![("Fallthrough", vec![vec![rc], vec![q], vec![r]], None)])
}

fn u128_guarantee_mul(ctx: &Ctx<'_>) -> Invoked<Compiled> {
    let cells = singles(ctx, 2)?;
    let mut b = CasmBuilder::default();
    let x = input_deref(&mut b, &cells[0])?;
    let y = input_deref(&mut b, &cells[1])?;
    let high = b.tempvar();
    let low = b.tempvar();
    b.hint("WideMul128", &[("lhs", x), ("rhs", y)], &[("high", high), ("low", low)])?;
    b.add_ap(2)?;
    build_from_casm(
        ctx,
        b,
        vec![("Fallthrough", vec![vec![high], vec![low], vec![x, y, high, low]], None)],
    )
}

fn u128_mul_guarantee_verify(ctx: &Ctx<'_>) -> Invoked<Compiled> {
    let cells = ref_cells(ctx);
    let bad = || InvocationError::InvalidArgument("u128_mul_guarantee_verify arguments".into());
    let [rc_cells, guarantee] = cells.as_slice() else { return Err(bad()) };
    let ([rc0], [a0, b0, high0, low0]) = (rc_cells.as_slice(), guarantee.as_slice()) else {
        return Err(bad());
    };
    let mut b = CasmBuilder::default();
    let rc = input_buffer(&mut b, 8, rc0)?;
    let a = input_deref(&mut b, a0)?;
    let y = input_deref(&mut b, b0)?;
    let res_high = input_deref(&mut b, high0)?;
    let res_low = input_deref(&mut b, low0)?;
    let a0v = b.tempvar();
    let a1 = b.tempvar();
    let two64 = BigInt::one() << 64_u32;
    let u64_limit = b.constant(two64.clone());
    b.hint("DivMod", &[("lhs", a), ("rhs", u64_limit)], &[("quotient", a1), ("remainder", a0v)])?;
    let u64_upper_fixer = b.constant(u128_max() - (&two64 - 1));
    let fixed_a0 = b.tempvar();
    b.assert_bin_op(fixed_a0, Add, a0v, u64_upper_fixer)?;
    b.buffer_write_and_inc(rc, fixed_a0)?;
    b.buffer_write_and_inc(rc, a0v)?;
    b.buffer_write_and_inc(rc, a1)?;
    let a1_times = b.tempvar();
    b.assert_bin_op(a1_times, Mul, a1, u64_limit)?;
    b.assert_bin_op(a, Add, a1_times, a0v)?;
    let a0b = b.tempvar();
    b.assert_bin_op(a0b, Mul, a0v, y)?;
    let a1b = b.tempvar();
    b.assert_bin_op(a1b, Mul, a1, y)?;
    let partial_upper = b.tempvar();
    let bottom = b.tempvar();
    b.hint(
        "DivMod",
        &[("lhs", a1b), ("rhs", u64_limit)],
        &[("quotient", partial_upper), ("remainder", bottom)],
    )?;
    let fixed_bottom = b.tempvar();
    b.assert_bin_op(fixed_bottom, Add, bottom, u64_upper_fixer)?;
    b.buffer_write_and_inc(rc, fixed_bottom)?;
    b.buffer_write_and_inc(rc, bottom)?;
    b.buffer_write_and_inc(rc, partial_upper)?;
    let upper_times = b.tempvar();
    b.assert_bin_op(upper_times, Mul, partial_upper, u64_limit)?;
    b.assert_bin_op(a1b, Add, upper_times, bottom)?;
    let shifted_bottom = b.tempvar();
    b.assert_bin_op(shifted_bottom, Mul, bottom, u64_limit)?;
    let carry = b.tempvar();
    let fixed_carry = b.tempvar();
    let shifted_carry = b.tempvar();
    let lower = b.tempvar();
    b.assert_bin_op(lower, Add, a0b, shifted_bottom)?;
    let u128_limit = b.constant(u128_bound());
    b.hint(
        "DivMod",
        &[("lhs", lower), ("rhs", u128_limit)],
        &[("quotient", carry), ("remainder", res_low)],
    )?;
    let carry_fixer = b.constant(u128_max() - ((BigInt::one() << 65_u32) - 1));
    b.assert_bin_op(fixed_carry, Add, carry, carry_fixer)?;
    b.buffer_write_and_inc(rc, fixed_carry)?;
    b.buffer_write_and_inc(rc, carry)?;
    b.buffer_write_and_inc(rc, res_low)?;
    b.assert_bin_op(shifted_carry, Mul, carry, u128_limit)?;
    b.assert_bin_op(lower, Add, shifted_carry, res_low)?;
    b.assert_bin_op(res_high, Add, partial_upper, carry)?;
    build_from_casm(ctx, b, vec![("Fallthrough", vec![vec![rc]], None)])
}

fn validate_lt(b: &mut CasmBuilder, rc: Var, value: Var, bound: &BigInt) -> Built<()> {
    let shift = b.constant(u128_bound() - bound);
    let shifted = b.maybe_tempvar_bin_op(Add, value, shift)?;
    b.buffer_write_and_inc(rc, shifted)
}

fn validate_ge(b: &mut CasmBuilder, rc: Var, value: Var, bound: &BigInt) -> Built<()> {
    let c = b.constant(bound.clone());
    let shifted = b.maybe_tempvar_bin_op(Sub, value, c)?;
    b.buffer_write_and_inc(rc, shifted)
}

/// Runs `body`, then allocates a padding cell if it did not move `ap`.
fn padded(b: &mut CasmBuilder, body: impl FnOnce(&mut CasmBuilder) -> Built<()>) -> Built<()> {
    let before = b.ap_change();
    body(b)?;
    if b.ap_change() == before {
        b.tempvar();
    }
    Ok(())
}

fn downcast(ctx: &Ctx<'_>, to: &Range, above: bool, below: bool) -> Invoked<Compiled> {
    let cells = singles(ctx, 2)?;
    if !above && !below {
        return build(
            ctx,
            vec![],
            vec![],
            vec![
                vec![vec![cells[0].clone()], vec![cells[1].clone()]],
                vec![vec![cells[0].clone()]],
            ],
        );
    }
    let t = non_fallthrough_target(ctx)?;
    let mut b = CasmBuilder::default();
    let rc = input_buffer(&mut b, 1, &cells[0])?;
    let value = input_deref(&mut b, &cells[1])?;
    if above && below {
        let minus_min = b.constant(-to.lower.clone());
        let canonical = b.bin_op(Add, value, minus_min)?;
        let is_valid = b.tempvar();
        let size = b.constant(to.size());
        b.hint("TestLessThan", &[("lhs", canonical), ("rhs", size)], &[("dst", is_valid)])?;
        b.jump_nz(is_valid, "Success")?;
        let rc_bound = b.constant(u128_bound());
        let is_overflow_above = b.tempvar();
        b.hint(
            "TestLessThan",
            &[("lhs", canonical), ("rhs", rc_bound)],
            &[("dst", is_overflow_above)],
        )?;
        b.jump_nz(is_overflow_above, "OverflowAbove")?;
        padded(&mut b, |b| validate_lt(b, rc, value, &to.lower))?;
        b.jump("Failure")?;
        b.label("OverflowAbove")?;
        padded(&mut b, |b| validate_ge(b, rc, value, &to.upper))?;
        b.jump("Failure")?;
        b.label("Success")?;
        validate_ge(&mut b, rc, value, &to.lower)?;
        validate_lt(&mut b, rc, value, &to.upper)?;
    } else {
        let bound = if above { &to.upper } else { &to.lower };
        let minus_bound = b.constant(-bound.clone());
        let diff = b.bin_op(Add, value, minus_bound)?;
        let is_valid = b.tempvar();
        let rc_bound = b.constant(u128_bound());
        if above {
            b.hint(
                "TestLessThanOrEqual",
                &[("lhs", rc_bound), ("rhs", diff)],
                &[("dst", is_valid)],
            )?;
        } else {
            b.hint("TestLessThan", &[("lhs", diff), ("rhs", rc_bound)], &[("dst", is_valid)])?;
        }
        b.jump_nz(is_valid, "Success")?;
        if above {
            validate_ge(&mut b, rc, value, bound)?;
        } else {
            validate_lt(&mut b, rc, value, bound)?;
        }
        b.jump("Failure")?;
        b.label("Success")?;
        if above {
            validate_lt(&mut b, rc, value, bound)?;
        } else {
            validate_ge(&mut b, rc, value, bound)?;
        }
    }
    build_from_casm(
        ctx,
        b,
        vec![
            ("Fallthrough", vec![vec![rc], vec![value]], None),
            ("Failure", vec![vec![rc]], Some(t)),
        ],
    )
}

fn array_new(ctx: &Ctx<'_>) -> Invoked<Compiled> {
    if !ctx.refs.is_empty() {
        return Err(InvocationError::InvalidArgument("array_new takes no arguments".into()));
    }
    let mut b = CasmBuilder::default();
    let start = b.tempvar();
    b.hint("AllocSegment", &[], &[("dst", start)])?;
    b.add_ap(1)?;
    build_from_casm(ctx, b, vec![("Fallthrough", vec![vec![start, start]], None)])
}

fn array_append(ctx: &Ctx<'_>) -> Invoked<Compiled> {
    let cells = ref_cells(ctx);
    let [arr, elem] = cells.as_slice() else {
        return Err(InvocationError::InvalidArgument("array_append arguments".into()));
    };
    let [s0, e0] = arr.as_slice() else {
        return Err(InvocationError::InvalidArgument("array_append arguments".into()));
    };
    let mut b = CasmBuilder::default();
    let start = input_buffer(&mut b, 0, s0)?;
    let slack = i64::try_from(elem.len()).map_err(|_| InvocationError::Internal("slack".into()))?;
    let end = input_buffer(&mut b, slack, e0)?;
    for c in elem {
        let v = input_deref(&mut b, c)?;
        b.buffer_write_and_inc(end, v)?;
    }
    build_from_casm(ctx, b, vec![("Fallthrough", vec![vec![start, end]], None)])
}
