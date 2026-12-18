//! The libfunc bodies of the supported subset.
//!
//! Each body follows its upstream counterpart statement for statement, because the order of
//! allocations, assertions and labels decides the bytes. Upstream files, under
//! `cairo-lang-sierra-to-casm-2.19.6/src/invocations/` (cited, not copied): `felt252.rs`,
//! `misc.rs`, `mem.rs`, `function_call.rs`, `const_type.rs`, `structure.rs`, `enm.rs`,
//! `int/mod.rs`, `int/unsigned.rs`, `int/unsigned128.rs`, `int/bounded.rs` (`build_div_rem`),
//! `casts.rs`, `array.rs`, `int/unsigned256.rs`, `ec.rs` and `starknet/mod.rs`.

// Variable names follow the upstream bodies (`a`, `b`, `q`, `r`, ...) so the two read side by side.
#![allow(clippy::many_single_char_names)]
mod circuit;
mod extension;
use hc_casm::{Body, CasmInstr, CellRef, DerefOrImm, Register, ResOperand};
use hc_sierra::{BranchTarget, TypeId};
use num_bigint::BigInt;

use num_traits::{One, Zero};

use crate::builder::{Built, CasmBuilder, Var};
use crate::expression::{CellExpr, CellOperator};
use crate::gas::{PRECOST_TOKENS, Token, token_offset};
use crate::invocation::{
    ApTracking, ApTrackingBase, Compiled, Ctx, Environment, FrameState, InvocationError, Invoked,
    Reloc, RelocTarget, build, build_from_casm, build_from_casm_pre, internal,
    non_fallthrough_target, references_on_stack, token_usage,
};
use crate::registry::{
    DivRemAlgorithm, FeltOp, Kind, Range, UintWidth, div_rem_algorithm, ec_beta, prime, u128_bound,
    variant_selector,
};

use CellOperator::{Add, Div, Mul, Sub};

/// Compiles one invocation (upstream `compile_invocation`).
#[allow(clippy::match_same_arms, clippy::too_many_lines)]
pub fn compile_invocation(ctx: &Ctx<'_>) -> Invoked<Compiled> {
    match &ctx.lf.kind {
        Kind::Circuit(c) => circuit::compile(ctx, c),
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
        Kind::FunctionCall(f) | Kind::CouponCall(f) => function_call(ctx, *f, true),
        Kind::ConstAsImmediate(c) => {
            let values = ctx.reg.const_values(*c).map_err(InvocationError::InvalidArgument)?;
            build(ctx, vec![], vec![], vec![vec![values.into_iter().map(CellExpr::Imm).collect()]])
        }
        Kind::StructConstruct => build(ctx, vec![], vec![], vec![vec![ref_cells(ctx).concat()]]),
        Kind::StructDeconstruct(t) => struct_deconstruct(ctx, *t),
        Kind::EnumInit(idx, n) => enum_init(ctx, *idx, *n),
        Kind::EnumMatchV2 { boxed, fields, deltas } => enum_match_v2(ctx, *boxed, fields, deltas),
        Kind::EnumMatch(t) => enum_match(ctx, *t),
        Kind::UintWideMul => small_wide_mul(ctx),
        Kind::UintOverflowingAdd(UintWidth::U128) => u128_overflowing_add(ctx),
        Kind::UintOverflowingAdd(w) => small_overflowing_add(ctx, &w.limit()),
        Kind::UintOverflowingSub(w) => small_diff(ctx, &w.limit()),
        Kind::UintEq => cell_eq(ctx),
        Kind::UintDivmod(w) => div_rem(ctx, &Range::new(0, w.limit()), &Range::new(1, w.limit())),
        Kind::U128GuaranteeMul => u128_guarantee_mul(ctx),
        Kind::U128MulGuaranteeVerify => u128_mul_guarantee_verify(ctx),
        Kind::FeltDowncast(to) => felt_range_reduction(ctx, &to.lower, &to.upper),
        Kind::Downcast(to, above, below) => downcast(ctx, to, *above, *below),
        Kind::ArrayNew => array_new(ctx),
        Kind::ArrayAppend(_) => array_append(ctx),
        Kind::WithdrawGas => withdraw_gas(ctx),
        Kind::WithdrawGasAll => withdraw_gas_all(ctx),
        Kind::RedepositGas => redeposit_gas(ctx),
        Kind::GetBuiltinCosts => get_builtin_costs(ctx),
        Kind::AllocLocal(t) => alloc_local(ctx, *t),
        Kind::StoreLocal(_) => store_local(ctx),
        Kind::FinalizeLocals => finalize_locals(ctx),
        Kind::BoundedIntOp(op) => felt_bin_op(ctx, *op, None),
        Kind::BoundedIntTrim(v) => bounded_int_trim(ctx, v),
        Kind::BoundedIntDivRem(lhs, rhs) => div_rem(ctx, lhs, rhs),
        Kind::BoundedIntConstrain(b) => bounded_int_constrain(ctx, b),
        Kind::EnumFromBoundedInt(n) => enum_from_bounded_int(ctx, *n),
        Kind::SintOverflowing(op, lo, hi) => sint_overflowing(ctx, *op, lo, hi),
        Kind::SintDiff(limit) => small_diff(ctx, limit),
        Kind::Bitwise => bitwise(ctx),
        Kind::Pedersen => pedersen(ctx),
        Kind::HadesPermutation => hades_permutation(ctx),
        Kind::U256Divmod => u256_divmod(ctx),
        Kind::U512DivmodU256 => u512_divmod(ctx),
        Kind::U128sFromFelt => u128s_from_felt(ctx),
        Kind::BoolNot => bool_not(ctx),
        Kind::ArrayPopFront(t) => array_pop(ctx, *t, true),
        Kind::ArrayPopBack(t) => array_pop(ctx, *t, false),
        Kind::ArrayGet(t) => array_get(ctx, *t),
        Kind::ArrayLen(t) => array_len(ctx, *t),
        Kind::ArraySlice(t) => array_slice(ctx, *t),
        Kind::Unbox => match ctx.lf.sig.branches.as_slice() {
            [b] if b.vars.len() == 1 => unbox(ctx, b.vars[0].ty),
            _ => internal("unbox signature"),
        },
        Kind::ConstAsBox(seg, ty) => const_as_box(ctx, *seg, *ty),
        Kind::Null => {
            if !ctx.refs.is_empty() {
                return Err(InvocationError::InvalidArgument("null takes no arguments".into()));
            }
            build(ctx, vec![], vec![], vec![vec![vec![CellExpr::Imm(BigInt::zero())]]])
        }
        Kind::NullableFromBox => identity(ctx),
        Kind::MatchNullable => match_nullable(ctx),
        Kind::StorageBase => storage_base(ctx),
        Kind::SintTryFromFelt(range) => felt_range_reduction(ctx, &range.lower, &range.upper),
        Kind::SplitU32 => split_u32(ctx),
        Kind::VerifyU32 => verify_u32(ctx),
        Kind::IntoBox(_) => into_box(ctx),
        Kind::LocalIntoBox => local_box(ctx),
        Kind::SpanFromTuple(t) => span_from_tuple(ctx, *t),
        Kind::TupleFromSpan(t) => tuple_from_span(ctx, *t),
        Kind::Cheatcode(sel) => cheatcode(ctx, sel),
        Kind::U256Inv => u256_inverse(ctx),
        Kind::BoolAnd | Kind::BoolOr | Kind::BoolXor => boolean(ctx),
        Kind::StructBoxed(fields) => boxed_fields(ctx, fields),
        Kind::ArrayPopConsume(t) => array_pop(ctx, *t, true),
        Kind::UnspentGas => redeposit_gas(ctx),
        Kind::ReserveGas => small_diff(ctx, &u128_bound()),
        Kind::UtilizeGas => {
            let cells = singles(ctx, 2)?;
            let mut b = CasmBuilder::default();
            let counter = input_deref(&mut b, &cells[0])?;
            let reserve = input_deref(&mut b, &cells[1])?;
            let total = b.bin_op(Add, counter, reserve)?;
            build_from_casm(ctx, b, vec![("Fallthrough", vec![vec![total]], None)])
        }
        Kind::DebugPrint | Kind::Trace(_) | Kind::UnsafePanic => diagnostics(ctx),
        Kind::EnumBoxed(variants) => boxed_enum(ctx, variants),
        Kind::RangeNew => checked_range(ctx),
        Kind::RangePop => next_in_range(ctx),
        Kind::EcZero => {
            build(ctx, vec![], vec![], vec![vec![vec![CellExpr::Imm(BigInt::zero()); 2]]])
        }
        Kind::EcIsZero | Kind::EcNeg => ec_unary(ctx),
        Kind::EcFromX => ec_from_x(ctx),
        Kind::EcAdd => ec_add(ctx),
        Kind::Blake(last) => extension::blake(ctx, *last),
        Kind::QmBinary(op) => extension::binary(ctx, *op),
        Kind::QmPack => extension::pack(ctx),
        Kind::QmUnpack => extension::unpack(ctx),
        Kind::CouponBuy(_) => build(ctx, vec![], vec![], vec![vec![vec![]]]),
        Kind::CouponRefund(_) => build(ctx, vec![], vec![], vec![vec![]]),
        Kind::DummyCall(f, _) => function_call(ctx, *f, false),
        Kind::WideTryFromFelt(bits) => unsigned_try_from_felt(ctx, *bits),
        Kind::UintSqrt => uint_sqrt(ctx),
        Kind::U256Sqrt => u256_sqrt(ctx),
        Kind::U256IsZero => u256_is_zero(ctx),
        Kind::UintTryFromFelt(limit) => felt_range_reduction(ctx, &BigInt::zero(), limit),
        Kind::EcTryNew => ec_try_new(ctx),
        Kind::EcUnwrap => ec_unwrap(ctx),
        Kind::EcStateInit => ec_state_init(ctx),
        Kind::EcStateAddMul => ec_state_add_mul(ctx),
        Kind::EcStateFinalize => ec_state_finalize(ctx),
        Kind::Syscall(selector, ins, outs, _) => syscall(ctx, selector, ins, outs),
        Kind::ArrayMultiPop(popped, back) => array_multi_pop(ctx, *popped, *back),
        Kind::U128ByteReverse => u128_byte_reverse(ctx),
        Kind::DictNew => crate::dict::dict_new(ctx),
        Kind::DictSquash => crate::dict::dict_squash(ctx),
        Kind::DictEntryGet => crate::dict::dict_entry_get(ctx),
        Kind::DictEntryFinalize => crate::dict::dict_entry_finalize(ctx),
    }
}

fn ref_cells(ctx: &Ctx<'_>) -> Vec<Vec<CellExpr>> {
    ctx.refs.iter().map(|r| r.cells.clone()).collect()
}

/// Exactly `n` single-cell arguments.
pub(crate) fn singles(ctx: &Ctx<'_>, n: usize) -> Invoked<Vec<CellExpr>> {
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
pub(crate) fn input_deref(b: &mut CasmBuilder, e: &CellExpr) -> Built<Var> {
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
pub(crate) fn input_buffer(b: &mut CasmBuilder, slack: i64, e: &CellExpr) -> Built<Var> {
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
    enum_dispatch(ctx, selector, vec![], outputs)
}

// Sierra 1.10 replaces the computed jump with a checked selector tree.
// The leaf assertions constrain every hint-selected path. Arm zero falls
// through, so the higher-numbered half of each interval is emitted first.
fn enum_match_v2(
    ctx: &Ctx<'_>,
    boxed: bool,
    fields: &[TypeId],
    deltas: &[usize],
) -> Invoked<Compiled> {
    use crate::expression::{add_with_const, cell_apply_known};
    let invalid = || InvocationError::InvalidArgument("enum_match_v2 argument or AP offset".into());
    let count = fields.len();
    let sizes = fields.iter().map(|&t| sized(ctx, t)).collect::<Invoked<Vec<_>>>()?;
    let width = sizes.iter().copied().max().unwrap_or(0);
    let mut instructions = Vec::new();
    let mut outputs = Vec::with_capacity(count);
    let selector = if boxed {
        let (ptr, offset) = singles(ctx, 1)?[0].to_deref_with_offset().ok_or_else(invalid)?;
        if count >= 2 {
            let displacement = i16::try_from(offset).map_err(|_| invalid())?;
            instructions.push(CasmInstr::new(
                Body::AssertEq(CellRef::ap(0), ResOperand::DoubleDeref(ptr, displacement)),
                true,
            ));
        }
        for (size, &delta) in sizes.into_iter().zip(deltas) {
            let adjusted = cell_apply_known(delta, ptr).ok_or_else(invalid)?;
            let displacement = BigInt::from(offset) + 1 + BigInt::from(width - size);
            outputs.push(vec![vec![add_with_const(adjusted, &displacement)]]);
        }
        CellRef::ap(-1)
    } else {
        let [input] = ctx.refs else { return Err(invalid()) };
        let Some((CellExpr::Deref(tag), body)) = input.cells.split_first() else {
            return Err(invalid());
        };
        if body.len() != width {
            return Err(invalid());
        }
        for (size, &delta) in sizes.into_iter().zip(deltas) {
            let cells = body[width - size..]
                .iter()
                .map(|cell| cell.apply_known(delta))
                .collect::<Option<Vec<_>>>()
                .ok_or_else(invalid)?;
            outputs.push(vec![cells]);
        }
        *tag
    };
    if count == 0 {
        let mut builder = CasmBuilder::default();
        builder.fail()?;
        return build_from_casm(ctx, builder, vec![]);
    }
    if count < 3 {
        return enum_dispatch(ctx, selector, instructions, outputs);
    }
    let mut links = Vec::with_capacity(count - 1);
    let mut pending = vec![(0, count, selector)];
    while let Some((lo, hi, tag)) = pending.pop() {
        if hi - lo == 1 {
            let expected = ResOperand::Imm(BigInt::from(variant_selector(count, lo)));
            instructions.push(CasmInstr::new(Body::AssertEq(tag, expected), false));
            if lo != 0 {
                let BranchTarget::Statement(dst) = ctx.inv.branches[lo].target else {
                    return Err(invalid());
                };
                links.push(Reloc::statement(instructions.len(), dst));
                instructions.push(CasmInstr::new(
                    Body::Jump { relative: true, target: DerefOrImm::Imm(BigInt::zero()) },
                    false,
                ));
            }
        } else {
            let mid = lo + (hi - lo) / 2;
            let choice = CellRef::ap(0);
            let threshold = ResOperand::Imm(BigInt::from(variant_selector(count, mid - 1)));
            // Each skipped upper arm has two two-word leaf instructions.
            // The splits (including this jump) add two words per arm.
            let target = DerefOrImm::Imm(BigInt::from(hi - mid) * 6);
            let mut split = CasmInstr::new(Body::Jnz { condition: choice, target }, true);
            split.hints.push(hc_casm::Hint {
                name: "TestLessThanOrEqual",
                inputs: vec![("lhs", threshold), ("rhs", ResOperand::Deref(tag))],
                outputs: vec![("dst", choice)],
            });
            instructions.push(split);
            let rebased = cell_apply_known(1, tag).ok_or_else(invalid)?;
            pending.push((lo, mid, rebased));
            pending.push((mid, hi, rebased));
        }
    }
    build(ctx, instructions, links, outputs)
}

fn boxed_enum(ctx: &Ctx<'_>, fields: &[TypeId]) -> Invoked<Compiled> {
    if fields.is_empty() {
        return build(ctx, vec![], vec![], vec![]);
    }
    let fail = || InvocationError::InvalidArgument("boxed enum address".into());
    let (base, offset) = singles(ctx, 1)?[0].to_deref_with_offset().ok_or_else(fail)?;
    let offset = i16::try_from(offset).map_err(|_| fail())?;
    let sizes = fields.iter().map(|&f| sized(ctx, f)).collect::<Invoked<Vec<_>>>()?;
    let max = sizes.iter().copied().max().unwrap_or(0);
    let mut prefix = Vec::new();
    if sizes.len() > 1 {
        prefix.push(CasmInstr::new(
            Body::AssertEq(CellRef::ap(0), ResOperand::DoubleDeref(base, offset)),
            true,
        ));
    }
    let adjusted = crate::expression::cell_apply_known(prefix.len(), base).ok_or_else(fail)?;
    let mut outputs = Vec::new();
    for size in sizes {
        let padding = i16::try_from(max - size).map_err(|_| fail())?;
        let k = offset.checked_add(1).and_then(|n| n.checked_add(padding)).ok_or_else(fail)?;
        outputs.push(vec![vec![crate::expression::add_with_const(adjusted, &BigInt::from(k))]]);
    }
    enum_dispatch(ctx, CellRef::ap(-1), prefix, outputs)
}

// Long matches use the same reverse jump table for inline and boxed values.
fn enum_dispatch(
    ctx: &Ctx<'_>,
    selector: CellRef,
    mut instructions: Vec<CasmInstr>,
    outputs: Vec<Vec<Vec<CellExpr>>>,
) -> Invoked<Compiled> {
    let mut relocations = Vec::new();
    let large = ctx.inv.branches.len() > 2;
    if large {
        instructions.push(CasmInstr::new(
            Body::Jump { relative: true, target: DerefOrImm::Deref(selector) },
            false,
        ));
    }
    for branch in ctx.inv.branches.iter().skip(1).rev() {
        let BranchTarget::Statement(dest) = branch.target else {
            return internal("unexpected fallthrough");
        };
        relocations.push(Reloc::statement(instructions.len(), dest));
        let target = DerefOrImm::Imm(BigInt::zero());
        instructions.push(CasmInstr::new(
            if large {
                Body::Jump { relative: true, target }
            } else {
                Body::Jnz { condition: selector, target }
            },
            false,
        ));
    }
    build(ctx, instructions, relocations, outputs)
}

// An empty or inverted interval is represented by (end, end). In both
// branches the range check constrains the direction selected by the hint.
fn checked_range(ctx: &Ctx<'_>) -> Invoked<Compiled> {
    let input = singles(ctx, 3)?;
    let mut b = CasmBuilder::default();
    let first = input_deref(&mut b, &input[1])?;
    let last = input_deref(&mut b, &input[2])?;
    let rc = input_buffer(&mut b, 1, &input[0])?;
    let distance = temp_op(&mut b, Sub, last, first)?;
    let bound = b.constant(u128_bound());
    let valid = b.tempvar();
    b.hint("TestLessThan", &[("lhs", distance), ("rhs", bound)], &[("dst", valid)])?;
    b.jump_nz(valid, "Ascending")?;
    let corrected = temp_op(&mut b, Add, distance, bound)?;
    b.buffer_write_and_inc(rc, corrected)?;
    b.jump("Empty")?;
    b.label("Ascending")?;
    b.buffer_write_and_inc(rc, distance)?;
    build_from_casm(
        ctx,
        b,
        vec![
            ("Fallthrough", vec![vec![rc], vec![first, last]], None),
            ("Empty", vec![vec![rc], vec![last, last]], Some(non_fallthrough_target(ctx)?)),
        ],
    )
}

fn next_in_range(ctx: &Ctx<'_>) -> Invoked<Compiled> {
    let cells = ref_cells(ctx);
    let [interval] = cells.as_slice() else { return internal("range parameter") };
    let [lo, hi] = interval.as_slice() else { return internal("range size") };
    let mut b = CasmBuilder::default();
    let current = input_deref(&mut b, lo)?;
    let end = input_deref(&mut b, hi)?;
    let one = b.constant(1);
    let next = b.bin_op(Add, current, one)?;
    let distance = temp_op(&mut b, Sub, end, current)?;
    b.jump_nz(distance, "Next")?;
    build_from_casm(
        ctx,
        b,
        vec![
            ("Fallthrough", vec![], None),
            ("Next", vec![vec![next, end], vec![current]], Some(non_fallthrough_target(ctx)?)),
        ],
    )
}

fn store_temp(ctx: &Ctx<'_>, t: TypeId) -> Invoked<Compiled> {
    let cells = ref_cells(ctx);
    let [cells] = cells.as_slice() else {
        return Err(InvocationError::InvalidArgument("store_temp takes one argument".into()));
    };
    let size = sized(ctx, t)?;
    let instrs = store_instructions(&vec![CellRef::ap(0); size], cells)?;
    let size =
        i16::try_from(size).map_err(|_| InvocationError::Internal("type too large".into()))?;
    let out = (-size..0).map(|i| CellExpr::Deref(CellRef::ap(i))).collect();
    build(ctx, instrs, vec![], vec![vec![out]])
}

/// Upstream `get_store_instructions`: one assertion per cell; a destination on the stack gets
/// `ap++`, and later sources are rebased past it.
fn store_instructions(dsts: &[CellRef], cells: &[CellExpr]) -> Invoked<Vec<CasmInstr>> {
    if dsts.len() != cells.len() {
        return internal("store size mismatch");
    }
    let mut k = 0;
    let mut instrs = Vec::with_capacity(cells.len());
    for (&dst, cell) in dsts.iter().zip(cells) {
        let e = cell
            .apply_known(k)
            .ok_or_else(|| InvocationError::Internal("ap overflow in a store".into()))?;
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
        let on_stack = dst.register == Register::Ap;
        instrs.push(CasmInstr::new(body, on_stack));
        if on_stack {
            k += 1;
        }
    }
    Ok(instrs)
}

/// Upstream `build_store_local`.
fn store_local(ctx: &Ctx<'_>) -> Invoked<Compiled> {
    let cells = ref_cells(ctx);
    let [dst_cells, src] = cells.as_slice() else {
        return Err(InvocationError::InvalidArgument("store_local takes two arguments".into()));
    };
    let dsts = dst_cells
        .iter()
        .map(|c| {
            c.to_deref().ok_or_else(|| {
                InvocationError::InvalidArgument("store_local destination is not a deref".into())
            })
        })
        .collect::<Invoked<Vec<_>>>()?;
    let instrs = store_instructions(&dsts, src)?;
    build(ctx, instrs, vec![], vec![vec![dst_cells.clone()]])
}

/// Upstream `handle_alloc_local` and `build_alloc_local`.
fn alloc_local(ctx: &Ctx<'_>, t: TypeId) -> Invoked<Compiled> {
    let size = sized(ctx, t)?;
    let env = *ctx.env;
    let size_i = i64::try_from(size).map_err(|_| InvocationError::Internal("size".into()))?;
    let (slot, frame) = match (env.frame, env.ap_tracking) {
        (FrameState::BeforeAllocation, ApTracking::Enabled(ch, ApTrackingBase::FunctionStart)) => {
            (ch, FrameState::Allocating(size, ch))
        }
        (
            FrameState::Allocating(allocated, start),
            ApTracking::Enabled(ch, ApTrackingBase::FunctionStart),
        ) if ch == start => (
            start
                + i64::try_from(allocated).map_err(|_| InvocationError::Internal("size".into()))?,
            FrameState::Allocating(allocated + size, start),
        ),
        _ => {
            return Err(InvocationError::InvalidArgument(
                "alloc_local is not allowed at this point".into(),
            ));
        }
    };
    let new_env = Environment { frame, ..env };
    let ctx2 = Ctx { env: &new_env, ..*ctx };
    let cells = (slot..slot + size_i)
        .map(|i| i16::try_from(i).map(|i| CellExpr::Deref(CellRef::fp(i))))
        .collect::<Result<Vec<_>, _>>()
        .map_err(|_| InvocationError::Internal("local offset".into()))?;
    build(&ctx2, vec![], vec![], vec![vec![cells]])
}

/// Upstream `handle_finalize_locals` and `build_finalize_locals`.
fn finalize_locals(ctx: &Ctx<'_>) -> Invoked<Compiled> {
    let env = *ctx.env;
    let n = match (env.frame, env.ap_tracking) {
        (FrameState::BeforeAllocation, ApTracking::Enabled(_, ApTrackingBase::FunctionStart)) => 0,
        (
            FrameState::Allocating(allocated, start),
            ApTracking::Enabled(ch, ApTrackingBase::FunctionStart),
        ) if ch == start => allocated,
        _ => {
            return Err(InvocationError::InvalidArgument(
                "finalize_locals is not allowed at this point".into(),
            ));
        }
    };
    let new_env = Environment { frame: FrameState::Finalized(n), ..env };
    let ctx2 = Ctx { env: &new_env, ..*ctx };
    build(
        &ctx2,
        vec![CasmInstr::new(Body::AddAp(ResOperand::Imm(BigInt::from(n))), false)],
        vec![],
        vec![vec![]],
    )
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

fn function_call(ctx: &Ctx<'_>, f: hc_sierra::FunctionId, check_stack: bool) -> Invoked<Compiled> {
    if check_stack && !references_on_stack(ctx.refs) {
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
        vec![Reloc::statement(0, entry)],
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
    if matches!(ctx.lf.kind, Kind::ReserveGas) {
        return build_from_casm(
            ctx,
            b,
            vec![
                ("Fallthrough", vec![vec![rc], vec![a_minus_b], vec![y]], None),
                ("Overflow", vec![vec![rc], vec![x]], Some(t)),
            ],
        );
    }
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

fn div_rem(ctx: &Ctx<'_>, lhs: &Range, rhs: &Range) -> Invoked<Compiled> {
    let cells = singles(ctx, 3)?;
    let alg = div_rem_algorithm(lhs, rhs)
        .ok_or_else(|| InvocationError::Internal("no div_rem algorithm".into()))?;
    let q_after = matches!(alg, DivRemAlgorithm::KnownSmallRhs);
    let mut b = CasmBuilder::default();
    let rc = input_buffer(&mut b, if q_after { 2 } else { 3 }, &cells[0])?;
    let x = input_deref(&mut b, &cells[1])?;
    let y = input_deref(&mut b, &cells[2])?;
    // One biased check replaces the increment and subtraction when the
    // divisor type contains only one value. Retain all three RC cells.
    if ctx.reg.compact_divisions && q_after && rhs.positive_singleton() {
        let biased = b.tempvar();
        let product = b.tempvar();
        let q = b.tempvar();
        let r = b.tempvar();
        b.hint("DivMod", &[("lhs", x), ("rhs", y)], &[("quotient", q), ("remainder", r)])?;
        let shift = b.constant(u128_bound() - &rhs.lower);
        b.buffer_write_and_inc(rc, r)?;
        b.assert_bin_op(biased, Add, r, shift)?;
        b.buffer_write_and_inc(rc, biased)?;
        b.buffer_write_and_inc(rc, q)?;
        b.assert_bin_op(product, Mul, y, q)?;
        b.assert_bin_op(x, Add, product, r)?;
        return build_from_casm(
            ctx,
            b,
            vec![("Fallthrough", vec![vec![rc], vec![q], vec![r]], None)],
        );
    }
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
    let rc = input_buffer(&mut b, if ctx.reg.compact_products { 5 } else { 8 }, rc0)?;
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
    if ctx.reg.compact_products {
        // B = 2^64. Y = high*B - a1*b can be negative. Its bias
        // X = Y+B fits in u128 even for a0=B-1 and b=2^128-1.
        // a0*b = Y*B + low. The range checks on X, high and low plus
        // the split above turn the field equalities into exact arithmetic.
        let high_scaled = b.tempvar();
        b.assert_bin_op(high_scaled, Mul, res_high, u64_limit)?;
        let middle = b.tempvar();
        b.assert_bin_op(high_scaled, Add, middle, a1b)?;
        let biased = b.tempvar();
        b.assert_bin_op(biased, Add, middle, u64_limit)?;
        let scaled = b.tempvar();
        b.assert_bin_op(scaled, Mul, middle, u64_limit)?;
        b.assert_bin_op(a0b, Add, scaled, res_low)?;
        b.buffer_write_and_inc(rc, biased)?;
        b.buffer_write_and_inc(rc, res_high)?;
        b.buffer_write_and_inc(rc, res_low)?;
        return build_from_casm(ctx, b, vec![("Fallthrough", vec![vec![rc]], None)]);
    }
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

// Gas --------------------------------------------------------------------------------------------

/// Upstream `get_pointer_after_program_code` with offset 1 (the builtin cost table pointer after
/// the program), as pre-instructions with their relocations.
fn cost_table_pre() -> (Vec<CasmInstr>, Vec<Reloc>) {
    (
        vec![
            CasmInstr::new(
                Body::Call { relative: true, target: DerefOrImm::Imm(BigInt::zero()) },
                false,
            ),
            CasmInstr::new(
                Body::AssertEq(
                    CellRef::ap(0),
                    ResOperand::BinOp(
                        hc_casm::Operation::Add,
                        CellRef::ap(-1),
                        DerefOrImm::Imm(BigInt::one()),
                    ),
                ),
                true,
            ),
        ],
        vec![
            Reloc { instruction: 0, target: RelocTarget::EndOfProgram },
            Reloc { instruction: 1, target: RelocTarget::EndOfProgram },
        ],
    )
}

/// The cost table pointer the pre-instructions leave, as a builder variable.
fn fetch_cost_table(b: &mut CasmBuilder) -> Var {
    b.increase_ap_change(3);
    b.add_var(CellExpr::DoubleDeref(CellRef::ap(2), 0))
}

fn uses_builtin_tokens(ctx: &Ctx<'_>) -> bool {
    PRECOST_TOKENS.iter().any(|t| token_usage(ctx, *t) > 0)
}

/// Upstream `add_get_total_requested_count_code`: the variable holding the total.
fn total_requested(ctx: &Ctx<'_>, b: &mut CasmBuilder, builtin_cost: Var) -> Built<Var> {
    let mut total = b.constant(token_usage(ctx, Token::Const));
    for &t in &PRECOST_TOKENS {
        let count = token_usage(ctx, t);
        if count == 0 {
            continue;
        }
        let off = token_offset(t).unwrap_or(0);
        let cost = b.double_deref(builtin_cost, off)?;
        let single = b.assert_eq_store_to(cost)?;
        let multi = if count == 1 {
            single
        } else {
            let c = b.constant(count);
            let m = b.tempvar();
            b.assert_bin_op(m, Mul, single, c)?;
            m
        };
        let updated = b.tempvar();
        b.assert_bin_op(updated, Add, multi, total)?;
        total = updated;
    }
    Ok(total)
}

fn withdraw_gas(ctx: &Ctx<'_>) -> Invoked<Compiled> {
    let cells = singles(ctx, 2)?;
    let t = non_fallthrough_target(ctx)?;
    let mut b = CasmBuilder::default();
    let rc = input_buffer(&mut b, 1, &cells[0])?;
    let gas = input_deref(&mut b, &cells[1])?;
    if uses_builtin_tokens(ctx) {
        let (pre, pre_relocs) = cost_table_pre();
        let ptr = fetch_cost_table(&mut b);
        let costs = b.tempvar();
        b.assert_eq(costs, ptr)?;
        let exits = withdraw_given_table(ctx, &mut b, t, rc, gas, costs)?;
        return build_from_casm_pre(ctx, pre, pre_relocs, b, exits);
    }
    let requested = token_usage(ctx, Token::Const);
    let has_enough = b.tempvar();
    let requested_imm = b.constant(requested);
    b.hint("TestLessThanOrEqual", &[("lhs", requested_imm), ("rhs", gas)], &[("dst", has_enough)])?;
    b.jump_nz(has_enough, "HasEnoughGas")?;
    let fix = b.constant(u128_bound() - requested);
    let diff = b.tempvar();
    b.assert_bin_op(diff, Add, gas, fix)?;
    b.buffer_write_and_inc(rc, diff)?;
    b.jump("Failure")?;
    b.label("HasEnoughGas")?;
    let updated = b.tempvar();
    b.assert_bin_op(updated, Sub, gas, requested_imm)?;
    b.buffer_write_and_inc(rc, updated)?;
    build_from_casm(
        ctx,
        b,
        vec![
            ("Fallthrough", vec![vec![rc], vec![updated]], None),
            ("Failure", vec![vec![rc], vec![gas]], Some(t)),
        ],
    )
}

fn withdraw_gas_all(ctx: &Ctx<'_>) -> Invoked<Compiled> {
    let cells = singles(ctx, 3)?;
    let t = non_fallthrough_target(ctx)?;
    let mut b = CasmBuilder::default();
    let rc = input_buffer(&mut b, 1, &cells[0])?;
    let gas = input_deref(&mut b, &cells[1])?;
    let costs = input_deref(&mut b, &cells[2])?;
    let exits = withdraw_given_table(ctx, &mut b, t, rc, gas, costs)?;
    build_from_casm(ctx, b, exits)
}

/// Upstream `build_withdraw_gas_given_cost_table`.
fn withdraw_given_table(
    ctx: &Ctx<'_>,
    b: &mut CasmBuilder,
    t: usize,
    rc: Var,
    gas: Var,
    costs: Var,
) -> Built<Vec<crate::invocation::Exit>> {
    let total = total_requested(ctx, b, costs)?;
    let has_enough = b.tempvar();
    b.hint("TestLessThanOrEqual", &[("lhs", total), ("rhs", gas)], &[("dst", has_enough)])?;
    b.jump_nz(has_enough, "HasEnoughGas")?;
    let diff = b.tempvar();
    b.assert_bin_op(diff, Sub, gas, total)?;
    let limit = b.constant(u128_bound());
    let fixed = b.tempvar();
    b.assert_bin_op(fixed, Add, diff, limit)?;
    b.buffer_write_and_inc(rc, fixed)?;
    b.jump("Failure")?;
    b.label("HasEnoughGas")?;
    let updated = b.tempvar();
    b.assert_bin_op(updated, Sub, gas, total)?;
    b.buffer_write_and_inc(rc, updated)?;
    Ok(vec![
        ("Fallthrough", vec![vec![rc], vec![updated]], None),
        ("Failure", vec![vec![rc], vec![gas]], Some(t)),
    ])
}

/// Upstream `build_calculate_unspent_gas` for queries and redeposits.
fn redeposit_gas(ctx: &Ctx<'_>) -> Invoked<Compiled> {
    let query = matches!(ctx.lf.kind, Kind::UnspentGas);
    let cells = singles(ctx, 1)?;
    if !uses_builtin_tokens(ctx) {
        let c = cells[0].to_deref().ok_or_else(|| {
            InvocationError::InvalidArgument("redeposit_gas counter is not a deref".into())
        })?;
        let out =
            crate::expression::add_with_const(c, &BigInt::from(token_usage(ctx, Token::Const)));
        let values =
            if query { vec![vec![CellExpr::Deref(c)], vec![out]] } else { vec![vec![out]] };
        return build(ctx, vec![], vec![], vec![values]);
    }
    let (pre, pre_relocs) = cost_table_pre();
    let mut b = CasmBuilder::default();
    let gas = input_deref(&mut b, &cells[0])?;
    let ptr = fetch_cost_table(&mut b);
    let costs = b.tempvar();
    b.assert_eq(costs, ptr)?;
    let total = total_requested(ctx, &mut b, costs)?;
    let updated = b.bin_op(Add, gas, total)?;
    let values = if query { vec![vec![gas], vec![updated]] } else { vec![vec![updated]] };
    build_from_casm_pre(ctx, pre, pre_relocs, b, vec![("Fallthrough", values, None)])
}

fn get_builtin_costs(ctx: &Ctx<'_>) -> Invoked<Compiled> {
    let (pre, pre_relocs) = cost_table_pre();
    let mut b = CasmBuilder::default();
    let ptr = fetch_cost_table(&mut b);
    build_from_casm_pre(ctx, pre, pre_relocs, b, vec![("Fallthrough", vec![vec![ptr]], None)])
}

// Bounded integers -------------------------------------------------------------------------------

fn bounded_int_trim(ctx: &Ctx<'_>, trimmed: &BigInt) -> Invoked<Compiled> {
    let cells = singles(ctx, 1)?;
    let t = non_fallthrough_target(ctx)?;
    let mut b = CasmBuilder::default();
    let value = input_deref(&mut b, &cells[0])?;
    let c = b.constant(trimmed.clone());
    let diff = b.maybe_tempvar_bin_op(Sub, value, c)?;
    b.jump_nz(diff, "Target")?;
    build_from_casm(
        ctx,
        b,
        vec![("Fallthrough", vec![], None), ("Target", vec![vec![value]], Some(t))],
    )
}

fn bounded_int_constrain(ctx: &Ctx<'_>, boundary: &BigInt) -> Invoked<Compiled> {
    let cells = singles(ctx, 2)?;
    let t = non_fallthrough_target(ctx)?;
    let mut b = CasmBuilder::default();
    let rc = input_buffer(&mut b, 1, &cells[0])?;
    let value = input_deref(&mut b, &cells[1])?;
    let under_fixer = b.constant(u128_bound() - boundary);
    let rc_bound = b.constant(u128_bound());
    let minus_boundary = b.constant(-boundary.clone());
    let is_under = b.tempvar();
    let canonical = b.bin_op(Add, value, minus_boundary)?;
    b.hint("TestLessThanOrEqual", &[("lhs", rc_bound), ("rhs", canonical)], &[("dst", is_under)])?;
    b.jump_nz(is_under, "Under")?;
    let shifted = b.maybe_tempvar(canonical)?;
    b.buffer_write_and_inc(rc, shifted)?;
    b.jump("Over")?;
    b.label("Under")?;
    let shifted2 = b.maybe_tempvar_bin_op(Add, value, under_fixer)?;
    b.buffer_write_and_inc(rc, shifted2)?;
    build_from_casm(
        ctx,
        b,
        vec![
            ("Fallthrough", vec![vec![rc], vec![value]], None),
            ("Over", vec![vec![rc], vec![value]], Some(t)),
        ],
    )
}

fn enum_from_bounded_int(ctx: &Ctx<'_>, n: usize) -> Invoked<Compiled> {
    if n <= 2 {
        return identity(ctx);
    }
    let cells = singles(ctx, 1)?;
    let mut b = CasmBuilder::default();
    let value = input_deref(&mut b, &cells[0])?;
    let p = prime();
    let m = (BigInt::from(2 * n - 1) * ((&p + 1) / 2)) % &p;
    let m_v = b.constant(m);
    let neg_two = b.constant(-2);
    let vm = b.tempvar();
    b.assert_bin_op(vm, Sub, value, m_v)?;
    let selector = b.bin_op(Mul, vm, neg_two)?;
    build_from_casm(ctx, b, vec![("Fallthrough", vec![vec![selector]], None)])
}

// Builtins and small libfuncs --------------------------------------------------------------------

/// Upstream `build_bitwise`.
fn bitwise(ctx: &Ctx<'_>) -> Invoked<Compiled> {
    let cells = singles(ctx, 3)?;
    let mut b = CasmBuilder::default();
    let x = input_deref(&mut b, &cells[1])?;
    let y = input_deref(&mut b, &cells[2])?;
    let bw = input_buffer(&mut b, 4, &cells[0])?;
    b.buffer_write_and_inc(bw, x)?;
    b.buffer_write_and_inc(bw, y)?;
    let and = b.get_ref_and_inc(bw)?;
    let xor = b.get_ref_and_inc(bw)?;
    let or = b.get_ref_and_inc(bw)?;
    build_from_casm(
        ctx,
        b,
        vec![("Fallthrough", vec![vec![bw], vec![and], vec![xor], vec![or]], None)],
    )
}

/// Upstream `build_pedersen_hash`.
fn pedersen(ctx: &Ctx<'_>) -> Invoked<Compiled> {
    let cells = singles(ctx, 3)?;
    let mut b = CasmBuilder::default();
    let x = input_deref(&mut b, &cells[1])?;
    let y = input_deref(&mut b, &cells[2])?;
    let p = input_buffer(&mut b, 2, &cells[0])?;
    b.buffer_write_and_inc(p, x)?;
    b.buffer_write_and_inc(p, y)?;
    let r = b.get_ref_and_inc(p)?;
    build_from_casm(ctx, b, vec![("Fallthrough", vec![vec![p], vec![r]], None)])
}

/// Upstream `build_poseidon_permutation`.
fn hades_permutation(ctx: &Ctx<'_>) -> Invoked<Compiled> {
    let cells = singles(ctx, 4)?;
    let mut b = CasmBuilder::default();
    let s0 = input_deref(&mut b, &cells[1])?;
    let s1 = input_deref(&mut b, &cells[2])?;
    let s2 = input_deref(&mut b, &cells[3])?;
    let p = input_buffer(&mut b, 5, &cells[0])?;
    b.buffer_write_and_inc(p, s0)?;
    b.buffer_write_and_inc(p, s1)?;
    b.buffer_write_and_inc(p, s2)?;
    let r0 = b.get_ref_and_inc(p)?;
    let r1 = b.get_ref_and_inc(p)?;
    let r2 = b.get_ref_and_inc(p)?;
    build_from_casm(
        ctx,
        b,
        vec![("Fallthrough", vec![vec![p], vec![r0], vec![r1], vec![r2]], None)],
    )
}

fn diagnostics(ctx: &Ctx<'_>) -> Invoked<Compiled> {
    let mut b = CasmBuilder::default();
    match &ctx.lf.kind {
        Kind::Trace(flag) => {
            let n = b.constant(flag.clone());
            b.hint("AddTrace", &[("flag", n)], &[])?;
        }
        Kind::DebugPrint => {
            let refs = ref_cells(ctx);
            let [array] = refs.as_slice() else { return internal("print array") };
            let [s, e] = array.as_slice() else { return internal("print pointers") };
            let start = input_buffer(&mut b, 0, s)?;
            let end = input_buffer(&mut b, 0, e)?;
            b.hint("DebugPrint", &[("start", start), ("end", end)], &[])?;
        }
        Kind::UnsafePanic => {
            b.fail()?;
            return build_from_casm(ctx, b, vec![]);
        }
        _ => return internal("expected diagnostic"),
    }
    b.add_ap(0)?;
    build_from_casm(ctx, b, vec![("Fallthrough", vec![], None)])
}

// Boolean values are the two field elements 0 and 1. Keep the last
// expression deferred so a consumer can combine it with its store.
fn boolean(ctx: &Ctx<'_>) -> Invoked<Compiled> {
    let cells = singles(ctx, 2)?;
    let mut b = CasmBuilder::default();
    let x = input_deref(&mut b, &cells[0])?;
    let y = input_deref(&mut b, &cells[1])?;
    let value = match ctx.lf.kind {
        Kind::BoolAnd => b.bin_op(Mul, x, y)?,
        Kind::BoolOr => {
            let sum = temp_op(&mut b, Add, x, y)?;
            let product = temp_op(&mut b, Mul, x, y)?;
            b.bin_op(Sub, sum, product)?
        }
        Kind::BoolXor => {
            let diff = temp_op(&mut b, Sub, x, y)?;
            b.bin_op(Mul, diff, diff)?
        }
        _ => return internal("expected binary boolean operation"),
    };
    build_from_casm(ctx, b, vec![("Fallthrough", vec![vec![value]], None)])
}

fn boxed_fields(ctx: &Ctx<'_>, fields: &[TypeId]) -> Invoked<Compiled> {
    let invalid = || InvocationError::InvalidArgument("boxed struct pointer".into());
    let (base, offset) = singles(ctx, 1)?[0].to_deref_with_offset().ok_or_else(invalid)?;
    let mut at = i16::try_from(offset).map_err(|_| invalid())?;
    let mut refs = Vec::with_capacity(fields.len());
    for &field in fields {
        refs.push(vec![crate::expression::add_with_const(base, &BigInt::from(at))]);
        let size = i16::try_from(sized(ctx, field)?).map_err(|_| invalid())?;
        at = at.checked_add(size).ok_or_else(invalid)?;
    }
    build(ctx, vec![], vec![], vec![refs])
}

/// Upstream `build_bool_not`.
fn bool_not(ctx: &Ctx<'_>) -> Invoked<Compiled> {
    let cells = singles(ctx, 1)?;
    let mut b = CasmBuilder::default();
    let a = input_deref(&mut b, &cells[0])?;
    let one_imm = b.constant(1);
    let one = b.tempvar();
    b.assert_eq(one, one_imm)?;
    let res = b.bin_op(Sub, one, a)?;
    build_from_casm(ctx, b, vec![("Fallthrough", vec![vec![res]], None)])
}

/// Upstream `build_unbox`.
fn unbox(ctx: &Ctx<'_>, t: TypeId) -> Invoked<Compiled> {
    let size = sized(ctx, t)?;
    let cells = singles(ctx, 1)?;
    let ptr = cells[0]
        .to_deref()
        .ok_or_else(|| InvocationError::InvalidArgument("unbox operand is not a deref".into()))?;
    let out = (0..size)
        .map(|i| i16::try_from(i).map(|i| CellExpr::DoubleDeref(ptr, i)))
        .collect::<Result<Vec<_>, _>>()
        .map_err(|_| InvocationError::Internal("box offset".into()))?;
    build(ctx, vec![], vec![], vec![vec![out]])
}

/// Upstream `build_nullable_match_nullable`: an is-zero test on the pointer.
fn match_nullable(ctx: &Ctx<'_>) -> Invoked<Compiled> {
    let cells = singles(ctx, 1)?;
    if cells[0].to_deref().is_none() {
        return Err(InvocationError::InvalidArgument(
            "match_nullable operand is not a deref".into(),
        ));
    }
    is_zero(ctx)
}

/// Upstream `build_as_box`.
fn const_as_box(ctx: &Ctx<'_>, seg: usize, ty: TypeId) -> Invoked<Compiled> {
    let (instrs, _) = cost_table_pre();
    build(
        ctx,
        instrs,
        vec![
            Reloc { instruction: 0, target: RelocTarget::Segment(seg) },
            Reloc { instruction: 1, target: RelocTarget::Const(seg, ty) },
        ],
        vec![vec![vec![CellExpr::Deref(CellRef::ap(-1))]]],
    )
}

/// Upstream `validate_under_limit::<1>`.
fn validate_under_limit1(
    b: &mut CasmBuilder,
    limit: &BigInt,
    value: Var,
    rc: Var,
    aux: (Var, Var, Var, Var),
) -> Built<()> {
    let (x, y, x_part, y_fixed) = aux;
    let a_imm = limit / u128_max();
    let b_imm = limit % u128_max();
    let a = b.constant(a_imm);
    let b_fix = b.constant(u128_max() - b_imm + 1);
    let max_x = b.constant(u128_max());
    b.hint(
        "LinearSplit",
        &[("value", value), ("scalar", a), ("max_x", max_x)],
        &[("x", x), ("y", y)],
    )?;
    b.assert_bin_op(x_part, Mul, x, a)?;
    b.assert_bin_op(value, Add, x_part, y)?;
    b.buffer_write_and_inc(rc, x)?;
    b.buffer_write_and_inc(rc, y)?;
    b.assert_bin_op(y_fixed, Add, y, b_fix)?;
    b.buffer_write_and_inc(rc, y_fixed)
}

/// Upstream `validate_under_limit::<2>`: jumps to the exit `Done` unless `x = 2**128 - 1`, which
/// the range checks make impossible.
fn validate_under_limit2(
    b: &mut CasmBuilder,
    limit: &BigInt,
    value: Var,
    rc: Var,
    aux: [Var; 5],
) -> Built<()> {
    let [x, y, x_part, y_fixed, diff] = aux;
    let a_imm = limit / (u128_max() - 1);
    let b_imm = limit % (u128_max() - 1);
    let a = b.constant(a_imm);
    let b_fix = b.constant(u128_max() - b_imm + 1);
    let max_x1 = b.constant(u128_max());
    let max_x2 = b.constant(u128_max() - 1);
    b.hint(
        "LinearSplit",
        &[("value", value), ("scalar", a), ("max_x", max_x2)],
        &[("x", x), ("y", y)],
    )?;
    b.assert_bin_op(x_part, Mul, x, a)?;
    b.assert_bin_op(value, Add, x_part, y)?;
    b.buffer_write_and_inc(rc, y)?;
    b.assert_bin_op(y_fixed, Add, y, b_fix)?;
    b.buffer_write_and_inc(rc, y_fixed)?;
    b.buffer_write_and_inc(rc, x)?;
    b.assert_bin_op(diff, Sub, x, max_x1)?;
    b.jump_nz(diff, "Done")?;
    b.fail()
}

/// Upstream `build_felt252_range_reduction` onto `[lower, upper)`, with `verify_optimal_range`.
fn felt_range_reduction(ctx: &Ctx<'_>, lower: &BigInt, upper: &BigInt) -> Invoked<Compiled> {
    let cells = singles(ctx, 2)?;
    let t = non_fallthrough_target(ctx)?;
    let size = upper - lower;
    let mut b = CasmBuilder::default();
    let rc = input_buffer(&mut b, 0, &cells[0])?;
    let value = input_deref(&mut b, &cells[1])?;
    let size_v = b.constant(size.clone());
    let minus_lower = b.constant(-lower);
    let range_upper = b.constant(upper.clone());
    let canonical = b.bin_op(Add, value, minus_lower)?;
    let in_range = b.tempvar();
    b.hint("TestLessThan", &[("lhs", canonical), ("rhs", size_v)], &[("dst", in_range)])?;
    b.jump_nz(in_range, "InRange")?;
    let validated = b.maybe_tempvar_bin_op(Sub, value, range_upper)?;
    let aux = [b.tempvar(), b.tempvar(), b.tempvar(), b.tempvar(), b.tempvar()];
    validate_under_limit2(&mut b, &(prime() - &size), validated, rc, aux)?;
    b.label("InRange")?;
    let rc_val = b.maybe_tempvar_bin_op(Add, value, minus_lower)?;
    b.buffer_write_and_inc(rc, rc_val)?;
    if size < u128_bound() {
        let fixer = b.constant(u128_bound() - upper);
        let rc_val = b.maybe_tempvar_bin_op(Add, value, fixer)?;
        b.buffer_write_and_inc(rc, rc_val)?;
    }
    build_from_casm(
        ctx,
        b,
        vec![("Fallthrough", vec![vec![rc], vec![value]], None), ("Done", vec![vec![rc]], Some(t))],
    )
}

/// Upstream `build_u256_is_zero`.
fn u256_is_zero(ctx: &Ctx<'_>) -> Invoked<Compiled> {
    let cells = ref_cells(ctx);
    let [value] = cells.as_slice() else {
        return Err(InvocationError::InvalidArgument("u256_is_zero takes a u256".into()));
    };
    let [x0, y0] = value.as_slice() else {
        return Err(InvocationError::InvalidArgument("u256_is_zero takes a u256".into()));
    };
    let t = non_fallthrough_target(ctx)?;
    let mut b = CasmBuilder::default();
    let x = input_deref(&mut b, x0)?;
    let y = input_deref(&mut b, y0)?;
    b.jump_nz(x, "Target")?;
    b.jump_nz(y, "Target")?;
    build_from_casm(
        ctx,
        b,
        vec![("Fallthrough", vec![], None), ("Target", vec![vec![x, y]], Some(t))],
    )
}

// The field is smaller than twice the base address bound. Constrain the result
// in the chosen interval on both paths, using identical stack slots at the join.
fn storage_base(ctx: &Ctx<'_>) -> Invoked<Compiled> {
    let args = singles(ctx, 2)?;
    let mut b = CasmBuilder::default();
    let rc = input_buffer(&mut b, 2, &args[0])?;
    let addr = input_deref(&mut b, &args[1])?;
    let aux = std::array::from_fn(|_| b.tempvar());
    let small = b.tempvar();
    let result = b.tempvar();
    let bound = (BigInt::one() << 251_u32) - BigInt::from(256);
    let limit = b.constant(bound.clone());
    b.hint("TestLessThan", &[("lhs", addr), ("rhs", limit)], &[("dst", small)])?;
    b.jump_nz(small, "Keep")?;
    b.assert_bin_op(result, Sub, addr, limit)?;
    validate_under_limit1(
        &mut b,
        &(prime() - &bound),
        result,
        rc,
        (aux[0], aux[1], aux[2], aux[3]),
    )?;
    b.jump("Done")?;
    b.label("Keep")?;
    b.assert_eq(result, addr)?;
    validate_under_limit2(&mut b, &bound, result, rc, aux)?;
    b.label("Done")?;
    build_from_casm(ctx, b, vec![("Fallthrough", vec![vec![rc], vec![result]], None)])
}

/// Upstream `build_unsigned_try_from_felt252`.
fn unsigned_try_from_felt(ctx: &Ctx<'_>, bits: u32) -> Invoked<Compiled> {
    let cells = singles(ctx, 2)?;
    let t = non_fallthrough_target(ctx)?;
    let bound = BigInt::one() << bits;
    let mut b = CasmBuilder::default();
    let rc = input_buffer(&mut b, 2, &cells[0])?;
    let value = input_deref(&mut b, &cells[1])?;
    let aux = (b.tempvar(), b.tempvar(), b.tempvar(), b.tempvar());
    let limit = b.constant(bound.clone());
    let is_valid = b.tempvar();
    b.hint("TestLessThan", &[("lhs", value), ("rhs", limit)], &[("dst", is_valid)])?;
    b.jump_nz(is_valid, "IsValidValue")?;
    let shifted = b.tempvar();
    b.assert_bin_op(shifted, Sub, value, limit)?;
    validate_under_limit1(&mut b, &(prime() - &bound), shifted, rc, aux)?;
    b.jump("Failure")?;
    b.label("IsValidValue")?;
    validate_under_limit1(&mut b, &bound, value, rc, aux)?;
    build_from_casm(
        ctx,
        b,
        vec![
            ("Fallthrough", vec![vec![rc], vec![value]], None),
            ("Failure", vec![vec![rc]], Some(t)),
        ],
    )
}

/// Upstream `build_u128_from_felt252`.
#[allow(clippy::similar_names)]
fn u128s_from_felt(ctx: &Ctx<'_>) -> Invoked<Compiled> {
    let cells = singles(ctx, 2)?;
    let t = non_fallthrough_target(ctx)?;
    let max_x: BigInt = "10633823966279327296825105735305134080"
        .parse()
        .map_err(|_| InvocationError::Internal("constant".into()))?;
    let max_y = BigInt::zero();
    let mut b = CasmBuilder::default();
    let rc = input_buffer(&mut b, 3, &cells[0])?;
    let value = input_deref(&mut b, &cells[1])?;
    let is_u128 = b.tempvar();
    let limit = b.constant(u128_bound());
    b.hint("TestLessThan", &[("lhs", value), ("rhs", limit)], &[("dst", is_u128)])?;
    b.jump_nz(is_u128, "NoOverflow")?;
    let x2128 = b.tempvar();
    let x_minus_max_x = b.tempvar();
    let rced = b.tempvar();
    let x = b.tempvar();
    let y = b.tempvar();
    b.hint("DivMod", &[("lhs", value), ("rhs", limit)], &[("quotient", x), ("remainder", y)])?;
    b.buffer_write_and_inc(rc, x)?;
    b.buffer_write_and_inc(rc, y)?;
    b.assert_bin_op(x2128, Mul, x, limit)?;
    b.assert_bin_op(value, Add, x2128, y)?;
    let minus_max_x = b.constant(-max_x.clone());
    b.assert_bin_op(x_minus_max_x, Add, x, minus_max_x)?;
    b.jump_nz(x_minus_max_x, "XNotMaxX")?;
    let le_fix = b.constant(u128_bound() - max_y - 1);
    b.assert_bin_op(rced, Add, y, le_fix)?;
    b.jump("WriteRcedValue")?;
    b.label("XNotMaxX")?;
    let lt_fix = b.constant(u128_bound() - max_x);
    b.assert_bin_op(rced, Add, x, lt_fix)?;
    b.label("WriteRcedValue")?;
    b.buffer_write_and_inc(rc, rced)?;
    b.jump_nz(x, "FailureHandle")?;
    b.fail()?;
    b.label("NoOverflow")?;
    b.buffer_write_and_inc(rc, value)?;
    build_from_casm(
        ctx,
        b,
        vec![
            ("Fallthrough", vec![vec![rc], vec![value]], None),
            ("FailureHandle", vec![vec![rc], vec![x], vec![y]], Some(t)),
        ],
    )
}

/// Upstream `build_u256_divmod`.
#[allow(clippy::too_many_lines)]
fn u256_divmod(ctx: &Ctx<'_>) -> Invoked<Compiled> {
    let cells = ref_cells(ctx);
    let ([rc0], [n0, n1], [dv0, dv1]) = (
        cells.first().map_or(&[][..], Vec::as_slice),
        cells.get(1).map_or(&[][..], Vec::as_slice),
        cells.get(2).map_or(&[][..], Vec::as_slice),
    ) else {
        return Err(InvocationError::InvalidArgument("u256_safe_divmod arguments".into()));
    };
    if cells.len() != 3 {
        return Err(InvocationError::InvalidArgument("u256_safe_divmod arguments".into()));
    }
    let mut b = CasmBuilder::default();
    let rc = input_buffer(&mut b, 5, rc0)?;
    let dividend0 = input_deref(&mut b, n0)?;
    let dividend1 = input_deref(&mut b, n1)?;
    let divisor0 = input_deref(&mut b, dv0)?;
    let divisor1 = input_deref(&mut b, dv1)?;
    let zero = b.constant(0);
    let one = b.constant(1);
    let u128_minus_u64 = b.constant(u128_max() - ((BigInt::one() << 64_u32) - 1));
    let limit = b.constant(u128_bound());
    let q0 = b.tempvar();
    let q1 = b.tempvar();
    let r0 = b.tempvar();
    let r1 = b.tempvar();
    b.hint(
        "Uint256DivMod",
        &[
            ("dividend0", dividend0),
            ("dividend1", dividend1),
            ("divisor0", divisor0),
            ("divisor1", divisor1),
        ],
        &[("quotient0", q0), ("quotient1", q1), ("remainder0", r0), ("remainder1", r1)],
    )?;
    for v in [q0, q1, r0, r1] {
        b.buffer_write_and_inc(rc, v)?;
    }
    let diff1 = b.tempvar();
    b.assert_bin_op(diff1, Sub, divisor1, r1)?;
    let diff0 = b.tempvar();
    let diff0_min1 = b.tempvar();
    b.jump_nz(diff1, "HighDiff")?;
    b.assert_bin_op(diff0, Sub, divisor0, r0)?;
    b.assert_bin_op(diff0_min1, Sub, diff0, one)?;
    b.buffer_write_and_inc(rc, diff0_min1)?;
    b.jump("After")?;
    b.label("HighDiff")?;
    b.add_ap(1)?;
    b.buffer_write_and_inc(rc, diff1)?;
    b.label("After")?;
    let low = b.tempvar();
    let high = b.tempvar();
    b.hint("WideMul128", &[("lhs", q0), ("rhs", divisor0)], &[("high", high), ("low", low)])?;
    let part0 = b.tempvar();
    b.assert_bin_op(part0, Add, low, r0)?;
    let part1 = b.tempvar();
    b.assert_bin_op(part1, Sub, part0, dividend0)?;
    let leftover = b.tempvar();
    b.assert_bin_op(leftover, Div, part1, limit)?;
    b.assert_bin_op(leftover, Mul, leftover, leftover)?;
    let small = b.tempvar();
    let large = b.tempvar();
    b.jump_nz(q1, "DIVISOR1_EQ_ZERO")?;
    let q0_lt = b.tempvar();
    b.hint("TestLessThan", &[("lhs", q0), ("rhs", divisor1)], &[("dst", q0_lt)])?;
    b.jump_nz(q0_lt, "QUOTIENT0_LESS_THAN_DIVISOR1")?;
    b.assert_eq(small, divisor1)?;
    b.assert_eq(large, q0)?;
    b.jump("MERGE")?;
    b.label("QUOTIENT0_LESS_THAN_DIVISOR1")?;
    b.assert_eq(small, q0)?;
    b.assert_eq(large, divisor1)?;
    b.jump("MERGE")?;
    b.label("DIVISOR1_EQ_ZERO")?;
    b.assert_eq(divisor1, zero)?;
    let q1_lt = b.tempvar();
    b.hint("TestLessThan", &[("lhs", q1), ("rhs", divisor0)], &[("dst", q1_lt)])?;
    b.jump_nz(q1_lt, "QUOTIENT1_LESS_THAN_DIVISOR0")?;
    b.assert_eq(small, divisor0)?;
    b.assert_eq(large, q1)?;
    b.jump("MERGE")?;
    b.label("QUOTIENT1_LESS_THAN_DIVISOR0")?;
    b.assert_eq(small, q1)?;
    b.assert_eq(large, divisor0)?;
    b.label("MERGE")?;
    let small_fixed = b.tempvar();
    b.assert_bin_op(small_fixed, Add, small, u128_minus_u64)?;
    b.buffer_write_and_inc(rc, small_fixed)?;
    let qd1 = b.tempvar();
    b.assert_bin_op(qd1, Mul, small, large)?;
    let p0 = b.tempvar();
    b.assert_bin_op(p0, Add, leftover, high)?;
    let p1 = b.tempvar();
    b.assert_bin_op(p1, Add, p0, r1)?;
    b.assert_bin_op(dividend1, Add, p1, qd1)?;
    build_from_casm(
        ctx,
        b,
        vec![(
            "Fallthrough",
            vec![vec![rc], vec![q0, q1], vec![r0, r1], vec![q0, divisor0, high, low]],
            None,
        )],
    )
}

// Signed integers --------------------------------------------------------------------------------

/// Upstream `build_sint_overflowing_operation`.
fn sint_overflowing(ctx: &Ctx<'_>, op: FeltOp, min: &BigInt, max: &BigInt) -> Invoked<Compiled> {
    let cells = singles(ctx, 3)?;
    let (below, above) = match ctx.inv.branches.as_slice() {
        [f, b1, b2] if f.target == BranchTarget::Fallthrough => match (b1.target, b2.target) {
            (BranchTarget::Statement(x), BranchTarget::Statement(y)) => (x, y),
            _ => return internal("malformed invocation"),
        },
        _ => return internal("malformed invocation"),
    };
    let mut b = CasmBuilder::default();
    let rc = input_buffer(&mut b, 1, &cells[0])?;
    let lhs = input_deref(&mut b, &cells[1])?;
    let rhs = input_deref(&mut b, &cells[2])?;
    let value = b.tempvar();
    b.assert_bin_op(value, if op == FeltOp::Add { Add } else { Sub }, lhs, rhs)?;
    let fixer = b.constant(-min.clone());
    let width = max - min + 1;
    let size = b.constant(width);
    let canonical = b.bin_op(Add, value, fixer)?;
    let in_range = b.tempvar();
    b.hint("TestLessThan", &[("lhs", canonical), ("rhs", size)], &[("dst", in_range)])?;
    b.jump_nz(in_range, "IsInRange")?;
    let is_above = b.tempvar();
    let above_bound = b.constant(u128_bound());
    b.hint("TestLessThan", &[("lhs", value), ("rhs", above_bound)], &[("dst", is_above)])?;
    b.jump_nz(is_above, "IsAbove")?;
    let min_fixer = b.constant(u128_bound() - min);
    let rc_below = b.tempvar();
    b.assert_bin_op(rc_below, Add, value, min_fixer)?;
    b.buffer_write_and_inc(rc, rc_below)?;
    let fixed_below = b.bin_op(Add, value, size)?;
    b.jump("Below")?;
    b.label("IsAbove")?;
    let max_plus_one = b.constant(max + 1);
    let rc_above = b.tempvar();
    b.assert_bin_op(rc_above, Sub, value, max_plus_one)?;
    b.buffer_write_and_inc(rc, rc_above)?;
    let fixed_above = b.bin_op(Sub, value, size)?;
    b.jump("Above")?;
    b.label("IsInRange")?;
    let rc_val = b.tempvar();
    b.assert_eq(rc_val, canonical)?;
    b.buffer_write_and_inc(rc, rc_val)?;
    let h = BigInt::one() << 127_u32;
    if !(*min == -h.clone() && *max == h - 1) {
        let limit_fixer = b.constant(u128_max() - max);
        let rc_val2 = b.tempvar();
        b.assert_bin_op(rc_val2, Add, value, limit_fixer)?;
        b.buffer_write_and_inc(rc, rc_val2)?;
    }
    build_from_casm(
        ctx,
        b,
        vec![
            ("Fallthrough", vec![vec![rc], vec![value]], None),
            ("Below", vec![vec![rc], vec![fixed_below]], Some(below)),
            ("Above", vec![vec![rc], vec![fixed_above]], Some(above)),
        ],
    )
}

// Arrays (continued) -----------------------------------------------------------------------------

/// Upstream `build_pop_front` (`front`) and `build_pop_back`.
fn array_pop(ctx: &Ctx<'_>, t: TypeId, front: bool) -> Invoked<Compiled> {
    let cells = ref_cells(ctx);
    let [arr] = cells.as_slice() else {
        return Err(InvocationError::InvalidArgument("array pop arguments".into()));
    };
    let [s0, e0] = arr.as_slice() else {
        return Err(InvocationError::InvalidArgument("array pop arguments".into()));
    };
    let size = sized(ctx, t)?;
    let target = non_fallthrough_target(ctx)?;
    let mut b = CasmBuilder::default();
    let start = input_deref(&mut b, s0)?;
    let end = input_deref(&mut b, e0)?;
    let non_empty = b.tempvar();
    b.assert_bin_op(non_empty, Sub, end, start)?;
    b.jump_nz(non_empty, "NonEmpty")?;
    b.jump("Failure")?;
    b.label("NonEmpty")?;
    let size_v = b.constant(size);
    let exits = if front {
        let empty = if matches!(ctx.lf.kind, Kind::ArrayPopConsume(_)) {
            vec![]
        } else {
            vec![vec![start, end]]
        };
        let new_start = b.bin_op(Add, start, size_v)?;
        vec![
            ("Fallthrough", vec![vec![new_start, end], vec![start]], None),
            ("Failure", empty, Some(target)),
        ]
    } else {
        let new_end = b.bin_op(Sub, end, size_v)?;
        vec![
            ("Fallthrough", vec![vec![start, new_end], vec![new_end]], None),
            ("Failure", vec![vec![start, end]], Some(target)),
        ]
    };
    build_from_casm(ctx, b, exits)
}

/// Upstream `build_array_get`.
fn array_get(ctx: &Ctx<'_>, t: TypeId) -> Invoked<Compiled> {
    let cells = ref_cells(ctx);
    let [rc_c, arr, idx] = cells.as_slice() else {
        return Err(InvocationError::InvalidArgument("array_get arguments".into()));
    };
    let ([rc0], [s0, e0], [i0]) = (rc_c.as_slice(), arr.as_slice(), idx.as_slice()) else {
        return Err(InvocationError::InvalidArgument("array_get arguments".into()));
    };
    let size = sized(ctx, t)?;
    let target = non_fallthrough_target(ctx)?;
    let mut b = CasmBuilder::default();
    let index = input_deref_or_imm(&mut b, i0)?;
    let start = input_deref(&mut b, s0)?;
    let end = input_deref(&mut b, e0)?;
    let rc = input_buffer(&mut b, 1, rc0)?;
    let size_v = b.constant(size);
    let len = b.tempvar();
    b.assert_bin_op(len, Sub, end, start)?;
    let offset = b.maybe_tempvar_bin_op(Mul, index, size_v)?;
    let in_range = b.tempvar();
    b.hint("TestLessThan", &[("lhs", offset), ("rhs", len)], &[("dst", in_range)])?;
    b.jump_nz(in_range, "InRange")?;
    let diff = b.tempvar();
    b.assert_bin_op(diff, Sub, offset, len)?;
    b.buffer_write_and_inc(rc, diff)?;
    b.jump("FailureHandle")?;
    b.label("InRange")?;
    let one = b.constant(1);
    let plus1 = b.tempvar();
    b.assert_bin_op(plus1, Add, offset, one)?;
    let diff2 = b.tempvar();
    b.assert_bin_op(diff2, Sub, len, plus1)?;
    b.buffer_write_and_inc(rc, diff2)?;
    let cell = b.bin_op(Add, start, offset)?;
    build_from_casm(
        ctx,
        b,
        vec![
            ("Fallthrough", vec![vec![rc], vec![cell]], None),
            ("FailureHandle", vec![vec![rc]], Some(target)),
        ],
    )
}

/// Upstream `build_array_slice`.
fn array_slice(ctx: &Ctx<'_>, t: TypeId) -> Invoked<Compiled> {
    let cells = ref_cells(ctx);
    let [rc_c, arr, st, ln] = cells.as_slice() else {
        return Err(InvocationError::InvalidArgument("array_slice arguments".into()));
    };
    let ([rc0], [s0, e0], [st0], [ln0]) =
        (rc_c.as_slice(), arr.as_slice(), st.as_slice(), ln.as_slice())
    else {
        return Err(InvocationError::InvalidArgument("array_slice arguments".into()));
    };
    let size = sized(ctx, t)?;
    let target = non_fallthrough_target(ctx)?;
    let mut b = CasmBuilder::default();
    let slice_start = input_deref(&mut b, st0)?;
    let slice_len = input_deref_or_imm(&mut b, ln0)?;
    let start = input_deref(&mut b, s0)?;
    let end = input_deref(&mut b, e0)?;
    let rc = input_buffer(&mut b, 1, rc0)?;
    let size_v = b.constant(size);
    let len = b.tempvar();
    b.assert_bin_op(len, Sub, end, start)?;
    let slice_end = b.tempvar();
    b.assert_bin_op(slice_end, Add, slice_start, slice_len)?;
    let end_cells = b.maybe_tempvar_bin_op(Mul, slice_end, size_v)?;
    let in_range = b.tempvar();
    b.hint("TestLessThanOrEqual", &[("lhs", end_cells), ("rhs", len)], &[("dst", in_range)])?;
    b.jump_nz(in_range, "InRange")?;
    let one = b.constant(1);
    let len_plus1 = b.tempvar();
    b.assert_bin_op(len_plus1, Add, len, one)?;
    let diff = b.tempvar();
    b.assert_bin_op(diff, Sub, end_cells, len_plus1)?;
    b.buffer_write_and_inc(rc, diff)?;
    b.jump("FailureHandle")?;
    b.label("InRange")?;
    let diff2 = b.tempvar();
    b.assert_bin_op(diff2, Sub, len, end_cells)?;
    b.buffer_write_and_inc(rc, diff2)?;
    let start_cells = b.maybe_tempvar_bin_op(Mul, slice_start, size_v)?;
    let start_cell = b.bin_op(Add, start, start_cells)?;
    let end_cell = b.bin_op(Add, start, end_cells)?;
    build_from_casm(
        ctx,
        b,
        vec![
            ("Fallthrough", vec![vec![rc], vec![start_cell, end_cell]], None),
            ("FailureHandle", vec![vec![rc]], Some(target)),
        ],
    )
}

/// Upstream `build_array_len`.
fn array_len(ctx: &Ctx<'_>, t: TypeId) -> Invoked<Compiled> {
    let cells = ref_cells(ctx);
    let [arr] = cells.as_slice() else {
        return Err(InvocationError::InvalidArgument("array_len arguments".into()));
    };
    let [s0, e0] = arr.as_slice() else {
        return Err(InvocationError::InvalidArgument("array_len arguments".into()));
    };
    let size = sized(ctx, t)?;
    let mut b = CasmBuilder::default();
    let start = input_deref(&mut b, s0)?;
    let end = input_deref(&mut b, e0)?;
    let len = if size == 1 {
        b.bin_op(Sub, end, start)?
    } else {
        let total = b.tempvar();
        b.assert_bin_op(total, Sub, end, start)?;
        let size_v = b.constant(size);
        b.bin_op(Div, total, size_v)?
    };
    build_from_casm(ctx, b, vec![("Fallthrough", vec![vec![len]], None)])
}

/// Upstream `build_u512_safe_divmod_by_u256`.
#[allow(clippy::too_many_lines, clippy::similar_names)]
fn u512_divmod(ctx: &Ctx<'_>) -> Invoked<Compiled> {
    let cells = ref_cells(ctx);
    let bad = || InvocationError::InvalidArgument("u512_safe_divmod_by_u256 arguments".into());
    let [rc_c, n, d] = cells.as_slice() else { return Err(bad()) };
    let ([rc0], [n0, n1, n2, n3], [dv0, dv1]) = (rc_c.as_slice(), n.as_slice(), d.as_slice())
    else {
        return Err(bad());
    };
    let mut b = CasmBuilder::default();
    let rc = input_buffer(&mut b, 9, rc0)?;
    let dividend0 = input_deref(&mut b, n0)?;
    let dividend1 = input_deref(&mut b, n1)?;
    let dividend2 = input_deref(&mut b, n2)?;
    let dividend3 = input_deref(&mut b, n3)?;
    let divisor0 = input_deref(&mut b, dv0)?;
    let divisor1 = input_deref(&mut b, dv1)?;
    let zero = b.constant(0);
    let one = b.constant(1);
    let minus4 = b.constant(u128_max() - 3);
    let u128_minus_u64 = b.constant(u128_max() - ((BigInt::one() << 64_u32) - 1));
    let limit = b.constant(u128_bound());
    let q0 = b.tempvar();
    let q1 = b.tempvar();
    let q2 = b.tempvar();
    let q3 = b.tempvar();
    let r0 = b.tempvar();
    let r1 = b.tempvar();
    b.hint(
        "Uint512DivModByUint256",
        &[
            ("dividend0", dividend0),
            ("dividend1", dividend1),
            ("dividend2", dividend2),
            ("dividend3", dividend3),
            ("divisor0", divisor0),
            ("divisor1", divisor1),
        ],
        &[
            ("quotient0", q0),
            ("quotient1", q1),
            ("quotient2", q2),
            ("quotient3", q3),
            ("remainder0", r0),
            ("remainder1", r1),
        ],
    )?;
    for v in [q0, q1, q2, q3, r0, r1] {
        b.buffer_write_and_inc(rc, v)?;
    }
    let diff1 = b.tempvar();
    b.assert_bin_op(diff1, Sub, divisor1, r1)?;
    b.add_ap(12)?;
    let diff0 = b.tempvar();
    let diff0_min1 = b.tempvar();
    b.jump_nz(diff1, "HighDiff")?;
    b.assert_bin_op(diff0, Sub, divisor0, r0)?;
    b.assert_bin_op(diff0_min1, Sub, diff0, one)?;
    b.buffer_write_and_inc(rc, diff0_min1)?;
    b.jump("After")?;
    b.label("HighDiff")?;
    b.buffer_write_and_inc(rc, diff1)?;
    b.label("After")?;
    let wide_mul = |b: &mut CasmBuilder, x: Var, y: Var| -> Built<(Var, Var)> {
        let low = b.tempvar();
        let high = b.tempvar();
        b.hint("WideMul128", &[("lhs", x), ("rhs", y)], &[("high", high), ("low", low)])?;
        Ok((low, high))
    };
    let (q0d0l, q0d0h) = wide_mul(&mut b, q0, divisor0)?;
    let (q1d0l, q1d0h) = wide_mul(&mut b, q1, divisor0)?;
    let (q0d1l, q0d1h) = wide_mul(&mut b, q0, divisor1)?;
    let (q1d1l, q1d1h) = wide_mul(&mut b, q1, divisor1)?;
    let (q2d0l, q2d0h) = wide_mul(&mut b, q2, divisor0)?;
    let tv = |b: &mut CasmBuilder, op: CellOperator, x: Var, y: Var| -> Built<Var> {
        let t = b.tempvar();
        b.assert_bin_op(t, op, x, y)?;
        Ok(t)
    };
    let p0 = tv(&mut b, Add, q0d0l, r0)?;
    let p1 = tv(&mut b, Sub, p0, dividend0)?;
    let left0 = tv(&mut b, Div, p1, limit)?;
    b.assert_bin_op(left0, Mul, left0, left0)?;
    let p0 = tv(&mut b, Add, left0, q0d0h)?;
    let p1 = tv(&mut b, Add, p0, q1d0l)?;
    let p2 = tv(&mut b, Add, p1, q0d1l)?;
    let p3 = tv(&mut b, Add, p2, r1)?;
    let p4 = tv(&mut b, Sub, p3, dividend1)?;
    let left1 = tv(&mut b, Div, p4, limit)?;
    b.buffer_write_and_inc(rc, left1)?;
    let a1 = tv(&mut b, Add, left1, minus4)?;
    b.buffer_write_and_inc(rc, a1)?;
    let p0 = tv(&mut b, Add, left1, q1d0h)?;
    let p1 = tv(&mut b, Add, p0, q0d1h)?;
    let p2 = tv(&mut b, Add, p1, q1d1l)?;
    let p3 = tv(&mut b, Add, p2, q2d0l)?;
    let p4 = tv(&mut b, Sub, p3, dividend2)?;
    let left2 = tv(&mut b, Div, p4, limit)?;
    b.buffer_write_and_inc(rc, left2)?;
    let a2 = tv(&mut b, Add, left2, minus4)?;
    b.buffer_write_and_inc(rc, a2)?;
    let small = b.tempvar();
    let large = b.tempvar();
    b.jump_nz(q3, "DIVISOR1_EQ_ZERO")?;
    let q2_lt = b.tempvar();
    b.hint("TestLessThan", &[("lhs", q2), ("rhs", divisor1)], &[("dst", q2_lt)])?;
    b.jump_nz(q2_lt, "QUOTIENT2_LESS_THAN_DIVISOR1")?;
    b.assert_eq(small, divisor1)?;
    b.assert_eq(large, q2)?;
    b.jump("MERGE")?;
    b.label("QUOTIENT2_LESS_THAN_DIVISOR1")?;
    b.assert_eq(small, q2)?;
    b.assert_eq(large, divisor1)?;
    b.jump("MERGE")?;
    b.label("DIVISOR1_EQ_ZERO")?;
    b.assert_eq(divisor1, zero)?;
    let q3_lt = b.tempvar();
    b.hint("TestLessThan", &[("lhs", q3), ("rhs", divisor0)], &[("dst", q3_lt)])?;
    b.jump_nz(q3_lt, "QUOTIENT3_LESS_THAN_DIVISOR0")?;
    b.assert_eq(small, divisor0)?;
    b.assert_eq(large, q3)?;
    b.jump("MERGE")?;
    b.label("QUOTIENT3_LESS_THAN_DIVISOR0")?;
    b.assert_eq(small, q3)?;
    b.assert_eq(large, divisor0)?;
    b.label("MERGE")?;
    let small_fixed = tv(&mut b, Add, small, u128_minus_u64)?;
    b.buffer_write_and_inc(rc, small_fixed)?;
    let qd3 = tv(&mut b, Mul, small, large)?;
    let e0 = tv(&mut b, Add, left2, q2d0h)?;
    let e1 = tv(&mut b, Add, e0, q1d1h)?;
    b.assert_bin_op(dividend3, Add, e1, qd3)?;
    build_from_casm(
        ctx,
        b,
        vec![(
            "Fallthrough",
            vec![
                vec![rc],
                vec![q0, q1, q2, q3],
                vec![r0, r1],
                vec![q0, divisor0, q0d0h, q0d0l],
                vec![q0, divisor1, q0d1h, q0d1l],
                vec![q1, divisor0, q1d0h, q1d0l],
                vec![q1, divisor1, q1d1h, q1d1l],
                vec![q2, divisor0, q2d0h, q2d0l],
            ],
            None,
        )],
    )
}

// Square roots, system calls, byte reversal and elliptic curves (ports of the Haskell bodies,
// which follow upstream `int/unsigned.rs`, `int/unsigned256.rs`, `int/unsigned128.rs`,
// `starknet/mod.rs`, `array.rs` and `ec.rs`).

/// `tempvar x = a op b;`: a new temporary, then the assertion.
fn temp_op(b: &mut CasmBuilder, op: CellOperator, x: Var, y: Var) -> Built<Var> {
    let v = b.tempvar();
    b.assert_bin_op(v, op, x, y)?;
    Ok(v)
}

/// Upstream `build_sqrt` (`int/unsigned.rs`).
fn uint_sqrt(ctx: &Ctx<'_>) -> Invoked<Compiled> {
    let cells = singles(ctx, 2)?;
    let mut b = CasmBuilder::default();
    let rc = input_buffer(&mut b, 3, &cells[0])?;
    let value = input_deref(&mut b, &cells[1])?;
    let fixed_root = b.tempvar();
    let root_squared = b.tempvar();
    let value_minus_root_squared = b.tempvar();
    let root_times_two = b.tempvar();
    let diff = b.tempvar();
    let root = b.tempvar();
    b.hint("SquareRoot", &[("value", value)], &[("dst", root)])?;
    let fixer = b.constant(u128_max() - ((BigInt::one() << 125_u32) - 1));
    b.assert_bin_op(fixed_root, Add, root, fixer)?;
    b.buffer_write_and_inc(rc, root)?;
    b.buffer_write_and_inc(rc, fixed_root)?;
    b.assert_bin_op(root_squared, Mul, root, root)?;
    b.assert_bin_op(value_minus_root_squared, Sub, value, root_squared)?;
    b.buffer_write_and_inc(rc, value_minus_root_squared)?;
    b.assert_bin_op(root_times_two, Add, root, root)?;
    b.assert_bin_op(diff, Sub, root_times_two, value_minus_root_squared)?;
    b.buffer_write_and_inc(rc, diff)?;
    build_from_casm(ctx, b, vec![("Fallthrough", vec![vec![rc], vec![root]], None)])
}

/// Upstream `build_u256_sqrt` (`int/unsigned256.rs`).
fn u256_sqrt(ctx: &Ctx<'_>) -> Invoked<Compiled> {
    let cells = ref_cells(ctx);
    let bad =
        || InvocationError::InvalidArgument("u256_sqrt takes a range check and a u256".into());
    let [rc_cells, value_cells] = cells.as_slice() else { return Err(bad()) };
    let ([rc0], [low0, high0]) = (rc_cells.as_slice(), value_cells.as_slice()) else {
        return Err(bad());
    };
    let mut b = CasmBuilder::default();
    let rc = input_buffer(&mut b, 6, rc0)?;
    let value_low = input_deref(&mut b, low0)?;
    let value_high = input_deref(&mut b, high0)?;
    let u64_limit = b.constant(BigInt::one() << 64_u32);
    let u128_limit = b.constant(u128_bound());
    let u128_minus_u65 = b.constant(u128_bound() - (BigInt::one() << 65_u32));
    let u128_half = b.constant(BigInt::one() << 127_u32);
    let sqrt0 = b.tempvar();
    let sqrt1 = b.tempvar();
    let remainder_low = b.tempvar();
    let remainder_high = b.tempvar();
    let ge_u128 = b.tempvar();
    b.hint(
        "Uint256SquareRoot",
        &[("value_low", value_low), ("value_high", value_high)],
        &[
            ("sqrt0", sqrt0),
            ("sqrt1", sqrt1),
            ("remainder_low", remainder_low),
            ("remainder_high", remainder_high),
            ("sqrt_mul_2_minus_remainder_ge_u128", ge_u128),
        ],
    )?;
    b.buffer_write_and_inc(rc, sqrt0)?;
    b.buffer_write_and_inc(rc, sqrt1)?;
    let sqrt_sum = temp_op(&mut b, Add, sqrt0, sqrt1)?;
    let a = temp_op(&mut b, Add, sqrt_sum, u128_minus_u65)?;
    b.buffer_write_and_inc(rc, a)?;
    b.buffer_write_and_inc(rc, remainder_low)?;
    b.assert_bin_op(remainder_high, Mul, remainder_high, remainder_high)?;
    let element0 = temp_op(&mut b, Mul, sqrt0, sqrt0)?;
    let accum0 = temp_op(&mut b, Add, remainder_low, element0)?;
    let accum1 = temp_op(&mut b, Sub, accum0, value_low)?;
    let accum2 = temp_op(&mut b, Div, accum1, u64_limit)?;
    let temp = temp_op(&mut b, Add, accum2, u128_half)?;
    b.buffer_write_and_inc(rc, temp)?;
    let element1 = temp_op(&mut b, Mul, sqrt0, sqrt1)?;
    let accum3 = temp_op(&mut b, Add, accum2, element1)?;
    let accum4 = temp_op(&mut b, Add, accum3, element1)?;
    let accum5 = temp_op(&mut b, Div, accum4, u64_limit)?;
    b.buffer_write_and_inc(rc, accum5)?;
    let accum6 = temp_op(&mut b, Add, accum5, remainder_high)?;
    let element2 = temp_op(&mut b, Mul, sqrt1, sqrt1)?;
    b.assert_bin_op(value_high, Add, accum6, element2)?;
    let shifted_sqrt1 = temp_op(&mut b, Mul, sqrt1, u64_limit)?;
    let root = temp_op(&mut b, Add, sqrt0, shifted_sqrt1)?;
    let shifted_remainder_high = temp_op(&mut b, Mul, remainder_high, u128_limit)?;
    let remainder = temp_op(&mut b, Add, remainder_low, shifted_remainder_high)?;
    let sqrt_mul2 = temp_op(&mut b, Add, root, root)?;
    let sqrt_mul2_minus_remainder = temp_op(&mut b, Sub, sqrt_mul2, remainder)?;
    let fixed = b.tempvar();
    b.jump_nz(ge_u128, "SqrtMul2MinusRemainderGeU128")?;
    b.buffer_write_and_inc(rc, sqrt_mul2_minus_remainder)?;
    b.jump("Done")?;
    b.label("SqrtMul2MinusRemainderGeU128")?;
    b.assert_bin_op(fixed, Sub, sqrt_mul2_minus_remainder, u128_limit)?;
    b.buffer_write_and_inc(rc, fixed)?;
    b.label("Done")?;
    build_from_casm(ctx, b, vec![("Fallthrough", vec![vec![rc], vec![root]], None)])
}

/// Upstream `build_syscalls` (`starknet/mod.rs`).
fn syscall(
    ctx: &Ctx<'_>,
    selector: &str,
    in_sizes: &[usize],
    out_sizes: &[usize],
) -> Invoked<Compiled> {
    let cells = ref_cells(ctx);
    let bad = || {
        InvocationError::InvalidArgument("a system call takes gas, system and its inputs".into())
    };
    let [g_cells, s_cells, ins @ ..] = cells.as_slice() else { return Err(bad()) };
    let ([g0], [s0]) = (g_cells.as_slice(), s_cells.as_slice()) else { return Err(bad()) };
    if ins.iter().map(Vec::len).collect::<Vec<_>>() != in_sizes {
        return Err(bad());
    }
    let target = non_fallthrough_target(ctx)?;
    let total_input: usize = in_sizes.iter().sum::<usize>() + 2;
    let success_size: usize = out_sizes.iter().sum();
    let failure_size = 2;
    let max_output = success_size.max(failure_size);
    let mut b = CasmBuilder::default();
    let gas = input_deref(&mut b, g0)?;
    let slack = i64::try_from(total_input + max_output + 2).unwrap_or(i64::MAX);
    let system = input_buffer(&mut b, slack, s0)?;
    let original = b.duplicate_var(system)?;
    let selector_value =
        selector.bytes().fold(BigInt::zero(), |acc, ch| acc * 256 + BigInt::from(ch));
    let selector_imm = b.constant(selector_value);
    let sel = b.assert_eq_store_to(selector_imm)?;
    b.buffer_write_and_inc(system, sel)?;
    b.buffer_write_and_inc(system, gas)?;
    for cell in ins.iter().flatten() {
        let v = input_deref(&mut b, cell)?;
        b.buffer_write_and_inc(system, v)?;
    }
    b.hint("SystemCall", &[("system", original)], &[])?;
    let updated_gas = b.get_ref_and_inc(system)?;
    let flag_ref = b.get_ref_and_inc(system)?;
    let failure_flag = b.assert_eq_store_to(flag_ref)?;
    let mut responses = Vec::with_capacity(max_output);
    let (mut success_final, mut failure_final) = (None, None);
    for i in 0..max_output {
        if i == success_size {
            success_final = Some(b.duplicate_var(system)?);
        }
        if i == failure_size {
            failure_final = Some(b.duplicate_var(system)?);
        }
        responses.push(b.get_ref_and_inc(system)?);
    }
    let success_final = success_final.unwrap_or(system);
    let failure_final = failure_final.unwrap_or(system);
    b.jump_nz(failure_flag, "Failure")?;
    let mut ok = vec![vec![updated_gas], vec![success_final]];
    let mut rest = responses.as_slice();
    for &n in out_sizes {
        ok.push(rest[..n].to_vec());
        rest = &rest[n..];
    }
    build_from_casm(
        ctx,
        b,
        vec![
            ("Fallthrough", ok, None),
            (
                "Failure",
                vec![vec![updated_gas], vec![failure_final], responses[..2].to_vec()],
                Some(target),
            ),
        ],
    )
}

/// Upstream `build_u128_byte_reverse` (`int/unsigned128.rs`).
fn u128_byte_reverse(ctx: &Ctx<'_>) -> Invoked<Compiled> {
    let cells = singles(ctx, 2)?;
    let mut b = CasmBuilder::default();
    let input = input_deref(&mut b, &cells[1])?;
    let bw = input_buffer(&mut b, 20, &cells[0])?;
    let masks: [u128; 4] = [
        0x00ff_00ff_00ff_00ff_00ff_00ff_00ff_00ff,
        0x00ff_ff00_00ff_ff00_00ff_ff00_00ff_ff00,
        0x00ff_ffff_ff00_0000_00ff_ffff_ff00_0000,
        0x00ff_ffff_ffff_ffff_ff00_0000_0000_0000,
    ];
    let mut temp = input;
    let mut shift = BigInt::one() << 16_u32;
    for mask_imm in masks {
        b.buffer_write_and_inc(bw, temp)?;
        let mask_c = b.constant(mask_imm);
        let shift_c = b.constant(&shift - 1);
        let mask = b.assert_eq_store_to(mask_c)?;
        b.buffer_write_and_inc(bw, mask)?;
        let and_ref = b.get_ref_and_inc(bw)?;
        let and_v = b.assert_eq_store_to(and_ref)?;
        b.get_ref_and_inc(bw)?;
        b.get_ref_and_inc(bw)?;
        let shifted = temp_op(&mut b, Mul, and_v, shift_c)?;
        temp = temp_op(&mut b, Add, temp, shifted)?;
        shift = &shift * &shift;
    }
    let inverse = b.constant(
        -BigInt::parse_bytes(b"800000000000011000000000000000000", 16).unwrap_or_default(),
    );
    let result = b.bin_op(Mul, temp, inverse)?;
    build_from_casm(ctx, b, vec![("Fallthrough", vec![vec![bw], vec![result]], None)])
}

/// Upstream `compute_ec_equation`: `lhs = y^2`, `rhs = x^3 + x + beta`.
fn ec_equation(
    b: &mut CasmBuilder,
    x: Var,
    y: Var,
    aux: (Var, Var, Var),
    lhs: Var,
    rhs: Var,
) -> Built<()> {
    b.assert_bin_op(lhs, Mul, y, y)?;
    ec_rhs(b, x, aux, rhs)
}

fn ec_rhs(b: &mut CasmBuilder, x: Var, aux: (Var, Var, Var), rhs: Var) -> Built<()> {
    let (x2, x3, alpha_x_plus_beta) = aux;
    let beta = b.constant(ec_beta());
    b.assert_bin_op(x2, Mul, x, x)?;
    b.assert_bin_op(x3, Mul, x2, x)?;
    b.assert_bin_op(alpha_x_plus_beta, Add, x, beta)?;
    b.assert_bin_op(rhs, Add, x3, alpha_x_plus_beta)
}

/// Upstream `add_ec_points_inner`.
fn ec_add_inner(
    b: &mut CasmBuilder,
    p0: (Var, Var),
    x1: Var,
    numerator: Var,
    denominator: Var,
) -> Built<(Var, Var)> {
    let (x0, y0) = p0;
    let slope = temp_op(b, Div, numerator, denominator)?;
    let slope2 = temp_op(b, Mul, slope, slope)?;
    let sum_x = temp_op(b, Add, x0, x1)?;
    let x_diff = b.tempvar();
    let slope_times_x_change = b.tempvar();
    let result_x = b.tempvar();
    let result_y = b.tempvar();
    b.assert_bin_op(result_x, Sub, slope2, sum_x)?;
    b.assert_bin_op(x_diff, Sub, x0, result_x)?;
    b.assert_bin_op(slope_times_x_change, Mul, slope, x_diff)?;
    b.assert_bin_op(result_y, Sub, slope_times_x_change, y0)?;
    Ok((result_x, result_y))
}

fn ec_unary(ctx: &Ctx<'_>) -> Invoked<Compiled> {
    let refs = ref_cells(ctx);
    let [p] = refs.as_slice() else { return internal("expected point") };
    let [a, c] = p.as_slice() else { return internal("expected point coordinates") };
    let mut b = CasmBuilder::default();
    let x = input_deref(&mut b, a)?;
    let y = input_deref(&mut b, c)?;
    if matches!(ctx.lf.kind, Kind::EcIsZero) {
        b.jump_nz(y, "Finite")?;
        build_from_casm(
            ctx,
            b,
            vec![
                ("Fallthrough", vec![], None),
                ("Finite", vec![vec![x, y]], Some(non_fallthrough_target(ctx)?)),
            ],
        )
    } else {
        let minus_one = b.constant(-1);
        let neg = b.bin_op(Mul, y, minus_one)?;
        build_from_casm(ctx, b, vec![("Fallthrough", vec![vec![x, neg]], None)])
    }
}

fn ec_from_x(ctx: &Ctx<'_>) -> Invoked<Compiled> {
    let inputs = singles(ctx, 2)?;
    let mut b = CasmBuilder::default();
    let rc = input_buffer(&mut b, 2, &inputs[0])?;
    let x = input_deref(&mut b, &inputs[1])?;
    let rhs = b.tempvar();
    let aux = (b.tempvar(), b.tempvar(), b.tempvar());
    ec_rhs(&mut b, x, aux, rhs)?;
    let y = b.tempvar();
    b.hint("FieldSqrt", &[("val", rhs)], &[("sqrt", y)])?;
    let square = temp_op(&mut b, Mul, y, y)?;
    let diff = temp_op(&mut b, Sub, square, rhs)?;
    b.jump_nz(diff, "NonResidue")?;
    b.jump("CanonicalRoot")?;
    b.label("NonResidue")?;
    let three = b.constant(3);
    b.assert_bin_op(square, Mul, rhs, three)?;
    b.jump("NoPoint")?;
    b.label("CanonicalRoot")?;
    let check = (b.tempvar(), b.tempvar(), b.tempvar(), b.tempvar());
    validate_under_limit1(&mut b, &((prime() + 1) / 2), y, rc, check)?;
    build_from_casm(
        ctx,
        b,
        vec![
            ("Fallthrough", vec![vec![rc], vec![x, y]], None),
            ("NoPoint", vec![vec![rc]], Some(non_fallthrough_target(ctx)?)),
        ],
    )
}

fn ec_add(ctx: &Ctx<'_>) -> Invoked<Compiled> {
    let refs = ref_cells(ctx);
    let [state, point] = refs.as_slice() else { return internal("ec_state_add arguments") };
    let ([u, v, w], [x, y]) = (state.as_slice(), point.as_slice()) else {
        return internal("ec_state_add sizes");
    };
    let mut b = CasmBuilder::default();
    let px = input_deref(&mut b, x)?;
    let py = input_deref(&mut b, y)?;
    let sx = input_deref(&mut b, u)?;
    let sy = input_deref(&mut b, v)?;
    let random = input_deref(&mut b, w)?;
    let dx = temp_op(&mut b, Sub, px, sx)?;
    b.jump_nz(dx, "Different")?;
    b.fail()?;
    b.label("Different")?;
    let dy = temp_op(&mut b, Sub, py, sy)?;
    let (rx, ry) = ec_add_inner(&mut b, (px, py), sx, dy, dx)?;
    build_from_casm(ctx, b, vec![("Fallthrough", vec![vec![rx, ry, random]], None)])
}

fn ec_try_new(ctx: &Ctx<'_>) -> Invoked<Compiled> {
    let cells = singles(ctx, 2)?;
    let target = non_fallthrough_target(ctx)?;
    let mut b = CasmBuilder::default();
    let x = input_deref(&mut b, &cells[0])?;
    let y = input_deref(&mut b, &cells[1])?;
    let y2 = b.tempvar();
    let expected_y2 = b.tempvar();
    let aux0 = b.tempvar();
    let aux1 = b.tempvar();
    let aux2 = b.tempvar();
    ec_equation(&mut b, x, y, (aux0, aux1, aux2), y2, expected_y2)?;
    let diff = temp_op(&mut b, Sub, y2, expected_y2)?;
    b.jump_nz(diff, "NotOnCurve")?;
    build_from_casm(
        ctx,
        b,
        vec![("Fallthrough", vec![vec![x, y]], None), ("NotOnCurve", vec![], Some(target))],
    )
}

fn ec_unwrap(ctx: &Ctx<'_>) -> Invoked<Compiled> {
    let cells = ref_cells(ctx);
    let [point] = cells.as_slice() else {
        return Err(InvocationError::InvalidArgument("ec_point_unwrap takes a point".into()));
    };
    let [x0, y0] = point.as_slice() else {
        return Err(InvocationError::InvalidArgument("ec_point_unwrap takes a point".into()));
    };
    let mut b = CasmBuilder::default();
    let x = input_deref(&mut b, x0)?;
    let y = input_deref(&mut b, y0)?;
    build_from_casm(ctx, b, vec![("Fallthrough", vec![vec![x], vec![y]], None)])
}

fn ec_state_init(ctx: &Ctx<'_>) -> Invoked<Compiled> {
    let mut b = CasmBuilder::default();
    let y2 = b.tempvar();
    let aux0 = b.tempvar();
    let aux1 = b.tempvar();
    let aux2 = b.tempvar();
    let random_x = b.tempvar();
    let random_y = b.tempvar();
    let random_ptr = b.tempvar();
    b.hint("RandomEcPoint", &[], &[("x", random_x), ("y", random_y)])?;
    let size = b.constant(2);
    b.hint("AllocConstantSize", &[("size", size)], &[("dst", random_ptr)])?;
    let at0 = b.double_deref(random_ptr, 0)?;
    b.assert_eq(random_x, at0)?;
    let at1 = b.double_deref(random_ptr, 1)?;
    b.assert_eq(random_y, at1)?;
    ec_equation(&mut b, random_x, random_y, (aux0, aux1, aux2), y2, y2)?;
    build_from_casm(ctx, b, vec![("Fallthrough", vec![vec![random_x, random_y, random_ptr]], None)])
}

fn ec_state_add_mul(ctx: &Ctx<'_>) -> Invoked<Compiled> {
    let cells = ref_cells(ctx);
    let bad = || {
        InvocationError::InvalidArgument(
            "ec_state_add_mul takes a builtin, a state, a scalar and a point".into(),
        )
    };
    let [ec_c, st_c, m_c, p_c] = cells.as_slice() else { return Err(bad()) };
    let ([ec0], [sx0, sy0, ptr0], [m0], [px0, py0]) =
        (ec_c.as_slice(), st_c.as_slice(), m_c.as_slice(), p_c.as_slice())
    else {
        return Err(bad());
    };
    let mut b = CasmBuilder::default();
    let ec = input_buffer(&mut b, 6, ec0)?;
    let sx = input_deref(&mut b, sx0)?;
    let sy = input_deref(&mut b, sy0)?;
    let random_ptr = input_deref(&mut b, ptr0)?;
    let px = input_deref(&mut b, px0)?;
    let py = input_deref(&mut b, py0)?;
    let m = input_deref(&mut b, m0)?;
    for v in [sx, sy, px, py, m] {
        b.buffer_write_and_inc(ec, v)?;
    }
    let result_x = b.get_ref_and_inc(ec)?;
    let result_y = b.get_ref_and_inc(ec)?;
    build_from_casm(
        ctx,
        b,
        vec![("Fallthrough", vec![vec![ec], vec![result_x, result_y, random_ptr]], None)],
    )
}

fn ec_state_finalize(ctx: &Ctx<'_>) -> Invoked<Compiled> {
    let cells = ref_cells(ctx);
    let bad = || InvocationError::InvalidArgument("ec_state_try_finalize_nz takes a state".into());
    let [state] = cells.as_slice() else { return Err(bad()) };
    let [x0, y0, ptr0] = state.as_slice() else { return Err(bad()) };
    let target = non_fallthrough_target(ctx)?;
    let mut b = CasmBuilder::default();
    let x = input_deref(&mut b, x0)?;
    let y = input_deref(&mut b, y0)?;
    let random_ptr = input_deref(&mut b, ptr0)?;
    let rx = b.double_deref(random_ptr, 0)?;
    let random_x = b.assert_eq_store_to(rx)?;
    let ry = b.double_deref(random_ptr, 1)?;
    let random_y = b.assert_eq_store_to(ry)?;
    let denominator = temp_op(&mut b, Sub, x, random_x)?;
    b.jump_nz(denominator, "NotSameX")?;
    b.assert_eq(y, random_y)?;
    b.jump("SumIsInfinity")?;
    b.label("NotSameX")?;
    let numerator = temp_op(&mut b, Add, y, random_y)?;
    let (result_x, result_y) = ec_add_inner(&mut b, (x, y), random_x, numerator, denominator)?;
    build_from_casm(
        ctx,
        b,
        vec![
            ("Fallthrough", vec![vec![result_x, result_y]], None),
            ("SumIsInfinity", vec![], Some(target)),
        ],
    )
}

/// Upstream `build_array_snapshot_multi_pop_front` (`array.rs`).
fn array_multi_pop(ctx: &Ctx<'_>, popped: usize, back: bool) -> Invoked<Compiled> {
    let cells = ref_cells(ctx);
    let bad = || {
        InvocationError::InvalidArgument(
            "array_snapshot_multi_pop_front takes a range check and an array".into(),
        )
    };
    let [rc_c, arr] = cells.as_slice() else { return Err(bad()) };
    let ([rc0], [s0, e0]) = (rc_c.as_slice(), arr.as_slice()) else { return Err(bad()) };
    let target = non_fallthrough_target(ctx)?;
    let mut b = CasmBuilder::default();
    let rc = input_buffer(&mut b, 1, rc0)?;
    let start = input_deref(&mut b, s0)?;
    let end = input_deref(&mut b, e0)?;
    let popped_minus1 = b.constant(popped - 1);
    let popped_c = b.constant(popped);
    let start_popped = b.bin_op(Add, start, popped_c)?;
    let has_enough = b.tempvar();
    b.hint(
        "TestLessThanOrEqualAddress",
        &[("lhs", start_popped), ("rhs", end)],
        &[("dst", has_enough)],
    )?;
    b.jump_nz(has_enough, "HasEnoughElements")?;
    let minus_size = temp_op(&mut b, Sub, start, end)?;
    let rc_value = temp_op(&mut b, Add, minus_size, popped_minus1)?;
    b.buffer_write_and_inc(rc, rc_value)?;
    b.jump("Failure")?;
    b.label("HasEnoughElements")?;
    let popped_size = b.constant(popped);
    let rc_v = b.tempvar();
    let (left, right, item) = if back {
        let last = temp_op(&mut b, Sub, end, popped_size)?;
        (start, last, last)
    } else {
        (temp_op(&mut b, Add, start, popped_size)?, end, start)
    };
    b.assert_bin_op(rc_v, Sub, right, left)?;
    b.buffer_write_and_inc(rc, rc_v)?;
    build_from_casm(
        ctx,
        b,
        vec![
            ("Fallthrough", vec![vec![rc], vec![left, right], vec![item]], None),
            ("Failure", vec![vec![rc], vec![start, end]], Some(target)),
        ],
    )
}

// The split only enforces reconstruction. The four linear tokens must
// each be consumed by a pair of complementary range checks.
fn split_u32(ctx: &Ctx<'_>) -> Invoked<Compiled> {
    let cells = singles(ctx, 1)?;
    let mut b = CasmBuilder::default();
    let input = input_deref(&mut b, &cells[0])?;
    let radix = b.constant(BigInt::one() << 32);
    let products: [Var; 3] = std::array::from_fn(|_| b.tempvar());
    let q1 = b.tempvar();
    let q2 = b.tempvar();
    let limbs: [Var; 4] = std::array::from_fn(|_| b.tempvar());
    let chain = [input, q1, q2, limbs[3]];
    for (pair, &limb) in chain.windows(2).zip(&limbs) {
        b.hint(
            "DivMod",
            &[("lhs", pair[0]), ("rhs", radix)],
            &[("quotient", pair[1]), ("remainder", limb)],
        )?;
    }
    b.add_ap(3)?;
    for (i, &product) in products.iter().enumerate() {
        b.assert_bin_op(product, Mul, chain[i + 1], radix)?;
        b.assert_bin_op(chain[i], Add, product, limbs[i])?;
    }
    build_from_casm(
        ctx,
        b,
        vec![("Fallthrough", limbs.into_iter().map(|v| vec![v]).collect(), None)],
    )
}

fn verify_u32(ctx: &Ctx<'_>) -> Invoked<Compiled> {
    let cells = singles(ctx, 2)?;
    let mut b = CasmBuilder::default();
    let rc = input_buffer(&mut b, 2, &cells[0])?;
    let x = input_deref(&mut b, &cells[1])?;
    b.buffer_write_and_inc(rc, x)?;
    let offset = b.constant(u128_bound() - (BigInt::one() << 32));
    let hi = b.maybe_tempvar_bin_op(Add, x, offset)?;
    b.buffer_write_and_inc(rc, hi)?;
    build_from_casm(ctx, b, vec![("Fallthrough", vec![vec![rc]], None)])
}

fn into_box(ctx: &Ctx<'_>) -> Invoked<Compiled> {
    let [value] = ctx.refs else {
        return Err(InvocationError::InvalidArgument("expected one value to box".into()));
    };
    let mut b = CasmBuilder::default();
    let address = b.tempvar();
    if value.cells.is_empty() {
        let one = b.constant(BigInt::one());
        b.assert_eq(address, one)?;
    } else {
        let width = b.constant(BigInt::from(value.cells.len()));
        b.hint("AllocConstantSize", &[("size", width)], &[("dst", address)])?;
        for (index, cell) in value.cells.iter().enumerate() {
            let off = i16::try_from(index)
                .map_err(|_| InvocationError::InvalidArgument("box too wide".into()))?;
            let src = input_deref(&mut b, cell)?;
            let slot = b.double_deref(address, off)?;
            b.assert_eq(src, slot)?;
        }
    }
    build_from_casm(ctx, b, vec![("Fallthrough", vec![vec![address]], None)])
}

// A call to the final ret leaves the caller's fp in [ap-2]. No heap
// allocation is needed if the entire value lives at consecutive fp offsets.
fn local_box(ctx: &Ctx<'_>) -> Invoked<Compiled> {
    let bad =
        || InvocationError::InvalidArgument("local_into_box requires consecutive FP cells".into());
    let [value] = ctx.refs else { return Err(bad()) };
    let first = match value.cells.first() {
        None => 0,
        Some(CellExpr::Deref(CellRef { register: Register::Fp, offset })) => *offset,
        _ => return Err(bad()),
    };
    for (index, cell) in value.cells.iter().enumerate() {
        let off = i16::try_from(i64::from(first) + i64::try_from(index).map_err(|_| bad())?)
            .map_err(|_| bad())?;
        if cell.to_deref() != Some(CellRef::fp(off)) {
            return Err(bad());
        }
    }
    let ptr = crate::expression::add_with_const(CellRef::ap(-2), &BigInt::from(first));
    let call = CasmInstr::new(
        Body::Call { relative: true, target: DerefOrImm::Imm(BigInt::zero()) },
        false,
    );
    build(
        ctx,
        vec![call],
        vec![Reloc { instruction: 0, target: RelocTarget::EndOfProgram }],
        vec![vec![vec![ptr]]],
    )
}

fn span_from_tuple(ctx: &Ctx<'_>, t: TypeId) -> Invoked<Compiled> {
    let cells = singles(ctx, 1)?;
    let mut b = CasmBuilder::default();
    let start = input_deref(&mut b, &cells[0])?;
    let width = b.constant(BigInt::from(sized(ctx, t)?));
    let end = b.bin_op(Add, start, width)?;
    build_from_casm(ctx, b, vec![("Fallthrough", vec![vec![start, end]], None)])
}

fn span_arg(ctx: &Ctx<'_>, b: &mut CasmBuilder) -> Invoked<(Var, Var)> {
    if let [arg] = ctx.refs
        && let [start, end] = arg.cells.as_slice()
    {
        return Ok((input_deref(b, start)?, input_deref(b, end)?));
    }
    Err(InvocationError::InvalidArgument("expected one span".into()))
}

fn tuple_from_span(ctx: &Ctx<'_>, t: TypeId) -> Invoked<Compiled> {
    let mut b = CasmBuilder::default();
    let (start, end) = span_arg(ctx, &mut b)?;
    let width = b.constant(BigInt::from(sized(ctx, t)?));
    let size = b.tempvar();
    b.assert_bin_op(size, Sub, end, start)?;
    let difference = b.tempvar();
    b.assert_bin_op(difference, Sub, size, width)?;
    b.jump_nz(difference, "WrongSize")?;
    build_from_casm(
        ctx,
        b,
        vec![
            ("Fallthrough", vec![vec![start]], None),
            ("WrongSize", vec![], Some(non_fallthrough_target(ctx)?)),
        ],
    )
}

fn cheatcode(ctx: &Ctx<'_>, selector: &BigInt) -> Invoked<Compiled> {
    let mut b = CasmBuilder::default();
    let (start, end) = span_arg(ctx, &mut b)?;
    let tag = b.constant(selector.clone());
    let x = b.tempvar();
    let y = b.tempvar();
    b.hint(
        "Cheatcode",
        &[("selector", tag), ("input_start", start), ("input_end", end)],
        &[("output_start", x), ("output_end", y)],
    )?;
    b.add_ap(2)?;
    build_from_casm(ctx, b, vec![("Fallthrough", vec![vec![x, y]], None)])
}

// Each product contributes a high and low limb, in that order in the
// deferred U128MulGuarantee. The low slot can be an existing input.
fn inverse_product(b: &mut CasmBuilder, x: Var, y: Var, known: Option<Var>) -> Built<[Var; 4]> {
    let lo = known.unwrap_or_else(|| b.tempvar());
    let hi = b.tempvar();
    b.hint("WideMul128", &[("lhs", x), ("rhs", y)], &[("high", hi), ("low", lo)])?;
    Ok([x, y, hi, lo])
}

// Middle columns of n*k + 1 - b*r. The signed carry is tightly bounded by
// three 128-bit contributions of each sign. Two range checks enforce i16.
fn carry_column(
    b: &mut CasmBuilder,
    rc: Var,
    radix: Var,
    carry: Var,
    plus: [Var; 3],
    minus: [Var; 3],
) -> Built<Var> {
    let mut sum = temp_op(b, Add, plus[0], carry)?;
    for &v in &plus[1..] {
        sum = temp_op(b, Add, sum, v)?;
    }
    for v in minus {
        sum = temp_op(b, Sub, sum, v)?;
    }
    let next = temp_op(b, Div, sum, radix)?;
    let low = b.constant(i16::MIN);
    let high = b.constant(u128_bound() - 32768);
    for (op, constant) in [(Sub, low), (Add, high)] {
        let shifted = temp_op(b, op, next, constant)?;
        b.buffer_write_and_inc(rc, shifted)?;
    }
    Ok(next)
}

// Cairo 2.19.6 invocations/int/unsigned256.rs. The hint supplies either
// r, k or a nontrivial common factor g and the two cofactors s, t.
#[allow(clippy::too_many_lines)]
fn u256_inverse(ctx: &Ctx<'_>) -> Invoked<Compiled> {
    let invalid = || InvocationError::InvalidArgument("expected RC, u256, NonZero<u256>".into());
    let [range, base, modulus] = ctx.refs else { return Err(invalid()) };
    let ([ptr], [xl, xh], [ml, mh]) =
        (range.cells.as_slice(), base.cells.as_slice(), modulus.cells.as_slice())
    else {
        return Err(invalid());
    };
    let mut b = CasmBuilder::default();
    let rc = input_buffer(&mut b, 6, ptr)?;
    let x0 = input_deref(&mut b, xl)?;
    let x1 = input_deref(&mut b, xh)?;
    let n0 = input_deref(&mut b, ml)?;
    let n1 = input_deref(&mut b, mh)?;
    let one = b.constant(1);
    let zero = b.constant(0);
    let radix = b.constant(u128_bound());
    let [g0, g1, r0, r1, k0, k1] = std::array::from_fn(|_| b.tempvar());
    b.hint(
        "U256InvModN",
        &[("b0", x0), ("b1", x1), ("n0", n0), ("n1", n1)],
        &[
            ("g0_or_no_inv", g0),
            ("g1_option", g1),
            ("s_or_r0", r0),
            ("s_or_r1", r1),
            ("t_or_k0", k0),
            ("t_or_k1", k1),
        ],
    )?;
    b.jump_nz(g0, "Factor")?;
    for limb in [r0, r1, k0, k1] {
        b.buffer_write_and_inc(rc, limb)?;
    }
    // Compare most significant limbs first, requiring strict inequality.
    let high = temp_op(&mut b, Sub, n1, r1)?;
    b.add_ap(18)?;
    let low = b.tempvar();
    let strict = b.tempvar();
    b.jump_nz(high, "High")?;
    b.assert_bin_op(low, Sub, n0, r0)?;
    b.assert_bin_op(strict, Sub, low, one)?;
    b.buffer_write_and_inc(rc, strict)?;
    b.jump("Products")?;
    b.label("High")?;
    b.buffer_write_and_inc(rc, high)?;
    b.label("Products")?;
    let mut products = Vec::with_capacity(8);
    for (a, c) in [([r0, r1], [x0, x1]), ([n0, n1], [k0, k1])] {
        for l in a {
            for r in c {
                products.push(inverse_product(&mut b, l, r, None)?);
            }
        }
    }
    let [p, q, r, s, t, u, v, w] = products.as_slice() else {
        return internal("inverse product count");
    };
    let first = temp_op(&mut b, Add, t[3], one)?;
    let delta = temp_op(&mut b, Sub, first, p[3])?;
    let carry = temp_op(&mut b, Div, delta, radix)?;
    b.assert_bin_op(carry, Mul, carry, carry)?;
    let carry = carry_column(&mut b, rc, radix, carry, [t[2], u[3], v[3]], [p[2], q[3], r[3]])?;
    let carry = carry_column(&mut b, rc, radix, carry, [u[2], v[2], w[3]], [r[2], q[2], s[3]])?;
    b.assert_bin_op(s[2], Add, w[2], carry)?;
    b.jump("Done")?;

    b.label("Factor")?;
    for limb in [g0, g1, r0, r1, k0, k1] {
        b.buffer_write_and_inc(rc, limb)?;
    }
    let nonunit = b.tempvar();
    b.jump_nz(g1, "Cofactors")?;
    b.assert_bin_op(nonunit, Sub, g0, one)?;
    b.jump_nz(nonunit, "Cofactors")?;
    b.assert_eq(n1, zero)?;
    b.assert_eq(n0, one)?;
    b.label("Cofactors")?;
    let gs = inverse_product(&mut b, g0, r0, Some(x0))?;
    let gt = inverse_product(&mut b, g0, k0, Some(n0))?;
    let [sx, tx, small] = std::array::from_fn(|_| b.tempvar());
    let threshold = b.constant(BigInt::one() << 64);
    b.jump_nz(g1, "LargeFactor")?;
    for (g, a, c, label) in [(g0, r1, k1, "SmallLo"), (g1, r0, k0, "SmallHi")] {
        if g == g1 {
            b.label("LargeFactor")?;
        }
        b.assert_bin_op(sx, Mul, a, g)?;
        b.assert_bin_op(tx, Mul, c, g)?;
        if g == g1 {
            b.assert_eq(r1, zero)?;
            b.assert_eq(k1, zero)?;
        }
        let test = b.tempvar();
        b.hint("TestLessThan", &[("lhs", g), ("rhs", threshold)], &[("dst", test)])?;
        b.jump_nz(test, label)?;
        b.assert_bin_op(small, Add, a, c)?;
        b.jump("Bound")?;
        b.label(label)?;
        b.assert_eq(small, g)?;
        if g == g0 {
            b.jump("Bound")?;
        }
    }
    b.label("Bound")?;
    let shift = b.constant(u128_bound() - (BigInt::one() << 65));
    let shifted = temp_op(&mut b, Add, small, shift)?;
    b.buffer_write_and_inc(rc, shifted)?;
    b.assert_bin_op(x1, Add, sx, gs[2])?;
    b.assert_bin_op(n1, Add, tx, gt[2])?;
    b.jump("Failure")?;
    b.label("Done")?;
    let mut success = vec![vec![rc], vec![r0, r1]];
    success.extend(products.into_iter().map(Vec::from));
    build_from_casm(
        ctx,
        b,
        vec![
            ("Fallthrough", success, None),
            (
                "Failure",
                vec![vec![rc], gs.to_vec(), gt.to_vec()],
                Some(non_fallthrough_target(ctx)?),
            ),
        ],
    )
}
