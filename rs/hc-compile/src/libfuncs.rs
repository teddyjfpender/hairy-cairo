//! Lowers one invocation of a described libfunc: outputs that reuse the arguments' cells, a code
//! template run through the CASM builder, or one of the algorithms below. The templates are in
//! `libfuncs/operations.sierra-ops`.
//!
//! The algorithms follow `cairo-lang-sierra-to-casm-2.22.0/src/invocations/` (cited, not copied).

// Variable names follow the upstream bodies (`a`, `b`, `q`, `r`, ...) so the two read side by side.
#![allow(clippy::many_single_char_names)]
use hc_casm::{Body, CasmInstr, CellRef, DerefOrImm, Hint, Operation, Register, ResOperand};
use hc_sierra::{BranchTarget, TypeId};
use num_bigint::BigInt;

use num_traits::{One, Zero};

use crate::builder::{Built, CasmBuilder, Var};
use crate::describe::{Cell, Code, Input, Native, Step, Template};
use crate::expression::{CellExpr, CellOperator};
use crate::gas::{PRECOST_TOKENS, Token, token_offset};
use crate::invocation::{
    ApTracking, ApTrackingBase, Compiled, Ctx, Environment, FrameState, InvocationError, Invoked,
    Reloc, RelocTarget, build, build_from_casm, build_from_casm_pre, internal,
    non_fallthrough_target, references_on_stack, token_usage,
};
use crate::registry::{u128_bound, variant_selector};

use CellOperator::{Add, Div, Mul, Sub};

/// Compiles one invocation (upstream `compile_invocation`).
pub fn compile_invocation(ctx: &Ctx<'_>) -> Invoked<Compiled> {
    let native = match &ctx.lf.code {
        Code::Reuse(outputs) => return reuse(ctx, outputs),
        Code::Template(t) => return template(ctx, t),
        Code::Native(native) => native,
    };
    match native {
        Native::StoreTemp(size) => store_temp(ctx, *size),
        Native::StoreLocal => store_local(ctx),
        Native::AllocLocal(size) => alloc_local(ctx, *size),
        Native::FinalizeLocals => finalize_locals(ctx),
        Native::BranchAlign => branch_align(ctx),
        Native::Call(f, on_stack) => function_call(ctx, *f, *on_stack),
        Native::EnumMatch(sizes) => enum_match(ctx, sizes),
        Native::BoxedEnum(sizes) => boxed_enum(ctx, sizes),
        Native::EnumSearch { boxed, sizes, deltas } => enum_search(ctx, *boxed, sizes, deltas),
        Native::BoxedStruct(sizes) => boxed_fields(ctx, sizes),
        Native::Unbox(size) => unbox(ctx, *size),
        Native::LocalBox => local_box(ctx),
        Native::ConstBox(segment, ty) => const_as_box(ctx, *segment, *ty),
        Native::WithdrawGas(false) => withdraw_gas(ctx),
        Native::WithdrawGas(true) => withdraw_gas_all(ctx),
        Native::RedepositGas { query } => redeposit_gas(ctx, *query),
        Native::BuiltinCosts => get_builtin_costs(ctx),
        Native::DictSquash => crate::dict::dict_squash(ctx),
        Native::Blake(last) => blake(ctx, *last),
        Native::CircuitDescriptor { circuit, adds, muls, .. } => {
            descriptor(ctx, *circuit, *adds, *muls)
        }
    }
}

// Described libfuncs -----------------------------------------------------------------------------

fn reuse(ctx: &Ctx<'_>, outputs: &[Vec<Vec<Cell>>]) -> Invoked<Compiled> {
    let params = &ctx.lf.sig.params;
    let fits = |(r, t): (&crate::invocation::RefValue, &TypeId)| {
        ctx.reg.type_size(*t).is_none_or(|n| n == r.cells.len())
    };
    if ctx.refs.len() != params.len() || !ctx.refs.iter().zip(params).all(fits) {
        return Err(InvocationError::InvalidArgument(
            "arguments do not match the signature".into(),
        ));
    }
    let cell = |c: &Cell| match c {
        Cell::Arg(i, j) => ctx.refs.get(*i).and_then(|r| r.cells.get(*j)).cloned(),
        Cell::Imm(n) => Some(CellExpr::Imm(n.clone())),
    };
    let outputs = outputs
        .iter()
        .map(|branch| branch.iter().map(|cells| cells.iter().map(cell).collect()).collect())
        .collect::<Option<_>>()
        .ok_or_else(|| InvocationError::Internal("unknown output cell".into()))?;
    build(ctx, vec![], vec![], outputs)
}

/// Runs a template. Its variables are numbered in the order of their definition.
fn template(ctx: &Ctx<'_>, t: &Template) -> Invoked<Compiled> {
    let widths = |n: usize| t.inputs.get(n).map(Vec::len);
    if ctx.refs.len() != t.inputs.len()
        || ctx.refs.iter().enumerate().any(|(i, r)| widths(i) != Some(r.cells.len()))
    {
        return Err(InvocationError::InvalidArgument(
            "arguments do not match the signature".into(),
        ));
    }
    if ctx.inv.branches.len() != t.exits.len() {
        return internal("malformed invocation");
    }
    let mut b = CasmBuilder::default();
    let mut vars = Vec::with_capacity(t.steps.len() + 8);
    for (mode, cell) in t.inputs.iter().flatten().zip(ctx.refs.iter().flat_map(|r| &r.cells)) {
        vars.push(match mode {
            Input::Deref => input_deref(&mut b, cell)?,
            Input::DerefOrImm => input_deref_or_imm(&mut b, cell)?,
            Input::Buffer(slack) => input_buffer(&mut b, *slack, cell)?,
            Input::Raw => b.add_var(cell.clone()),
        });
    }
    run(&mut b, &mut vars, &t.steps)?;
    let mut exits = Vec::with_capacity(t.exits.len());
    for (i, ((label, outputs), branch)) in t.exits.iter().zip(&ctx.inv.branches).enumerate() {
        let target = match (branch.target, ctx.lf.sig.fallthrough == Some(i)) {
            (BranchTarget::Fallthrough, true) => None,
            (BranchTarget::Statement(s), false) => Some(s),
            _ => return internal("malformed invocation"),
        };
        let outputs = outputs.iter().map(|vs| vs.iter().map(|&v| vars[v]).collect()).collect();
        exits.push((*label, outputs, target));
    }
    build_from_casm(ctx, b, exits)
}

fn run(b: &mut CasmBuilder, vars: &mut Vec<Var>, steps: &[Step]) -> Built<()> {
    for step in steps {
        let defined = match step {
            Step::Temp => b.tempvar(),
            Step::Const(n) => b.constant(n.clone()),
            Step::Copy(v) => b.duplicate_var(vars[*v])?,
            Step::Defer(op, x, y) => b.bin_op(*op, vars[*x], vars[*y])?,
            Step::Load(p, k) => b.double_deref(vars[*p], *k)?,
            Step::TempUnlessCell(v) => b.maybe_tempvar(vars[*v])?,
            Step::Read(buffer) => b.get_ref_and_inc(vars[*buffer])?,
            _ => {
                effect(b, vars, step)?;
                continue;
            }
        };
        vars.push(defined);
    }
    Ok(())
}

/// What a template's code does on its own, whatever its price and `ap` changes say.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Trace {
    /// The line of the description that each instruction comes from.
    pub lines: Vec<usize>,
    /// The `ap` change of each branch.
    pub ap: Vec<usize>,
    /// The outputs of each branch that no step sets on the way there.
    pub unset: Vec<Vec<usize>>,
}

/// Builds a template over arguments in memory cells. An error has the line that it comes from.
pub fn trace(t: &Template) -> Result<Trace, (usize, String)> {
    let mut b = CasmBuilder::default();
    let mut vars = Vec::new();
    for (i, mode) in t.inputs.iter().flatten().enumerate() {
        let offset = i16::try_from(i).map_err(|e| (0, e.to_string()))?;
        let cell = CellExpr::Deref(CellRef::fp(-3 - offset));
        vars.push(match mode {
            Input::Buffer(_) => b.add_var(CellExpr::BinOp(
                Add,
                CellRef::fp(-3 - offset),
                DerefOrImm::Imm(BigInt::zero()),
            )),
            _ => b.add_var(cell),
        });
    }
    let mut lines = Vec::new();
    for (step, line) in t.steps.iter().zip(&t.lines) {
        run(&mut b, &mut vars, std::slice::from_ref(step)).map_err(|e| (*line, e.0))?;
        lines.resize(b.len(), *line);
    }
    let last = t.lines.last().copied().unwrap_or(0);
    let names: Vec<_> = t.exits.iter().map(|(name, _)| *name).collect();
    let built = b.build(&names).map_err(|e| (last, e.0))?;
    let ap = built.branches.iter().map(|b| b.state.ap_change).collect();
    let unset = built.branches.iter().zip(&t.exits).map(|(branch, (_, outputs))| {
        let set =
            |cells: &Vec<usize>| cells.iter().all(|v| branch.state.adjusted(vars[*v]).is_ok());
        (0..outputs.len()).filter(|i| !set(&outputs[*i])).collect()
    });
    Ok(Trace { lines, ap, unset: unset.collect() })
}

/// A step that defines nothing itself.
fn effect(b: &mut CasmBuilder, vars: &mut Vec<Var>, step: &Step) -> Built<()> {
    match step {
        Step::Equal(x, y) => b.assert_eq(vars[*x], vars[*y]),
        Step::Assert(x, op, y, z) => b.assert_bin_op(vars[*x], *op, vars[*y], vars[*z]),
        Step::QmEqual(x, y) => b.qm31_eq(vars[*x], vars[*y]),
        Step::Write(buffer, v) => b.buffer_write_and_inc(vars[*buffer], vars[*v]),
        Step::IfNonZero(v, label) => b.jump_nz(vars[*v], label),
        Step::Jump(label) => b.jump(label),
        Step::Label(label) => b.label(label),
        Step::Fail => b.fail(),
        Step::AdvanceAp(n) => b.add_ap(*n),
        Step::Hint(name, inputs, outputs) => {
            let named = |list: &[(&'static str, usize)]| {
                list.iter().map(|&(name, v)| (name, vars[v])).collect::<Vec<_>>()
            };
            b.hint(name, &named(inputs), &named(outputs))
        }
        Step::Pad(inside) => {
            let before = b.ap_change();
            run(b, vars, inside)?;
            if b.ap_change() == before {
                b.tempvar();
            }
            Ok(())
        }
        _ => Err(crate::builder::BuildError("not an effect".into())),
    }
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

// Enums and boxes ---------------------------------------------------------------------------------

fn enum_match(ctx: &Ctx<'_>, sizes: &[usize]) -> Invoked<Compiled> {
    let invalid = |why: &str| InvocationError::InvalidArgument(why.into());
    let [value] = ctx.refs else { return Err(invalid("enum_match takes one argument")) };
    let width = sizes.iter().max().copied().unwrap_or(0);
    let Some((selector, cells)) = value.cells.split_first().filter(|(_, c)| c.len() == width)
    else {
        return Err(invalid("enum size mismatch"));
    };
    let selector = selector.to_deref().ok_or_else(|| invalid("enum selector is not a deref"))?;
    let outputs = sizes.iter().map(|n| vec![cells[width - n..].to_vec()]).collect();
    enum_dispatch(ctx, selector, vec![], outputs)
}

// Sierra 1.10 replaces the computed jump with a checked selector tree.
// The leaf assertions constrain every hint-selected path. Arm zero falls
// through, so the higher-numbered half of each interval is emitted first.
fn enum_search(ctx: &Ctx<'_>, boxed: bool, sizes: &[usize], deltas: &[usize]) -> Invoked<Compiled> {
    use crate::expression::{add_with_const, cell_apply_known};
    let invalid = || InvocationError::InvalidArgument("enum_match_v2 argument or AP offset".into());
    let count = sizes.len();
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
        for (&size, &delta) in sizes.iter().zip(deltas) {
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
        for (&size, &delta) in sizes.iter().zip(deltas) {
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
            split.hints.push(Hint {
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

fn boxed_enum(ctx: &Ctx<'_>, sizes: &[usize]) -> Invoked<Compiled> {
    if sizes.is_empty() {
        return build(ctx, vec![], vec![], vec![]);
    }
    let fail = || InvocationError::InvalidArgument("boxed enum address".into());
    let (base, offset) = singles(ctx, 1)?[0].to_deref_with_offset().ok_or_else(fail)?;
    let offset = i16::try_from(offset).map_err(|_| fail())?;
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
    for &size in sizes {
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

fn boxed_fields(ctx: &Ctx<'_>, sizes: &[usize]) -> Invoked<Compiled> {
    let invalid = || InvocationError::InvalidArgument("boxed struct pointer".into());
    let (base, offset) = singles(ctx, 1)?[0].to_deref_with_offset().ok_or_else(invalid)?;
    let mut at = i16::try_from(offset).map_err(|_| invalid())?;
    let mut refs = Vec::with_capacity(sizes.len());
    for &size in sizes {
        refs.push(vec![crate::expression::add_with_const(base, &BigInt::from(at))]);
        let size = i16::try_from(size).map_err(|_| invalid())?;
        at = at.checked_add(size).ok_or_else(invalid)?;
    }
    build(ctx, vec![], vec![], vec![refs])
}

/// Upstream `build_unbox`.
fn unbox(ctx: &Ctx<'_>, size: usize) -> Invoked<Compiled> {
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

fn blake(ctx: &Ctx<'_>, last: bool) -> Invoked<Compiled> {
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

fn descriptor(ctx: &Ctx<'_>, t: TypeId, adds: usize, muls: usize) -> Invoked<Compiled> {
    let push = |v| CasmInstr::new(Body::AssertEq(CellRef::ap(0), v), true);
    let ptr = |off, k: usize| {
        push(ResOperand::BinOp(Operation::Add, CellRef::ap(off), DerefOrImm::Imm(k.into())))
    };
    let code = vec![
        CasmInstr::new(Body::Call { relative: true, target: DerefOrImm::Imm(0.into()) }, false),
        ptr(-1, 1),
        push(ResOperand::Imm(adds.into())),
        ptr(-2, 3 * adds),
        push(ResOperand::Imm(muls.into())),
    ];
    let reloc =
        (0..2).map(|instruction| Reloc { instruction, target: RelocTarget::Circuit(t) }).collect();
    let words = (-4..0).map(|i| CellExpr::Deref(CellRef::ap(i))).collect();
    build(ctx, code, reloc, vec![vec![words]])
}

// Memory and calls --------------------------------------------------------------------------------

fn store_temp(ctx: &Ctx<'_>, size: usize) -> Invoked<Compiled> {
    let [value] = ctx.refs else {
        return Err(InvocationError::InvalidArgument("store_temp takes one argument".into()));
    };
    let instrs = store_instructions(&vec![CellRef::ap(0); size], &value.cells)?;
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
                Body::AssertEq(dst, ResOperand::BinOp(Operation::Add, a, b))
            }
            CellExpr::BinOp(Mul, a, b) => {
                Body::AssertEq(dst, ResOperand::BinOp(Operation::Mul, a, b))
            }
            CellExpr::BinOp(Sub, a, b) => {
                Body::AssertEq(a, ResOperand::BinOp(Operation::Add, dst, b))
            }
            CellExpr::BinOp(Div, a, b) => {
                Body::AssertEq(a, ResOperand::BinOp(Operation::Mul, dst, b))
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
    let [dst, src] = ctx.refs else {
        return Err(InvocationError::InvalidArgument("store_local takes two arguments".into()));
    };
    let dsts = dst
        .cells
        .iter()
        .map(|c| {
            c.to_deref().ok_or_else(|| {
                InvocationError::InvalidArgument("store_local destination is not a deref".into())
            })
        })
        .collect::<Invoked<Vec<_>>>()?;
    let instrs = store_instructions(&dsts, &src.cells)?;
    build(ctx, instrs, vec![], vec![vec![dst.cells.clone()]])
}

/// Upstream `handle_alloc_local` and `build_alloc_local`.
fn alloc_local(ctx: &Ctx<'_>, size: usize) -> Invoked<Compiled> {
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
    let sizes = ret_types
        .iter()
        .map(|v| ctx.reg.type_size(v.ty).map_or_else(|| internal("unsized type"), Ok))
        .collect::<Invoked<Vec<usize>>>()?;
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
                        Operation::Add,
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
fn redeposit_gas(ctx: &Ctx<'_>, query: bool) -> Invoked<Compiled> {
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
