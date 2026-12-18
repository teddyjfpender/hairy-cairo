//! Arithmetic circuit code generation. Gates use three offsets per equation,
//! four cells per value and seven cells per modular builtin instance.
//! Byte layout follows 2.19.6, invocations/circuit.rs.
use super::{Add, Mul, Sub, input_buffer, input_deref, temp_op};
use crate::builder::{Built, CasmBuilder, Var};
use crate::expression::CellExpr;
use crate::invocation::{
    Compiled, Ctx, InvocationError, Invoked, Reloc, RelocTarget, build, build_from_casm,
    non_fallthrough_target,
};
use crate::registry::CircuitOp;
use hc_casm::{Body, CasmInstr, CellRef, DerefOrImm, Operation, ResOperand};
use hc_sierra::TypeId;

fn row<'a>(ctx: &'a Ctx<'_>, index: usize, width: usize) -> Invoked<&'a [CellExpr]> {
    ctx.refs
        .get(index)
        .map(|r| r.cells.as_slice())
        .filter(|r| r.len() == width)
        .ok_or_else(|| InvocationError::InvalidArgument("invalid circuit argument layout".into()))
}
fn scalar(ctx: &Ctx<'_>, b: &mut CasmBuilder, index: usize) -> Invoked<Var> {
    Ok(input_deref(b, &row(ctx, index, 1)?[0])?)
}
fn buffer(ctx: &Ctx<'_>, b: &mut CasmBuilder, index: usize, n: i64) -> Invoked<Var> {
    Ok(input_buffer(b, n, &row(ctx, index, 1)?[0])?)
}
fn operands<const N: usize>(ctx: &Ctx<'_>, b: &mut CasmBuilder, index: usize) -> Invoked<[Var; N]> {
    let xs = row(ctx, index, N)?.iter().map(|c| input_deref(b, c)).collect::<Built<Vec<_>>>()?;
    xs.try_into().map_err(|_| InvocationError::Internal("operand count".into()))
}
fn literal_add(b: &mut CasmBuilder, x: Var, k: usize) -> Built<Var> {
    let n = b.constant(k);
    b.bin_op(Add, x, n)
}
fn read(b: &mut CasmBuilder, ptr: Var, i: i16) -> Built<Var> {
    let cell = b.double_deref(ptr, i)?;
    b.assert_eq_store_to(cell)
}
fn constrain(b: &mut CasmBuilder, ptr: Var, words: &[Var]) -> Built<()> {
    for (offset, &word) in (0_i16..).zip(words) {
        let cell = b.double_deref(ptr, offset)?;
        b.assert_eq(word, cell)?;
    }
    Ok(())
}
fn finish(ctx: &Ctx<'_>, b: CasmBuilder, outputs: Vec<Vec<Var>>) -> Invoked<Compiled> {
    build_from_casm(ctx, b, vec![("Fallthrough", outputs, None)])
}
fn branch(
    ctx: &Ctx<'_>,
    b: CasmBuilder,
    ok: Vec<Vec<Var>>,
    other: Vec<Vec<Var>>,
) -> Invoked<Compiled> {
    build_from_casm(
        ctx,
        b,
        vec![("Fallthrough", ok, None), ("Other", other, Some(non_fallthrough_target(ctx)?))],
    )
}

pub(super) fn compile(ctx: &Ctx<'_>, op: &CircuitOp) -> Invoked<Compiled> {
    let mut b = CasmBuilder::default();
    match *op {
        CircuitOp::Modulus => {
            let limbs = operands::<4>(ctx, &mut b, 0)?;
            let one = b.constant(1);
            let diff = b.tempvar();
            for &x in limbs[1..].iter().rev() {
                b.jump_nz(x, "Valid")?;
            }
            b.jump_nz(limbs[0], "Nonzero")?;
            b.jump("Other")?;
            b.label("Nonzero")?;
            b.assert_bin_op(diff, Sub, limbs[0], one)?;
            b.jump_nz(diff, "Valid")?;
            b.jump("Other")?;
            b.label("Valid")?;
            branch(ctx, b, vec![limbs.into()], vec![])
        }
        CircuitOp::Init(end, cells) => {
            let rc = buffer(ctx, &mut b, 0, 1)?;
            let start = literal_add(&mut b, rc, 4)?;
            let limit = literal_add(&mut b, rc, end)?;
            let next = literal_add(&mut b, rc, cells)?;
            finish(ctx, b, vec![vec![next], vec![start, limit]])
        }
        CircuitOp::Input => {
            let bounds = row(ctx, 0, 2)?;
            let start = input_buffer(&mut b, 4, &bounds[0])?;
            let end = input_deref(&mut b, &bounds[1])?;
            for v in operands::<4>(ctx, &mut b, 1)? {
                b.buffer_write_and_inc(start, v)?;
            }
            let next = b.assert_eq_store_to(start)?;
            let remaining = temp_op(&mut b, Sub, end, next)?;
            b.jump_nz(remaining, "Other")?;
            branch(ctx, b, vec![vec![end]], vec![vec![next, end]])
        }
        CircuitOp::Descriptor(t, a, m, _) => descriptor(ctx, t, a, m),
        CircuitOp::Eval(end, adds, _) => evaluate(ctx, end, adds),
        CircuitOp::Failure => verify_failure(ctx),
        CircuitOp::Output(offset) => {
            let [base, modulus @ ..] = operands::<5>(ctx, &mut b, 0)?;
            let k = b.constant(offset);
            let ptr = temp_op(&mut b, Add, base, k)?;
            let out = (0..4).map(|i| read(&mut b, ptr, i)).collect::<Built<Vec<_>>>()?;
            let mut token = out.clone();
            token.extend(modulus);
            finish(ctx, b, vec![out, token])
        }
        CircuitOp::Verify => {
            let rc = buffer(ctx, &mut b, 0, 0)?;
            let v = scalar(ctx, &mut b, 1)?;
            b.buffer_write_and_inc(rc, v)?;
            finish(ctx, b, vec![vec![rc]])
        }
        CircuitOp::Compare(1) => {
            let [x, y] = operands::<2>(ctx, &mut b, 0)?;
            let diff = b.bin_op(Sub, y, x)?;
            finish(ctx, b, vec![vec![diff]])
        }
        CircuitOp::Compare(n) => {
            let cells = row(ctx, 0, 2 * n)?;
            let (lo, hi) = cells.split_at(n);
            let x = b.add_var(lo[n - 1].clone());
            let y = b.add_var(hi[n - 1].clone());
            let rest =
                lo[..n - 1].iter().chain(&hi[..n - 1]).map(|e| b.add_var(e.clone())).collect();
            let diff = temp_op(&mut b, Sub, y, x)?;
            b.jump_nz(diff, "Other")?;
            branch(ctx, b, vec![rest], vec![vec![diff]])
        }
        CircuitOp::CompareAll(n) => {
            let rc = buffer(ctx, &mut b, 0, 0)?;
            let cells = row(ctx, 1, 2 * n)?;
            let labels = ["Low", "Second", "Third", "High"];
            let diffs: Vec<_> = (0..n).map(|_| b.tempvar()).collect();
            for i in (0..n).rev() {
                let x = b.add_var(cells[i].clone());
                let y = b.add_var(cells[n + i].clone());
                b.assert_bin_op(diffs[i], Sub, y, x)?;
                b.jump_nz(diffs[i], labels[i])?;
            }
            b.fail()?;
            for i in (0..n).rev() {
                b.label(labels[i])?;
                b.buffer_write_and_inc(rc, diffs[i])?;
                if i > 0 {
                    b.jump("End")?;
                }
            }
            b.label("End")?;
            finish(ctx, b, vec![vec![rc]])
        }
    }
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

fn evaluate(ctx: &Ctx<'_>, end: usize, adds: usize) -> Invoked<Compiled> {
    let mut b = CasmBuilder::default();
    let add = buffer(ctx, &mut b, 0, 7)?;
    let mul = buffer(ctx, &mut b, 1, 7)?;
    let [ao, na, mo, nm] = operands::<4>(ctx, &mut b, 2)?;
    let tail = buffer(ctx, &mut b, 3, 4)?;
    let modulus = operands::<4>(ctx, &mut b, 4)?;
    let zero = scalar(ctx, &mut b, 5)?;
    let one = scalar(ctx, &mut b, 6)?;
    let shift = b.constant(end);
    let values = temp_op(&mut b, Sub, tail, shift)?;
    constrain(&mut b, values, &[one, zero, zero, zero])?;
    let [a, c, d, e] = modulus;
    if adds > 0 {
        constrain(&mut b, add, &[a, c, d, e, values, ao, na])?;
    }
    constrain(&mut b, mul, &[a, c, d, e, values, mo])?;
    b.hint(
        "EvalCircuit",
        &[
            ("n_add_mods", na),
            ("add_mod_builtin", add),
            ("n_mul_mods", nm),
            ("mul_mod_builtin", mul),
        ],
        &[],
    )?;
    let count = read(&mut b, mul, 6)?;
    let add_end = literal_add(&mut b, add, 7 * adds)?;
    let stride = b.constant(7);
    let used = temp_op(&mut b, Mul, count, stride)?;
    let mul_end = b.bin_op(Add, mul, used)?;
    let missing = temp_op(&mut b, Sub, nm, count)?;
    b.jump_nz(missing, "Other")?;
    let ok = vec![vec![add_end], vec![mul_end], vec![values, a, c, d, e]];
    let fail = vec![
        vec![add_end],
        vec![mul_end],
        vec![values, a, c, d, e, count],
        vec![mo, nm, count, values, a, c, d, e],
    ];
    branch(ctx, b, ok, fail)
}

// A failed inverse has a nonzero nullifier. Check the failing descriptor
// and bind the extra multiplication instance to this input and zero.
fn verify_failure(ctx: &Ctx<'_>) -> Invoked<Compiled> {
    let mut b = CasmBuilder::default();
    let rc = buffer(ctx, &mut b, 0, 6)?;
    let mul = buffer(ctx, &mut b, 1, 7)?;
    let [offsets, count, index, values, p0, p1, p2, p3] = operands::<8>(ctx, &mut b, 2)?;
    let zero = scalar(ctx, &mut b, 3)?;
    let one = scalar(ctx, &mut b, 4)?;
    let stride = b.constant(3);
    let delta = temp_op(&mut b, Mul, index, stride)?;
    let gate = temp_op(&mut b, Add, offsets, delta)?;
    let output = b.double_deref(gate, 2)?;
    b.assert_eq(zero, output)?;
    let input = read(&mut b, gate, 1)?;
    let nullifier = read(&mut b, gate, 0)?;
    let z = temp_op(&mut b, Sub, rc, values)?;
    for _ in 0..4 {
        b.buffer_write_and_inc(rc, zero)?;
    }
    let proof = b.tempvar();
    b.hint("AllocSegment", &[], &[("dst", proof)])?;
    constrain(&mut b, proof, &[nullifier, input, z])?;
    b.buffer_write_and_inc(rc, index)?;
    let rest = temp_op(&mut b, Sub, count, index)?;
    b.buffer_write_and_inc(rc, rest)?;
    constrain(&mut b, mul, &[p0, p1, p2, p3, values, proof, one])?;
    let ptr = temp_op(&mut b, Add, values, nullifier)?;
    let mut token = (0..4).map(|i| read(&mut b, ptr, i)).collect::<Built<Vec<_>>>()?;
    for &v in &token {
        b.jump_nz(v, "Nonzero")?;
    }
    b.contradict(one, zero)?;
    b.label("Nonzero")?;
    let next = literal_add(&mut b, mul, 7)?;
    token.extend([p0, p1, p2, p3]);
    finish(ctx, b, vec![vec![rc], vec![next], token])
}
