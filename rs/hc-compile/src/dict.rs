//! The `Felt252Dict` libfuncs: `felt252_dict_new`, `felt252_dict_entry_get`,
//! `felt252_dict_entry_finalize` and `felt252_dict_squash`.
//!
//! Follows `cairo-lang-sierra-to-casm-2.19.6/src/invocations/felt252_dict.rs` (cited, not copied)
//! statement for statement, as the Haskell reference does (`hs/hc-compile/src/HairyCairo/Compile/
//! Dict.hs`): the squash is upstream's three nested functions (`DestructDict`, `SquashDict`,
//! `SquashDictInner` with its loop and `validate_felt252_le`), built with `call`, `ret` and
//! `rescope` inside one libfunc body. Its hints are the dict manager's; no registry entry
//! certifies these statements.

// Names follow upstream's (`a`, `b`, `sq_end`/`s_end`, ...) so the two read side by side.
#![allow(clippy::many_single_char_names, clippy::similar_names)]
use crate::builder::{Built, CasmBuilder, Var};
use crate::expression::{CellExpr, CellOperator};
use crate::invocation::{
    Compiled, Ctx, InvocationError, Invoked, build, build_from_casm, internal,
};
use crate::libfuncs::{input_buffer, input_deref, singles};
use hc_casm::CellRef;

use CellOperator::{Add, Div, Mul, Sub};

/// Upstream `DICT_ACCESS_SIZE`.
const DICT_ACCESS_SIZE: i64 = 3;

/// `DICT_SQUASH_UNIQUE_KEY_COST.cost() - DICT_SQUASH_REPEATED_ACCESS_COST.cost()`.
const GAS_REFUND_PER_ACCESS: i64 = (46 * 100 + 6 * 70) - (9 * 100 + 70);

/// `tempvar x = value;`
fn tempvar_of(b: &mut CasmBuilder, value: Var) -> Built<Var> {
    let v = b.tempvar();
    b.assert_eq(v, value)?;
    Ok(v)
}

/// `tempvar x = a op b;`
fn temp_op(b: &mut CasmBuilder, x: Var, op: CellOperator, y: Var) -> Built<Var> {
    let e = b.bin_op(op, x, y)?;
    tempvar_of(b, e)
}

/// `localvar x = value;`
fn localvar_of(b: &mut CasmBuilder, value: Var) -> Built<Var> {
    let v = b.localvar();
    b.assert_eq(v, value)?;
    Ok(v)
}

/// `assert x = a op b;`
fn assert_op(b: &mut CasmBuilder, x: Var, y: Var, op: CellOperator, z: Var) -> Built<()> {
    let e = b.bin_op(op, y, z)?;
    b.assert_eq(x, e)
}

/// `assert x = p[k];`
fn assert_at(b: &mut CasmBuilder, x: Var, p: Var, k: i16) -> Built<()> {
    let e = b.double_deref(p, k)?;
    b.assert_eq(x, e)
}

/// `let (a, b, ...) = call L;`: the callee's results are the top `n` cells.
fn call_with(b: &mut CasmBuilder, label: &'static str, n: i16) -> Built<Vec<Var>> {
    b.call(label)?;
    Ok((0..n).map(|i| b.add_var(CellExpr::Deref(CellRef::ap(i - n)))).collect())
}

fn args<const N: usize>(ctx: &Ctx<'_>) -> Invoked<[CellExpr; N]> {
    singles(ctx, N)?.try_into().map_err(|_| InvocationError::Internal("argument count".into()))
}

/// Upstream `build_felt252_dict_new`.
pub fn dict_new(ctx: &Ctx<'_>) -> Invoked<Compiled> {
    let [ptr0] = args::<1>(ctx)?;
    let mut b = CasmBuilder::default();
    let ptr = input_buffer(&mut b, 2, &ptr0)?;
    b.hint("AllocFelt252Dict", &[("segment_arena_ptr", ptr)], &[])?;
    let e = b.double_deref(ptr, -3)?;
    let infos_start = tempvar_of(&mut b, e)?;
    let e = b.double_deref(ptr, -2)?;
    let n_segments = tempvar_of(&mut b, e)?;
    let e = b.double_deref(ptr, -1)?;
    let n_finalized = tempvar_of(&mut b, e)?;
    b.buffer_write_and_inc(ptr, infos_start)?;
    let imm1 = b.constant(1);
    let new_n_segments = temp_op(&mut b, n_segments, Add, imm1)?;
    b.buffer_write_and_inc(ptr, new_n_segments)?;
    b.buffer_write_and_inc(ptr, n_finalized)?;
    let imm3 = b.constant(3);
    let offset = temp_op(&mut b, n_segments, Mul, imm3)?;
    let new_dict_end_ptr = temp_op(&mut b, infos_start, Add, offset)?;
    let new_dict_end = b.double_deref(new_dict_end_ptr, 0)?;
    build_from_casm(ctx, b, vec![("Fallthrough", vec![vec![ptr], vec![new_dict_end]], None)])
}

/// Upstream `build_felt252_dict_entry_get`.
pub fn dict_entry_get(ctx: &Ctx<'_>) -> Invoked<Compiled> {
    let [ptr0, key0] = args::<2>(ctx)?;
    let mut b = CasmBuilder::default();
    let dict_ptr = input_buffer(&mut b, 2, &ptr0)?;
    let key = input_deref(&mut b, &key0)?;
    b.hint("Felt252DictEntryInit", &[("dict_ptr", dict_ptr), ("key", key)], &[])?;
    b.buffer_write_and_inc(dict_ptr, key)?;
    let prev_value = b.get_ref_and_inc(dict_ptr)?;
    b.get_ref_and_inc(dict_ptr)?;
    build_from_casm(ctx, b, vec![("Fallthrough", vec![vec![dict_ptr], vec![prev_value]], None)])
}

/// Upstream `build_felt252_dict_entry_finalize`.
pub fn dict_entry_finalize(ctx: &Ctx<'_>) -> Invoked<Compiled> {
    let [entry0, value0] = args::<2>(ctx)?;
    let mut b = CasmBuilder::default();
    let entry = input_buffer(&mut b, 0, &entry0)?;
    let value = input_deref(&mut b, &value0)?;
    b.hint("Felt252DictEntryUpdate", &[("dict_ptr", entry), ("value", value)], &[])?;
    assert_at(&mut b, value, entry, -1)?;
    build_from_casm(ctx, b, vec![("Fallthrough", vec![vec![entry]], None)])
}

/// Upstream `build_felt252_dict_squash`. Upstream builds the result with `builder.build`, not
/// `build_from_casm_builder`: the libfunc's ap change is unknown, so nothing is validated.
pub fn dict_squash(ctx: &Ctx<'_>) -> Invoked<Compiled> {
    let [rc0, gas0, arena0, end0] = args::<4>(ctx)?;
    let mut b = CasmBuilder::default();
    let outs = squash_body(&mut b, &rc0, &gas0, &arena0, &end0)?;
    let result = b.build(&["Fallthrough"])?;
    let [branch] = result.branches.as_slice() else {
        return internal("squash has one branch");
    };
    let refs = outs
        .iter()
        .map(|vs| vs.iter().map(|v| branch.state.adjusted(*v)).collect::<Built<Vec<_>>>())
        .collect::<Built<Vec<_>>>()?;
    build(ctx, result.instructions, vec![], vec![refs])
}

fn squash_body(
    b: &mut CasmBuilder,
    rc0: &CellExpr,
    gas0: &CellExpr,
    arena0: &CellExpr,
    end0: &CellExpr,
) -> Built<Vec<Vec<Var>>> {
    let arena_ptr = input_buffer(b, 2, arena0)?;
    let rc_ptr = input_buffer(b, 0, rc0)?;
    let gas_builtin = input_deref(b, gas0)?;
    let dict_end = input_buffer(b, 0, end0)?;
    let access_size = b.constant(DICT_ACCESS_SIZE);
    let info_size = b.constant(3);
    let one = b.constant(1);
    let refund = b.constant(GAS_REFUND_PER_ACCESS);
    let d_rc = tempvar_of(b, rc_ptr)?;
    let d_gas = tempvar_of(b, gas_builtin)?;
    let d_arena = tempvar_of(b, arena_ptr)?;
    let d_end = tempvar_of(b, dict_end)?;
    let finals = call_with(b, "DestructDict", 5)?;
    b.jump("DONE")?;
    // DestructDict.
    b.label("DestructDict")?;
    let dict_index = b.localvar();
    let accesses_len = b.localvar();
    b.hint("GetSegmentArenaIndex", &[("dict_end_ptr", d_end)], &[("dict_index", dict_index)])?;
    let e = b.double_deref(d_arena, -3)?;
    let infos = localvar_of(b, e)?;
    let e = b.double_deref(d_arena, -2)?;
    let n_dicts = localvar_of(b, e)?;
    let e = b.double_deref(d_arena, -1)?;
    let n_destructed = localvar_of(b, e)?;
    b.buffer_write_and_inc(d_rc, dict_index)?;
    let n_dicts_minus1 = temp_op(b, n_dicts, Sub, one)?;
    let n_dicts_minus1_minus_index = temp_op(b, n_dicts_minus1, Sub, dict_index)?;
    b.buffer_write_and_inc(d_rc, n_dicts_minus1_minus_index)?;
    let info_offset = temp_op(b, dict_index, Mul, info_size)?;
    let info_ptr = temp_op(b, infos, Add, info_offset)?;
    assert_at(b, n_destructed, info_ptr, 2)?;
    assert_at(b, d_end, info_ptr, 1)?;
    b.buffer_write_and_inc(d_arena, infos)?;
    b.buffer_write_and_inc(d_arena, n_dicts)?;
    let n_destructed_plus1 = temp_op(b, n_destructed, Add, one)?;
    b.buffer_write_and_inc(d_arena, n_destructed_plus1)?;
    let s_rc = tempvar_of(b, d_rc)?;
    let e = b.double_deref(info_ptr, 0)?;
    let s_start = tempvar_of(b, e)?;
    let s_end = tempvar_of(b, d_end)?;
    assert_op(b, accesses_len, d_end, Sub, s_start)?;
    let squashed = call_with(b, "SquashDict", 3)?;
    let [rc_after, sq_end, sq_start] = squashed.as_slice() else {
        return Err(crate::builder::BuildError("SquashDict returns three values".into()));
    };
    let (rc_after, sq_end, sq_start) = (*rc_after, *sq_end, *sq_start);
    let squashed_len = temp_op(b, sq_end, Sub, sq_start)?;
    let len_diff = temp_op(b, accesses_len, Sub, squashed_len)?;
    let n_refunded = temp_op(b, len_diff, Div, access_size)?;
    let gas_to_refund = temp_op(b, n_refunded, Mul, refund)?;
    tempvar_of(b, rc_after)?;
    temp_op(b, d_gas, Add, gas_to_refund)?;
    tempvar_of(b, d_arena)?;
    tempvar_of(b, sq_start)?;
    tempvar_of(b, sq_end)?;
    b.ret()?;
    b.reset_steps();
    let inner = squash_dict(b, access_size, one, s_rc, s_start, s_end)?;
    squash_dict_inner(b, inner)?;
    b.label("DONE")?;
    b.reset_steps();
    let [f_rc, f_gas, f_arena, f_start, f_end] = finals.as_slice() else {
        return Err(crate::builder::BuildError("DestructDict returns five values".into()));
    };
    Ok(vec![vec![*f_rc], vec![*f_gas], vec![*f_arena], vec![*f_start, *f_end]])
}

/// `SquashDictInner`'s arguments: range check, accesses start, accesses end minus one, key,
/// remaining accesses, squashed dict end, big keys.
#[derive(Clone, Copy)]
struct InnerArgs {
    rc: Var,
    start: Var,
    end_minus1: Var,
    key: Var,
    remaining: Var,
    squashed_end: Var,
    big_keys: Var,
}

/// Upstream `build_squash_dict`.
fn squash_dict(
    b: &mut CasmBuilder,
    access_size: Var,
    one: Var,
    arg_rc: Var,
    arg_start: Var,
    arg_end: Var,
) -> Built<InnerArgs> {
    b.label("SquashDict")?;
    let e = b.bin_op(Sub, arg_end, arg_start)?;
    let ptr_diff = localvar_of(b, e)?;
    let first_key = b.localvar();
    let big_keys = b.localvar();
    let squashed_start = b.localvar();
    b.add_ap(3)?;
    b.hint("AllocSegment", &[], &[("dst", squashed_start)])?;
    b.jump_nz(ptr_diff, "SquashDictNotEmpty")?;
    tempvar_of(b, arg_rc)?;
    tempvar_of(b, squashed_start)?;
    tempvar_of(b, squashed_start)?;
    b.ret()?;
    b.reset_steps();
    b.label("SquashDictNotEmpty")?;
    let n_accesses = temp_op(b, ptr_diff, Div, access_size)?;
    b.hint(
        "InitSquashData",
        &[("dict_accesses", arg_start), ("ptr_diff", ptr_diff), ("n_accesses", n_accesses)],
        &[("big_keys", big_keys), ("first_key", first_key)],
    )?;
    let temp_rc = b.duplicate_var(arg_rc)?;
    let inner_rc = b.tempvar();
    b.jump_nz(big_keys, "SquashDictIfBigKeys")?;
    b.buffer_write_and_inc(temp_rc, first_key)?;
    b.assert_eq(inner_rc, temp_rc)?;
    let scope =
        [inner_rc, arg_start, arg_end, squashed_start, one, first_key, n_accesses, big_keys]
            .map(|v| (v, v));
    b.rescope(&scope)?;
    b.jump("SquashDictEndIfBigKeys")?;
    b.label("SquashDictIfBigKeys")?;
    b.assert_eq(inner_rc, temp_rc)?;
    b.rescope(&scope)?;
    b.label("SquashDictEndIfBigKeys")?;
    let start = tempvar_of(b, arg_start)?;
    let end_minus1 = temp_op(b, arg_end, Sub, one)?;
    let key = tempvar_of(b, first_key)?;
    let remaining = tempvar_of(b, n_accesses)?;
    let squashed_end = tempvar_of(b, squashed_start)?;
    let big = tempvar_of(b, big_keys)?;
    call_with(b, "SquashDictInner", 2)?;
    tempvar_of(b, squashed_start)?;
    b.ret()?;
    b.reset_steps();
    Ok(InnerArgs { rc: inner_rc, start, end_minus1, key, remaining, squashed_end, big_keys: big })
}

/// Upstream `build_squash_dict_inner` with its loop, statement for statement.
#[allow(clippy::too_many_lines)]
fn squash_dict_inner(b: &mut CasmBuilder, a: InnerArgs) -> Built<()> {
    let InnerArgs { rc, start, end_minus1, key, remaining, squashed_end, big_keys } = a;
    b.label("SquashDictInner")?;
    let access_size = b.constant(DICT_ACCESS_SIZE);
    let zero = b.constant(0);
    let one = b.constant(1);
    let next_key = b.localvar();
    let new_remaining = b.localvar();
    let dict_diff = b.duplicate_var(squashed_end)?;
    b.hint("GetCurrentAccessIndex", &[("range_check_ptr", rc)], &[])?;
    let e = b.double_deref(rc, 0)?;
    let current_access_index = tempvar_of(b, e)?;
    let ptr_delta = temp_op(b, current_access_index, Mul, access_size)?;
    let first_value = b.tempvar();
    let should_skip_loop = b.tempvar();
    let prev_access_ptr = temp_op(b, start, Add, ptr_delta)?;
    let first_access = b.duplicate_var(prev_access_ptr)?;
    let e = b.double_deref(first_access, 2)?;
    let prev_value = tempvar_of(b, e)?;
    let prev_rc = temp_op(b, rc, Add, one)?;
    assert_at(b, key, first_access, 0)?;
    assert_at(b, key, dict_diff, 0)?;
    assert_at(b, first_value, first_access, 1)?;
    assert_at(b, first_value, dict_diff, 1)?;
    b.assert_eq(first_value, zero)?;
    b.hint("ShouldSkipSquashLoop", &[], &[("should_skip_loop", should_skip_loop)])?;
    b.rescope(
        &[
            start,
            prev_access_ptr,
            prev_value,
            prev_rc,
            should_skip_loop,
            one,
            access_size,
            key,
            end_minus1,
            rc,
            dict_diff,
            big_keys,
            remaining,
            squashed_end,
            next_key,
            new_remaining,
        ]
        .map(|v| (v, v)),
    )?;
    b.reset_steps();
    b.jump_nz(should_skip_loop, "SquashDictInnerSkipLoop")?;
    // The loop over the accesses of one key.
    let loop_access_size = b.constant(DICT_ACCESS_SIZE);
    let loop_one = b.constant(1);
    b.label("SquashDictInnerLoop")?;
    let index_delta_minus1 = b.tempvar();
    let index_delta = b.tempvar();
    let loop_ptr_delta = b.tempvar();
    let should_continue = b.tempvar();
    let access_ptr = b.tempvar();
    let value = b.tempvar();
    let loop_rc = b.tempvar();
    b.hint("GetCurrentAccessDelta", &[], &[("index_delta_minus1", index_delta_minus1)])?;
    assert_at(b, index_delta_minus1, prev_rc, 0)?;
    assert_op(b, index_delta, index_delta_minus1, Add, loop_one)?;
    assert_op(b, loop_ptr_delta, index_delta, Mul, loop_access_size)?;
    assert_op(b, access_ptr, prev_access_ptr, Add, loop_ptr_delta)?;
    assert_at(b, prev_value, access_ptr, 1)?;
    assert_at(b, value, access_ptr, 2)?;
    assert_at(b, key, access_ptr, 0)?;
    assert_op(b, loop_rc, prev_rc, Add, loop_one)?;
    b.hint("ShouldContinueSquashLoop", &[], &[("should_continue", should_continue)])?;
    let mut scope = vec![
        (start, start),
        (prev_access_ptr, access_ptr),
        (prev_value, value),
        (prev_rc, loop_rc),
        (should_continue, should_continue),
    ];
    scope.extend(
        [
            key,
            end_minus1,
            rc,
            dict_diff,
            squashed_end,
            big_keys,
            remaining,
            next_key,
            new_remaining,
        ]
        .map(|v| (v, v)),
    );
    b.rescope(&scope)?;
    b.reset_steps();
    b.jump_nz(should_continue, "SquashDictInnerLoop")?;
    // After the loop.
    b.label("SquashDictInnerSkipLoop")?;
    let dict_slack = temp_op(b, end_minus1, Sub, prev_access_ptr)?;
    assert_at(b, dict_slack, prev_rc, 0)?;
    let n_used_accesses = temp_op(b, prev_rc, Sub, rc)?;
    assert_at(b, prev_value, dict_diff, 2)?;
    let one2 = b.constant(1);
    let rc_next = b.bin_op(Add, prev_rc, one2)?;
    assert_op(b, new_remaining, remaining, Sub, n_used_accesses)?;
    b.reset_steps();
    b.jump_nz(new_remaining, "SquashDictInnerContinueRecursion")?;
    tempvar_of(b, rc_next)?;
    let size2 = b.constant(DICT_ACCESS_SIZE);
    temp_op(b, squashed_end, Add, size2)?;
    b.ret()?;
    b.reset_steps();
    b.label("SquashDictInnerContinueRecursion")?;
    b.hint("GetNextDictKey", &[], &[("next_key", next_key)])?;
    b.jump_nz(big_keys, "SquashDictInnerIfBigKeys")?;
    let key_plus1 = temp_op(b, key, Add, one2)?;
    let key_diff = temp_op(b, next_key, Sub, key_plus1)?;
    b.buffer_write_and_inc(rc_next, key_diff)?;
    let aligned_args = [rc_next, start, end_minus1, next_key, new_remaining];
    aligned(b, aligned_args, squashed_end, big_keys)?;
    b.jump("SquashDictInnerEndIfBigKeys")?;
    b.label("SquashDictInnerIfBigKeys")?;
    validate_felt252_lt(b, rc_next, key, next_key)?;
    aligned(b, aligned_args, squashed_end, big_keys)?;
    b.label("SquashDictInnerEndIfBigKeys")?;
    let size3 = b.constant(DICT_ACCESS_SIZE);
    temp_op(b, squashed_end, Add, size3)?;
    tempvar_of(b, big_keys)?;
    call_with(b, "SquashDictInner", 0)?;
    b.ret()?;
    b.reset_steps();
    Ok(())
}

/// The variables a branch invalidated, rewritten (range check, accesses start, accesses end
/// minus one, next key, remaining accesses) and rescoped under their own names.
fn aligned(b: &mut CasmBuilder, vs: [Var; 5], squashed_end: Var, big_keys: Var) -> Built<()> {
    let [rc, start, end_minus1, key, remaining] = vs;
    let a_rc = tempvar_of(b, rc)?;
    let a_start = tempvar_of(b, start)?;
    let a_end = tempvar_of(b, end_minus1)?;
    let a_key = tempvar_of(b, key)?;
    let a_remaining = tempvar_of(b, remaining)?;
    b.rescope(&[a_start, a_end, a_key, a_remaining, a_rc, squashed_end, big_keys].map(|v| (v, v)))
}

/// Upstream `validate_felt252_lt`: `a < b` as integers in `[0, P)`.
fn validate_felt252_lt(b: &mut CasmBuilder, rc: Var, x: Var, y: Var) -> Built<()> {
    let x_minus_y = temp_op(b, x, Sub, y)?;
    b.jump_nz(x_minus_y, "AssertLtFelt252Continue")?;
    b.fail()?;
    b.label("AssertLtFelt252Continue")?;
    validate_felt252_le(b, rc, x, y)
}

/// Upstream `validate_felt252_le`: two of the three arcs `0 -> a -> b -> P - 1` are small.
fn validate_felt252_le(b: &mut CasmBuilder, rc: Var, x: Var, y: Var) -> Built<()> {
    let one = b.constant(1);
    let minus1 = b.constant(-1);
    let prime_over_3_high = b.constant(3_544_607_988_759_775_765_608_368_578_435_044_694_u128);
    let prime_over_2_high = b.constant(5_316_911_983_139_663_648_412_552_867_652_567_041_u128);
    b.hint("AssertLeFindSmallArcs", &[("range_check_ptr", rc), ("a", x), ("b", y)], &[])?;
    let e = b.get_ref_and_inc(rc)?;
    let arc_short_low = tempvar_of(b, e)?;
    let e = b.get_ref_and_inc(rc)?;
    let arc_short_high_temp = tempvar_of(b, e)?;
    let arc_short_high = temp_op(b, arc_short_high_temp, Mul, prime_over_3_high)?;
    let arc_short = temp_op(b, arc_short_low, Add, arc_short_high)?;
    let e = b.get_ref_and_inc(rc)?;
    let arc_long_low = tempvar_of(b, e)?;
    let e = b.get_ref_and_inc(rc)?;
    let arc_long_high_temp = tempvar_of(b, e)?;
    let arc_long_high = temp_op(b, arc_long_high_temp, Mul, prime_over_2_high)?;
    let arc_long = temp_op(b, arc_long_low, Add, arc_long_high)?;
    let arc_sum = temp_op(b, arc_short, Add, arc_long)?;
    let arc_prod = temp_op(b, arc_short, Mul, arc_long)?;
    let skip_exclude_a = b.tempvar();
    b.hint("AssertLeIsFirstArcExcluded", &[], &[("skip_exclude_a_flag", skip_exclude_a)])?;
    b.jump_nz(skip_exclude_a, "AssertLeFelt252SkipExcludeA")?;
    let minus_x = temp_op(b, x, Mul, minus1)?;
    assert_op(b, arc_sum, minus_x, Add, minus1)?;
    let x_minus_y = temp_op(b, x, Sub, y)?;
    let y_plus1 = temp_op(b, y, Add, one)?;
    assert_op(b, arc_prod, x_minus_y, Mul, y_plus1)?;
    b.jump("EndOfFelt252Le")?;
    b.label("AssertLeFelt252SkipExcludeA")?;
    let skip_exclude_y_minus_x = b.tempvar();
    b.hint(
        "AssertLeIsSecondArcExcluded",
        &[],
        &[("skip_exclude_b_minus_a", skip_exclude_y_minus_x)],
    )?;
    b.jump_nz(skip_exclude_y_minus_x, "AssertLeFelt252SkipExcludeBMinusA")?;
    let minus_y = temp_op(b, y, Mul, minus1)?;
    let minus_y_minus1 = temp_op(b, minus_y, Add, minus1)?;
    assert_op(b, arc_sum, x, Add, minus_y_minus1)?;
    assert_op(b, arc_prod, x, Mul, minus_y_minus1)?;
    b.jump("EndOfFelt252Le")?;
    b.label("AssertLeFelt252SkipExcludeBMinusA")?;
    b.tempvar();
    b.assert_eq(arc_sum, y)?;
    let y_minus_x = temp_op(b, y, Sub, x)?;
    assert_op(b, arc_prod, x, Mul, y_minus_x)?;
    b.label("EndOfFelt252Le")
}
