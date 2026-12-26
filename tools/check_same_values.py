"""Test what the checker for equal behaviour computes against the official runner.

`hc-check sierra-same` computes the results of simple libfuncs itself: arithmetic, checks, conversions,
structs, enums and arrays. Each case here is a small function with constant arguments, at the borders of its
types. The pinned Cairo runner says what it returns. The checker must prove that it is the same
as a function that returns these numbers, and must not prove it for other numbers. A class of libfuncs
that no case uses is an error. Run after building hc-oracle and hc-check.
"""

import argparse
import json
import os
from pathlib import Path
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_sierra_traces import read, require, run  # noqa: E402
from check_same import OPERANDS  # noqa: E402

PRIME = 2**251 + 17 * 2**192 + 1
HEAD = """
#[feature("bounded-int-utils")]
use core::internal::bounded_int::{
    self, BoundedInt, AddHelper, SubHelper, MulHelper, DivRemHelper, ConstrainHelper, upcast, downcast,
};
use core::internal::OptionRev;
use core::num::traits::{OverflowingAdd, OverflowingSub, WideMul, Zero};
use starknet::storage_access::{storage_address_from_base, storage_base_address_from_felt252};
enum Sides { Narrow: u128, Wide: (u128, u128) }
#[allow(extern_outside_corelib)]
extern fn u128s_from_felt252(a: felt252) -> Sides implicits(RangeCheck) nopanic;
type Digit = BoundedInt<0, 9>;
type Signed = BoundedInt<-10, 10>;
type Cents = BoundedInt<0, 99>;
type Full = BoundedInt<0, 3618502788666131213697322783095070105623107215331596699973092056135872020480>;
type Low = BoundedInt<0, 3618502788666131213697322783095070105623107215331596699973092056135872020479>;
impl Trim of bounded_int::TrimMaxHelper<Full> { type Target = Low; }
impl Add of AddHelper<Signed, Digit> { type Result = BoundedInt<-10, 19>; }
impl Sub of SubHelper<Digit, Signed> { type Result = BoundedInt<-10, 19>; }
impl Mul of MulHelper<Signed, Digit> { type Result = BoundedInt<-90, 90>; }
impl Div of DivRemHelper<Cents, BoundedInt<7, 7>> {
    type DivT = BoundedInt<0, 14>;
    type RemT = BoundedInt<0, 6>;
}
impl Half of ConstrainHelper<Cents, 50> {
    type LowT = BoundedInt<0, 49>;
    type HighT = BoundedInt<50, 99>;
}
#[derive(Drop, Copy)]
struct Three { a: felt252, b: u8, c: felt252 }
#[derive(Drop, Copy)]
enum Choice { One: felt252, Two, Three: (felt252, felt252) }
fn cells(a: Array<felt252>) -> [felt252; 5] {
    let at = |i: usize| match a.get(i) { Option::Some(x) => *x.unbox(), Option::None => 0 };
    [a.len().into(), at(0), at(1), at(2), at(3)]
}
"""


def some(new, value):
    """Bind the contents of an option, and return an empty array without contents."""
    return f"let Option::Some({new}) = {value} else {{ return array![]; }}; "


def number(value, kind):
    return f"{{ let z: {kind} = upcast({value}); z.into() }}"


def cases():
    """Rows with a name, the parameters, the body, which returns an array, and the arguments of each run."""
    choice = lambda value: f"match {value} {{ Option::Some(y) => array![1, y.into()], Option::None => array![0] }}"
    rest = lambda value, kind: (f"match {value} {{ OptionRev::Some(y) => array![{number('y', kind)}], "
                                "OptionRev::None => array![] }")
    sizes = {"u8": 2**8, "u16": 2**16, "u32": 2**32, "u64": 2**64, "u128": 2**128}
    for t, m in sizes.items():
        pair, one = f"x: {t}, y: {t}", f"x: {t}"
        divided = some("y", "TryInto::<_, NonZero<_>>::try_into(y)")
        yield f"{t}_add", pair, "let (z, o) = x.overflowing_add(y); array![z.into(), if o { 1 } else { 0 }]", [
            (3, 4), (m - 1, 1), (m - 2, 1), (m - 1, m - 1)]
        yield f"{t}_sub", pair, "let (z, o) = x.overflowing_sub(y); array![z.into(), if o { 1 } else { 0 }]", [
            (3, 4), (4, 3), (4, 4), (0, m - 1)]
        yield f"{t}_is_zero", one, "match Zero::is_zero(@x) { true => array![1], false => array![0] }", [
            (0,), (1,), (m - 1,)]
        yield f"{t}_non_zero", one, "match x { 0 => array![5], _ => array![x.into()] }", [(0,), (1,)]
        yield f"{t}_eq", pair, "if x == y { array![1] } else { array![0] }", [(3, 4), (4, 4)]
        yield f"{t}_div_rem", pair, divided + "let (q, r) = DivRem::div_rem(x, y); array![q.into(), r.into()]", [
            (17, 5), (m - 1, 2), (3, 7)]
        yield f"{t}_table", pair, divided + (
            "let (q, r) = DivRem::div_rem(x, y); match r { 0 => array![q.into(), 11], 1 => array![q.into(), 12], "
            "2 => array![q.into(), 13], _ => array![] }"), [(9, 3), (10, 3), (11, 3), (12, 13)]
        yield f"{t}_try_from", "x: felt252", choice(f"TryInto::<felt252, {t}>::try_into(x)"), [
            (m - 1,), (m,), (0,), (PRIME - 1,)]
        yield f"{t}_trim_min", one, rest("bounded_int::trim_min(x)", t), [(0,), (1,), (m - 1,)]
        yield f"{t}_trim_max", one, rest("bounded_int::trim_max(x)", t), [(0,), (m - 2,), (m - 1,)]
        for u, k in sizes.items():
            if k < m:
                yield f"{t}_to_{u}", one, choice(f"TryInto::<{t}, {u}>::try_into(x)"), [(k - 1,), (k,), (0,)]
        if t != "u128":
            i = "i" + t[1:]
            yield f"{t}_wide_mul", pair, "array![x.wide_mul(y).into()]", [(m - 1, m - 1), (0, 5)]
            yield f"{i}_into", f"x: {i}", "array![x.into()]", [(-5,), (5,)]
            yield f"{i}_wide_mul", f"x: {i}, y: {i}", "array![x.wide_mul(y).into()]", [(-5, 3), (-5, -5)]
    yield "i8_trim_min", "x: i8", rest("bounded_int::trim_min(x)", "i8"), [(-128,), (-127,), (127,)]
    yield "i8_trim_max", "x: i8", rest("bounded_int::trim_max(x)", "i8"), [(-128,), (126,), (127,)]
    # One more than the greatest value of this type is 0.
    yield "full_trim_max", "x: Full", (
        "match bounded_int::trim_max(x) { OptionRev::Some(_) => array![1], OptionRev::None => array![2] }"), [
        (0,), (PRIME - 2,), (PRIME - 1,)]
    yield "felt", "x: felt252, y: felt252", "array![x + y, x - y, x * y]", [
        (3, 5), (PRIME - 1, 2), (2**250, 2**250)]
    yield "felt_zero", "x: felt252", "if x == 0 { array![1] } else { array![0, x] }", [(0,), (PRIME - 1,)]
    yield "u256_zero", "x: u256", "if Zero::is_zero(@x) { array![1] } else { array![0] }", [(0,), (1,), (2**128,)]
    yield "u256_non_zero", "x: u256", (
        "match TryInto::<u256, NonZero<u256>>::try_into(x) { Option::Some(y) => { let y: u256 = y.into(); "
        "array![y.low.into(), y.high.into()] }, Option::None => array![] }"), [(0,), (1,), (2**128,)]
    yield "sides", "x: felt252", ("match u128s_from_felt252(x) { Sides::Narrow(a) => array![a.into()], "
                                  "Sides::Wide((a, b)) => array![a.into(), b.into()] }"), [
        (0,), (2**128 - 1,), (2**128,), (3 * 2**128 + 5,), (PRIME - 1,)]
    for op, args in ("add", "a, b"), ("sub", "b, a"), ("mul", "a, b"):
        yield f"signed_{op}", "a: Signed, b: Digit", f"array![{number(f'bounded_int::{op}({args})', 'i8')}]", [
            (-10, 3), (7, 9)]
    cents = some("a", "downcast::<_, Cents>(x)")
    yield "bounded_div_rem", "x: u8", cents + (
        f"let (q, r) = bounded_int::div_rem(a, 7); array![{number('q', 'u8')}, {number('r', 'u8')}]"), [(50,), (99,)]
    yield "constrain", "x: u8", cents + (
        f"match bounded_int::constrain::<_, 50>(a) {{ Result::Ok(y) => array![1, {number('y', 'u8')}], "
        f"Result::Err(y) => array![2, {number('y', 'u8')}] }}"), [(0,), (49,), (50,), (99,)]
    for name, size in ("starknet::ContractAddress", 2**251), ("starknet::ClassHash", 2**251), (
            "starknet::StorageAddress", 2**251), ("bytes31", 2**248):
        yield name.split(":")[-1], "x: felt252", choice(f"TryInto::<felt252, {name}>::try_into(x)"), [
            (size - 1,), (size,)]
    yield "base", "x: felt252", "array![storage_address_from_base(storage_base_address_from_felt252(x)).into()]", [
        (3,), (2**251 - 257,), (2**251 - 256,), (2**251 - 255,), (PRIME - 1,)]
    yield "array", "x: felt252, y: felt252", "let mut a = array![x, y, 7]; " + some("f", "a.pop_front()") + (
        "a.append(f); a.append(a.len().into()); a"), [(3, 5)]
    yield "span", "x: felt252, y: felt252", "let mut a = array![x, y].span(); " + some("f", "a.pop_front()") + (
        some("g", "a.pop_front()") + "match a.pop_front() { Option::Some(_) => array![], "
        "Option::None => array![*g, *f, a.len().into()] }"), [(3, 5)]
    yield "consume", "x: felt252, y: felt252", (
        "match array![x, y].pop_front_consume() { Option::Some((mut rest, f)) => { rest.append(f); rest }, "
        "Option::None => array![] }"), [(3, 5)]
    yield "fixed", "x: felt252, y: felt252", "let f = [x, y, 9]; let mut s = f.span(); let n = s.len(); " + (
        some("a", "s.pop_front()") + some("b", "s.pop_front()") + "array![*b, *a, n.into()]"), [(3, 5)]
    yield "struct", "x: felt252, y: u8", (
        "let t = Three { a: x, b: y, c: x + 1 }; let Three { a, b, c } = t; array![c, b.into(), a]"), [(3, 5)]
    yield "enum", "x: felt252, y: felt252", (
        "let e = if x == 0 { Choice::One(y) } else if y == 0 { Choice::Two } else { Choice::Three((x, y)) }; "
        "match e { Choice::One(a) => array![1, a], Choice::Two => array![2], "
        "Choice::Three((a, b)) => array![3, b, a] }"), [(0, 4), (4, 0), (4, 5)]
    yield "bool", "x: felt252", "let b = x == 0; if !b { array![1] } else { array![2] }", [(0,), (4,)]
    yield "not", "x: bool", "array![(!x).into()]", [("true",), ("false",)]
    yield "digit", "x: u8", (
        "match x { " + ", ".join(f"{i} => array![{100 + 7 * i}]" for i in range(10)) + ", _ => array![] }"), [
        (0,), (1,), (9,), (10,)]


def compile_(args, work, name, source):
    (work / f"{name}.cairo").write_text(source, encoding="utf-8")
    run([args.oracle, "compile", work / f"{name}.cairo", "-o", work / f"{name}.json"])
    return work / f"{name}.json"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("oracle", type=os.path.abspath)
    parser.add_argument("checker", type=os.path.abspath)
    args = parser.parse_args()
    source, calls = HEAD, []
    for name, params, body, runs in cases():
        source += f"#[inline(never)]\nfn op_{name}({params}) -> Array<felt252> {{ {body} }}\n"
        calls += [f"op_{name}({', '.join(map(str, values))})" for values in runs]
    with tempfile.TemporaryDirectory(prefix="hc-same-values-") as scratch:
        work = Path(scratch)
        # One run reads the results of several cases.
        groups = [calls[k:k + 20] for k in range(0, len(calls), 20)]
        path = compile_(args, work, "runs", source + "".join(
            f"fn read_{k}() -> [[felt252; 5]; {len(g)}] {{ [{', '.join(f'cells({c})' for c in g)}] }}\n"
            for k, g in enumerate(groups)))
        found = []
        for k, group in enumerate(groups):
            out = json.loads(run([args.oracle, "run", path, "--entry", f"::read_{k}"]).stdout)
            require(out["status"] == "success" and len(out["values"]) == 5 * len(group), f"runs {group}: {out}")
            values = list(map(int, out["values"]))
            found += [values[i + 1:i + 1 + values[i]] for i in range(0, len(values), 5)]
        # #74. Comparing in the field after adding one wraps at PRIME - 1.
        # State this boundary independently of both the runner and the Lean operation.
        answers = dict(zip(calls, found, strict=True))
        for value, expected in ((0, 1), (PRIME - 2, 1), (PRIME - 1, 2)):
            call = f"op_full_trim_max({value})"
            require(answers.get(call) == [expected], f"{call}: expected branch {expected}")
        for k, (call, right) in enumerate(zip(calls, found, strict=True)):
            wrong = [(right[0] + 1) % PRIME, *right[1:]] if right else [0]
            for name, result in ("old", call), ("new", f"array!{right}"), ("bad", f"array!{wrong}"):
                source += f"fn {name}_{k}() -> Array<felt252> implicits(RangeCheck) {{ {result} }}\n"
        path = compile_(args, work, "same", source)
        at = {f["id"]["debug_name"].split("::")[-1]: i for i, f in enumerate(read(path)["funcs"])}
        pairs = [f"{at[f'old_{k}']}:{at[f'{new}_{k}']}" for k in range(len(calls)) for new in ("new", "bad")]
        rows = json.loads(run([args.checker, "sierra-same", path, path, *pairs], 2).stdout)["functions"]
        for k, (call, right) in enumerate(zip(calls, found, strict=True)):
            require(rows[2 * k]["result"] == "same", f"{call} returns {right}: {rows[2 * k]}")
            require(rows[2 * k + 1]["result"] == "not decided", f"{call} returns {right}, but another result is proved")
        used = {row[2] for row in json.loads(run([args.checker, "sierra-declarations", path]).stdout)}
    # `second` stores into a local variable, which moves a value and computes nothing.
    missing = set(OPERANDS) - used - {"second"}
    require(not missing, f"no case for {sorted(missing)}")
    print(f"same behaviour: the checker computes {len(calls)} results as the official runner does, and proves "
          "none of the wrong ones")


if __name__ == "__main__":
    main()
