"""Compare the Lean semantics and reader of Cairo source with the pinned 2.22.0 compiler.

`check_cairo_semantics.lean` evaluates each corelib operation at the edges of its types, six
corpus programs and the evaluation-order probes. This driver writes the Cairo text of the
operations and probes, compiles everything with the oracle, and runs the same calls. It also
resolves every corelib item that the operation table names. Then the Lean reader gets the same
texts, every corpus program, texts that Cairo refuses, random declarations, random control flow, random
open types, random programs and mutants. What it accepts must compile and give the same results, and what it
calls invalid must not compile. Accepted corpus and random programs are compiled again with automatic gas withdrawal and
run at many budgets: each run is refused, out of gas or equal to the unmetered one, in this order.
A stuck run, a warning in a generated program and an unknown function are failures, never skips.
Run after `make lean rs corpus`:

  python3 -I tools/check_cairo_semantics.py --oracle rs/target/release/hc-oracle
      [--items] [--source-only] [--quick] [--programs N] [--units N] [--flows N] [--opened N]
      [--mutants N] [--seed N]
"""

from __future__ import annotations

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import random
import re
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_cairo_semantics_programs import flow, items, mutant, opened, program  # noqa: E402

ROOT = Path(__file__).resolve().parents[1]
CORPUS_DIR = ROOT / "build/targets/2.22.0/corpus"
CORELIB = Path.home() / ".cache/hairy-cairo/cairo-2.22.0/corelib/src"
VERSION = "2.22.0"
CORPUS = ("panic_path", "div_rem", "small_checks", "tuple_struct", "struct_option", "u128_math")
QUALIFIERS = re.compile(r"^(pub(\([a-z]+\))? )?(extern )?")

BINARY = {"add": "+", "sub": "-", "mul": "*", "div": "/", "rem": "%", "and": "&", "or": "|",
          "xor": "^"}
COMPARE = {"lt": "<", "le": "<=", "gt": ">", "ge": ">=", "eq": "=="}
FIXED = {
    "add_felt252": "(a: felt252, b: felt252) -> felt252 { a + b }",
    "sub_felt252": "(a: felt252, b: felt252) -> felt252 { a - b }",
    "mul_felt252": "(a: felt252, b: felt252) -> felt252 { a * b }",
    "neg_felt252": "(a: felt252) -> felt252 { -a }",
    "div_felt252": "(a: felt252, b: NonZero<felt252>) -> felt252 { core::felt252_div(a, b) }",
    "tononzero_felt252": "(a: felt252) -> Option<NonZero<felt252>> { a.try_into() }",
    "ofnonzero_felt252": "(a: NonZero<felt252>) -> felt252 { a.into() }",
    "eq_felt252": "(a: felt252, b: felt252) -> bool { a == b }",
    "eq_bool": "(a: bool, b: bool) -> bool { a == b }",
    "eq_pair": "(a: Pair, b: Pair) -> bool { a == b }",
    "eq_option": "(a: Option<u8>, b: Option<u8>) -> bool { a == b }",
    "not_bool": "(a: bool) -> bool { !a }",
    "and_bool": "(a: bool, b: bool) -> bool { a & b }",
    "or_bool": "(a: bool, b: bool) -> bool { a | b }",
    "xor_bool": "(a: bool, b: bool) -> bool { a ^ b }",
    "tofelt_bool": "(a: bool) -> felt252 { a.into() }",
    "expect_u8": "(a: Option<u8>, e: felt252) -> u8 { a.expect(e) }",
    "unwrapor_u8": "(a: Option<u8>, d: u8) -> u8 { a.unwrap_or(d) }",
    "assert_felt": "(a: bool, e: felt252) { assert(a, e) }",
    "some_u8": "(a: u8) -> Option<u8> { Some(a) }",
    "second_pair": "(p: (u8, felt252)) -> felt252 { let (_, b) = p; b }",
    "desnap_u8": "(a: @u8) -> u8 { *a }",
    "offelt_u256": "(a: felt252) -> u256 { a.into() }",
    "tofelt_u256": "(a: u256) -> Option<felt252> { a.try_into() }",
    "wide_u128": "(a: u128, b: u128) -> u256 { a.wide_mul(b) }",
    "wide_u256": "(a: u256, b: u256) -> u512 { a.wide_mul(b) }",
    "divrem_u512": "(a: u512, b: NonZero<u256>) -> (u512, u256) { u512_safe_div_rem_by_u256(a, b) }",
    "narrow_u512": "(a: u512) -> Option<u256> { a.try_into() }",
    "mulmod_u256": "(a: u256, b: u256, n: NonZero<u256>) -> u256 { u256_mul_mod_n(a, b, n) }",
    "invmod_u256": "(a: u256, n: NonZero<u256>) -> Option<NonZero<u256>> { u256_inv_mod(a, n) }",
    "divmod_u256": "(a: u256, b: u256, n: NonZero<u256>) -> Option<u256>"
                   " { core::math::u256_div_mod_n(a, b, n) }",
    "panic_0": "() { panic(array![]) }",
    "panic_2": "(a: felt252, b: felt252) { panic(array![a, b]) }",
    "panic_append": "(a: felt252, b: felt252) { let mut d = array![a]; d.append(b); panic(d) }",
}
OPERATION_HEAD = """use core::integer::{u512, u512_safe_div_rem_by_u256};
use core::math::{u256_inv_mod, u256_mul_mod_n};
use core::num::traits::{
    OverflowingAdd, OverflowingMul, OverflowingSub, Sqrt, WideMul, WrappingAdd, WrappingMul, WrappingSub,
};
#[derive(Copy, Drop, PartialEq)]
struct Pair { a: u8, b: bool }
"""

ORDER_HEAD = """#[derive(Copy, Drop)]
struct S { a: felt252, b: felt252 }
#[inline(never)]
fn inc(ref r: felt252) -> felt252 { r = r + 1; r }
#[inline(never)]
fn inc_by(v: felt252, ref r: felt252) -> felt252 { r = r + v; r }
#[inline(never)]
fn both(ref a: felt252, ref b: felt252) { a = a + 10; b = b * 3; }
#[inline(never)]
fn digits(a: felt252, b: felt252) -> felt252 { a * 10 + b }
"""
PAIR = "(felt252, felt252)"
# The result type and the body of each probe. The parameter is `mut x: felt252`.
ORDER = {
    "tuple_place": (PAIR, "(x, { x = 7; x })"),
    "tuple_sum": (PAIR, "(x + 0, { x = 7; x })"),
    "tuple_struct": ("(S, felt252)", "let mut s = S { a: x, b: 2 }; (s, { s.a = 9; x })"),
    "tuple_blocks": ("(felt252, felt252, felt252)",
                     "({ x += 1; x }, { x += 1; x }, { x += 1; x })"),
    "struct_written": ("S", "S { a: x, b: { x = 7; x } }"),
    "struct_reversed": ("S", "S { b: { x = 7; x }, a: x }"),
    "struct_base": ("S", "let mut s = S { a: x, b: 2 }; S { a: { s.b = 9; 1 }, ..s }"),
    "struct_base_kept": ("(S, felt252)",
                         "let mut s = S { a: x, b: 2 }; (S { a: 5, ..s }, { s.b = 9; s.b })"),
    "and_strict": ("(bool, felt252)", "(x == 1 && true, { x = 7; x })"),
    "snapshot_late": (PAIR, "let mut s = S { a: x, b: 2 };"
                            " let (p, q) = (@s.a, { s.a = 9; s.a }); (*p, q)"),
    "desnap_strict": (PAIR, "let p = @x; (*p, { x = 7; x })"),
    "some_tuple": (f"Option<{PAIR}>", "Some((x, { x = 7; x }))"),
    "some_strict": ("(Option<felt252>, felt252)", "(Some(x), { x = 7; x })"),
    "match_strict": (PAIR, "(match Some(1) { Some(_) => x, None => 0 }, { x = 7; x })"),
    "if_strict": (PAIR, "(if x == 1 { x } else { 0 }, { x = 7; x })"),
    "block_let": (PAIR, "({ let y = x; y }, { x = 7; x })"),
    "block_outer": (PAIR, "({ let _y = 3; x }, { x = 7; x })"),
    "block_mixed": (f"({PAIR}, felt252)", "({ let y = 3; (x, y) }, { x = 7; x })"),
    "member_strict": (PAIR, "(S { a: x, b: 0 }.a, { x = 7; x })"),
    "let_tuple": (PAIR, "let t = (x, { x = 7; x }); t"),
    "let_strict": (PAIR, "let t = x; x = 7; (t, x)"),
    "return_tuple": (PAIR, "if x == 1 { return (x, { x = 7; x }); } (0, 0)"),
    "break_tuple": (PAIR, "loop { break (x, { x = 7; x }); }"),
    "loop_strict": (PAIR, "(loop { break x; }, { x = 7; x })"),
    "operand_strict": ("felt252", "x - { x = 7; x }"),
    "argument_strict": ("felt252", "digits(x, { x = 7; x })"),
    "operands": ("felt252", "x * 10 + { x = 7; x }"),
    "assign_last": ("felt252", "x = { x = 5; x + 1 }; x"),
    "compound_last": ("felt252", "x += { x = 5; 1 }; x"),
    "ref_last": ("felt252", "inc_by({ x = 100; x }, ref x)"),
    "ref_tuple": (PAIR, "(x, inc(ref x))"),
    "ref_alias": ("felt252", "both(ref x, ref x); x"),
    "ref_fields": ("S", "let mut s = S { a: x, b: 2 }; both(ref s.a, ref s.b); s"),
    "loop_count": ("felt252",
                   "let mut s = 0; loop { if x == 5 { break s; } x += 1; s += x; }"),
}

OUT_OF_GAS = ("panic", [str(int.from_bytes(b"Out of gas"))])
# No settled call of these tests needs so much gas.
PLENTY = 10**12
# This starts every function of these tests. It cannot pay for a call without a result in the fuel,
# because such a run passes thousands of gas sites.
SMALL = 10**6

# Functions of the two tables that use snapshots or `Array::append`, which the reader refuses.
UNREAD = {"operations/desnap_u8", "operations/panic_append", "order/snapshot_late",
          "order/desnap_strict"}

BODY = "fn f(mut x: u8) -> u8 {{ {} }}"
TYPES = """#[derive(Copy, Drop)] struct A { a: u8 }
#[derive(Copy, Drop)] struct B { a: u8 }
#[derive(Copy, Drop)] enum E { P: u8, Q }
"""
# Programs that break one rule of Cairo. The reader has to say so, and upstream has to refuse them.
ILLEGAL = [
    *map(BODY.format, (
        "x + 1_u16", "x + 256", "-x", "x < 3", "let y = 1; y = 2; x", "let y = 1_u16; y",
        "if x { 1 } else { 2 }", "if x == 1 { 1 }", "if x == 1 { 1 } else { true }",
        "x < 3 == true", "x.overflowing_add(1); x",
        "match Some(x) { Some(y) => y }",
        "let Some(y) = Some(x); y", "let (y, y) = (x, x); y", "let (y,) = (x, x); y",
        "break; x", "while x < 3 { break 5; } x", "loop { x }", "f(ref x)", "f(x, x)", "f()",
        "x()", "Some(x)?", "let y: u8; x", "x = true; x", "x += 1_u16; x", "{ x; }",
        "x.into()? ", "let y: i8 = x.into(); x", "(x, x) + (x, x)", "5_u7", "'ab'", "x x",
        "assert(x, 'a'); x", "assert(x == 1); x", "let y: NonZero<u8> = 0; x", "!x", "x.a",
        "(x == 1) < true", "x + 1; ", "return true;", "let y = 5 / 2; x",
        # The head of a `while` is outside its loop, and a loop body gives no value.
        "while ({ if x > 3 { break; } x < 9 }) { x += 1; } x",
        "while ({ if x > 3 { continue; } x < 9 }) { x += 1; } x",
        "while let Some(_) = ({ if x > 3 { break; } Some(x) }) { x += 1; } x",
        "while x < 3 { x += 1; 5_u8 } x", "loop { if x > 3 { break; } x += 1; x } x",
        "while x < 3 { x += 1; break (); } x",
        # A variant without its value needs the payload `()` in its declaration.
        "let _y: Option<()> = Some; x", "let _y = Some == Some(()); x",
        # Wide numbers.
        "let y: u256 = x; x", "let y = 1_u256 + x; x", "let y: u8 = 5_u256.into(); x",
        f"let y = {2**256}_u256; x", "let y: u256 = -1_i8.into(); x", "let y = u256 { low: 1 }; x",
        "let y = u256 { low: 1, high: 2, mid: 3 }; x", "let y = 5_u256; y.top; x",
        "let y = 5_u256.wide_mul(6); x", "x.sqrt()", "let y: NonZero<u256> = 5_u256; x")),
    "use core::integer::u512; fn f(x: u512) -> u512 { x + x }",
    "use core::integer::u512; fn f(x: u512) -> bool { x < x }",
    "use core::num::traits::Sqrt; fn f(x: u16) -> u16 { x.sqrt() }",
    "use core::num::traits::WideMul; fn f(x: u128) -> u128 { x.wide_mul(x) }",
    "use core::math::u256_inv_mod; fn f(x: u256) -> Option<NonZero<u256>> { u256_inv_mod(x, x) }",
    "use core::math::u256_inv_mod; fn f(x: u256) -> Option<NonZero<u256>> { u256_inv_mod(x) }",
    "fn f() -> Result<(), u8> { Ok }", "fn f() -> Option<()> { Option::Some }",
    "fn f(x: bool) -> Result<u8, ()> { if x { Ok(5) } else { Err } }",
    TYPES + "fn f(x: A) -> B { x }",
    TYPES + "fn f(x: A) -> bool { x == x }",
    TYPES + "fn f(x: A) -> A { A { b: x.a } }",
    TYPES + "fn f(x: A) -> A { A {} }",
    TYPES + "fn f(x: A) -> A { A { a: 1, a: 2 } }",
    TYPES + "fn f(x: A) -> A { x.a = 1; x }",
    TYPES + "fn f(x: E) -> u8 { x.a }",
    TYPES + "fn f(x: E) -> u8 { match x { E::P(y) => y, E::R => 1 } }",
    TYPES + "fn f(x: E) -> u8 { match x { E::P(y) => y } }",
    TYPES + "fn f(x: u8) -> E { E::P }",
    TYPES + "fn f(x: u8) -> E { E::Q(x) }",
    TYPES + "fn f(x: E) -> bool { if let Some(_) = x { true } else { false } }",
    TYPES + "fn f(x: u8) { } fn f(x: u8) { }",
    "fn f(x: u8, x: u8) -> u8 { x }",
    "fn f(ref x: u8) {} fn g(x: u8) { f(ref x); }",
    "fn f(ref x: u8) {} fn g(mut x: u8) { f(x); }",
    "fn f(x: u8) {} fn g(mut x: u8) { f(ref x); }",
    "#[derive(Copy, Drop, PartialEq)] struct C { a: D } #[derive(Copy, Drop)] struct D { a: u8 }",
    # `derive` declares `ACopy`, `ADrop` and `APartialEq`.
    TYPES + "#[derive(Copy, Drop)] struct ACopy { a: u8 }",
    TYPES + "fn EDrop() {}",
    "#[derive(Copy, Drop, PartialEq)] struct A { a: u8 } fn APartialEq() {}",
    "#[derive] #[derive(Copy, Drop)] struct A { a: u8 }",
]
# Texts that Cairo refuses, and that the reader only has to refuse: declarations of names that the
# elaborator resolves itself, tuples for which the corelib has no `Copy` or `PartialEq`, jumps and
# inferred types in loops, types that nothing fixes in time, names of variables in macros, and names
# of the corelib that the file does not import or that do not fit.
REFUSED = [
    # A function on a call cycle cannot be inlined.
    "#[inline(always)] fn f(x: u8) -> u8 { if x == 0 { 0 } else { f(x - 1) } }",
    "#[inline(always)] fn g(x: u8) -> u8 { f(x) }"
    " fn f(x: u8) -> u8 { if x == 0 { 0 } else { g(x - 1) } }",
    "#[inline(always)] fn f(mut x: u8) -> u8 { while x != 0 { x = f(x - 1); } x }",
    *(f"#[derive(Copy, Drop)] {kind} {name} {{ a: u8 }} fn f(x: u8) {{ {body} }}"
      for name, body in (("assert", "assert(x == 1, 'a');"), ("panic", "panic(array!['a']);"),
                         ("core", "")) for kind in ("struct", "enum")),
    "fn core() {} #[derive(Copy, Drop)] struct A { a: u8 }",
    "use core::integer::u512; #[derive(Copy, Drop)] struct u512 { a: u8 }",
    "use core::num::traits::WideMul; fn core() {}",
    f"#[derive(Copy, Drop)] struct A {{ a: ({', '.join(['u8'] * 17)}) }}",
    f"fn f() -> bool {{ ({', '.join(['1_u8'] * 17)}) == ({', '.join(['1_u8'] * 17)}) }}",
    *map(BODY.format, (
        "let r = loop { while ({ if x > 3 { break; } false }) {} break 5_u8; }; r",
        # Upstream does not wait for the type of the last expression of a loop body.
        "while x < 3 { x += 1; None.unwrap() } x",
        "while x < 3 { x += 1; if x == 1 { None.unwrap() } else { () } } x",
        "while x < 3 { x += 1; loop { if x == 1 { break None.unwrap(); } break; } } x",
        "while x < 3 { x += 1; let y = None.unwrap(); { let _z: () = y; } y } x",
        "{ None.unwrap() } x",
        "loop { if x == 1 { break { return 1; }; } break 5; }",
        # `AddAssign<Lhs, Rhs>`: the right side does not say the type of the left one.
        *(f"let mut y = {v}; y {op}= 1_u16; 5" for v in ("x.into()", "None.unwrap()")
          for op in "+-*/%"),
        "let mut n = x.into(); n *= 1_u16; let _z: felt252 = n.into(); x",
        "let y = None; x", "let y = x.into(); x",
        # `u512` and the functions on wide numbers are not in the prelude.
        "let y: u512 = 5_u256.into(); x", "u256_inv_mod(3, 7); x")),
    "use core::num::traits::Sqrt; fn f(x: i8) -> u8 { x.sqrt() }",
    "use core::num::traits::Sqrt; fn f(x: u16) -> u8 { x.sqrt(1) }",
    "fn f(__array_builder_macro_result__: felt252) {"
    " panic(array![__array_builder_macro_result__]) }",
    "fn f() { let __array_builder_macro_result__ = 1; panic(array![__array_builder_macro_result__]) }",
]
# The compiler of 2.22.0 stops with a Rust panic on these texts, so nobody can say what they mean. The
# right side of `&&` or `||` never gives a value. The reader has to call them unsupported.
PANICS = ["fn g(b: bool) -> bool { b } fn h(a: u8, b: bool) -> bool { b } "
          f"fn f(x: u8) -> bool {{ x != 0 {op} {right} }}" for op, right in (
              ("&&", "g({ return false; })"), ("||", "g({ return false; })"), ("&&", "{ return false; }"),
              ("&&", "g(loop { return true; })"), ("||", "g(panic(array!['a']))"),
              ("&&", "h({ return true; }, true)"), ("&&", "(x == 1 || g({ return true; }))"),
              ("||", "{ let y = g({ return true; }); y }"),
              ("&&", "g(match Some(x) { Some(_) => { return true; }, None => { return false; } })"))]
# Legal texts next to the rules above. The reader accepts them or calls them unsupported.
LEGAL = [
    "#[inline(always)] fn g(x: u8) -> u8 { f(x) }"
    " fn f(x: u8) -> u8 { if x == 0 { 0 } else { f(x - 1) } }",
    "#[inline(always)] fn f(mut x: u8) -> u8 { while x != 0 { x -= 1; } x }",
    "#[inline(never)] fn f(x: u8) -> u8 { if x == 0 { 0 } else { f(x - 1) } }",
    "#[derive(Copy, Drop)] struct A { ACopy: u8, core: u8, assert: u8 }"
    " fn APartialEq(ADrop: A) -> u8 { ADrop.core }",
    "fn f(x: Option<Option<u8>>) -> u8 { match x { Some(Some(y)) => y, _ => 0 } }",
    "fn f(x: Option<(u8, Option<u8>)>) -> u8 { if let Some((_, Some(y))) = x { y } else { 1 } }",
    "fn f(x: Option<Option<u8>>) { let mut y = x; while let Some(Some(_)) = y { y = None; } }",
    "fn f() -> felt252 { 1__0 }",
    *map(BODY.format, (
        "{ 5_u8 } x", "if x == 1 { 5 } else { 6 } x", "loop { break 5_u8; } x",
        "while ({ if x > 3 { return 7; } false }) {} x",
        "while ({ while x == 1 { x = 2; if x == 2 { break; } } x < 9 }) { x += 1; } x",
        "while x < 9 { x += 1; while ({ if x > 3 { break; } false }) {} } x",
        "while x < 9 { x += 1; loop { break; } } x", "while x < 9 { x += 1 } x",
        "while x < 9 { x += 1; None.unwrap_or(()) } x",
        "let mut y = 1; y += x; y", "let mut y: u16 = x.into(); y *= 3; x",
        "let mut y = 0_u16; y += x.into(); y -= None.unwrap_or(1); x",
        "let n = 7; let (_a, _b) = DivRem::div_rem(n, 3_u8.try_into().unwrap()); x",
        "let _y = 5_u256; x", "let _y = 'a'_u256; x", "let _y = u256 { low: 1, high: 2 }; x",
        "let y = u256 { low: 1, ..5 }; y.low.try_into().unwrap()", f"let _y = {2**256 - 1}_u256; x",
        "let y: u256 = x.into(); (y * y + 1 - y).try_into().unwrap()", "let y = 7_u256; y.high == 0; x",
        "let mut y: u256 = x.into(); y.high = 1; y.low += 3; (y / 5 % 200).try_into().unwrap()",
        "let y: Option<u256> = x.try_into(); y.unwrap().try_into().unwrap()",
        "let y: Option<u256> = 'a'.try_into(); if y.is_some() { x } else { 1 }",
        "let u256 { low: _, high: _ } = u256 { low: 1, high: 2 }; x",
        # A right side of `&&` that gives a value on some path.
        "if x != 0 && ({ if x == 1 { return 5; } x < 9 }) { 1 } else { 2 }",
        "if x != 0 && ({ while x != 1 { return 5; } true }) { 1 } else { 2 }",
        "if x == 0 || (loop { if x == 1 { return 5; } break x < 9; }) { 1 } else { 2 }",
        "if x == 0 || (match Some(x) { Some(_) => { return 5; }, None => true }) { 1 } else { 2 }")),
    # The call that closes the cycle is never reached.
    "fn k(a: u8, b: u8) -> u8 { a + b }"
    " #[inline(always)] fn f(x: u8) -> u8 { k({ return x; }, f(x)) }",
    # Bare variants whose payload is declared as `()`.
    TYPES + "#[derive(Copy, Drop)] enum U { V: () } fn f() -> (E, U, Option<()>)"
    " { (E::Q, U::V, None) }",
    # Final `ref` values come before the result, in the order of the parameters.
    "fn f(ref a: u16, x: u8, ref b: bool) -> u32 { a += 1; b = x == 1; 7 }",
    f"fn f(x: ({', '.join(['u8'] * 16)})) -> bool {{ x == x }}",
]


def require(ok, message):
    if not ok:
        raise ValueError(message)


def operation(name):
    """The Cairo function that applies one operation. The name fixes the text."""
    if name in FIXED:
        return f"fn {name}{FIXED[name]}"
    kind, *types = name.split("_")
    if kind == "overflowing":
        op, t = types
        return f"fn {name}(a: {t}, b: {t}) -> ({t}, bool) {{ a.overflowing_{op}(b) }}"
    if kind == "wrapping":
        op, t = types
        return f"fn {name}(a: {t}, b: {t}) -> {t} {{ a.wrapping_{op}(b) }}"
    t = types[0]
    if kind == "wide":
        return f"fn {name}(a: {t}, b: {t}) -> {t[0]}{2 * int(t[1:])} {{ a.wide_mul(b) }}"
    if kind in BINARY:
        return f"fn {name}(a: {t}, b: {t}) -> {t} {{ a {BINARY[kind]} b }}"
    if kind in COMPARE:
        return f"fn {name}(a: {t}, b: {t}) -> bool {{ a {COMPARE[kind]} b }}"
    text = {
        "divrem": f"(a: {t}, b: NonZero<{t}>) -> ({t}, {t}) {{ DivRem::div_rem(a, b) }}",
        "neg": f"(a: {t}) -> {t} {{ -a }}",
        "tofelt": f"(a: {t}) -> felt252 {{ a.into() }}",
        "offelt": f"(a: felt252) -> Option<{t}> {{ a.try_into() }}",
        "tononzero": f"(a: {t}) -> Option<NonZero<{t}>> {{ a.try_into() }}",
        "ofnonzero": f"(a: NonZero<{t}>) -> {t} {{ a.into() }}",
        "into": f"(a: {t}) -> {types[-1]} {{ a.into() }}",
        "tryinto": f"(a: {t}) -> Option<{types[-1]}> {{ a.try_into() }}",
        "sqrt": f"(a: {t}) -> u{max(8, int(t[1:]) // 2)} {{ a.sqrt() }}",
    }
    require(kind in text, f"unknown operation {name}")
    return f"fn {name}{text[kind]}"


def check_items(items):
    """Every named corelib item starts exactly one line of its file."""
    lines, found = {}, {}
    for row in items:
        key = (row["file"], row["text"])
        if key in found:
            continue
        if key[0] not in lines:
            lines[key[0]] = [QUALIFIERS.sub("", line.strip()) for line in
                             (CORELIB / key[0]).read_text(encoding="utf-8").splitlines()]
        text = QUALIFIERS.sub("", key[1])
        hits = [n for n, line in enumerate(lines[key[0]], 1) if line.startswith(text)]
        require(len(hits) == 1, f"{key[0]}: {key[1]!r} starts {len(hits)} items")
        found[key] = hits[0]
    pattern = re.compile(r"^impl Upcastable\w+ of Upcastable<[iu]\d+, [iu]\d+>;")
    upstream = sum(bool(pattern.match(line)) for line in lines["integer.cairo"])
    modelled = sum(text.startswith("impl Upcastable") and " of Upcastable<" in text
                   for _, text in found)
    require(upstream == modelled, f"{modelled} conversions modelled, upstream has {upstream}")
    return found


def run(oracle, sierra, call, *mode):
    """A run without a budget. `--no-gas` in `mode` fits Sierra compiled without withdrawals."""
    done = subprocess.run(
        [oracle, "run", sierra, *mode, "--entry", f"::{call['name']}",
         *(f"--arg={x}" for x in call["args"])], capture_output=True, text=True, timeout=120)
    require(done.returncode == 0, f"{call['unit']}::{call['name']}: {done.stderr.strip()[:300]}")
    result = json.loads(done.stdout)
    return result["status"], result["values"]


# The hidden results of a Sierra function.
IMPLICIT = ("RangeCheck", "RangeCheck96", "Bitwise", "GasBuiltin")


def unrunnable(sierra):
    """Functions with more than one result in Sierra: `ref` parameters and no panic. The runner
    fails on them. A panic would put all results into one enum."""
    many = set()
    for f in json.loads(sierra.read_text(encoding="utf-8"))["funcs"]:
        results = [t["debug_name"] for t in f["signature"]["ret_types"]]
        if sum(t not in IMPLICIT for t in results) > 1:
            many.add(f["id"]["debug_name"].split("::")[-1])
    return many


def compiles(oracle, path):
    """`ok`, `warned`, `refused`, `crashed` or `panicked`, and the first message. A warning means a
    legal program. The last two are mistakes of the compiler. `crashed`: it finds no error in the
    text, but the Sierra that it writes is ill-typed. `panicked`: it stops with a Rust panic, which
    says nothing about the text."""
    done = subprocess.run([oracle, "compile", "--no-gas", "-o", f"{path.stem}.json", path.name],
                          cwd=path.parent, capture_output=True, text=True, timeout=300)
    if done.returncode == 0:
        return "ok", ""
    messages = re.findall(r"\b(error|warning)((?:\[E\d+\])?: .*)", done.stderr)
    crash = re.search(r"^Internal compiler error when compiling function .* to CASM: .*",
                      done.stderr, re.M)
    if crash and not any(kind == "error" for kind, _ in messages):
        return "crashed", crash[0]
    panic = re.search(r"^thread '.*' (?:\(\d+\) )?panicked at .*\n.*", done.stderr, re.M)
    if done.returncode == 101 and panic:
        return "panicked", panic[0].replace("\n", " ")
    require(messages, f"{path.name}: the oracle failed without a diagnostic: {done.stderr[:300]}")
    if all(kind == "warning" for kind, _ in messages):
        return "warned", messages[0][1]
    return "refused", next(text for kind, text in messages if kind == "error")


def lean(*args):
    """The JSON lines of the Lean side."""
    text = subprocess.check_output(
        ["lake", "env", "lean", "-DwarningAsError=true", "--run",
         ROOT / "tools/check_cairo_semantics.lean", *map(str, args)], cwd=ROOT / "spec", text=True)
    return [json.loads(line) for line in text.splitlines()]


def read_files(paths, cap, fuel, keep=False):
    """The verdict of the reader and the settled calls for each file, with `keep` all calls."""
    verdicts, calls, unsettled = {}, {}, 0
    # Long argument lists are cut, because the system limits a command line.
    for start in range(0, len(paths), 200):
        for row in lean("files", cap, fuel, *paths[start:start + 200]):
            if "file" in row:
                verdicts[row["file"]] = (row["verdict"], row["reason"])
                calls[row["file"]] = []
                continue
            unsettled += row["status"] == "unsettled"
            if keep or row["status"] != "unsettled":
                calls[row["unit"]].append(row)
    require(set(verdicts) == set(map(str, paths)), "the reader skipped a file")
    return verdicts, calls, unsettled


def judge(oracle, paths, cap, fuel, jobs, crashes=False):
    """Reads files and compares the verdicts and all settled calls with the oracle. With `crashes`
    a file that is read and crashes the compiler is counted, and otherwise it is a mismatch. A file
    that is read and makes the compiler panic is always a mismatch, because it has no reference."""
    verdicts, calls, unsettled = read_files(paths, cap, fuel)

    def one(path):
        kind, reason = verdicts[str(path)]
        if kind == "unsupported":
            return kind, 0, 0, []
        if kind == "mismatch":
            return kind, 0, 0, [f"{path.name}: the reader contradicts itself: {reason}"]
        upstream, message = compiles(oracle, path)
        if kind == "invalid":
            # After a panic of the compiler there is no program, so the verdict is not contradicted.
            bad = []
            if upstream not in ("refused", "panicked"):
                bad = [f"{path.name}: invalid ({reason}), but compiles"]
            return kind, 0, 0, bad
        if upstream != "ok":
            fine = upstream == "warned" or (crashes and upstream == "crashed")
            bad = [] if fine else [
                f"{path.name}: read, but {upstream}: {message}"]
            return upstream, 0, 0, bad
        bad, panics = [], 0
        many = unrunnable(path.with_suffix(".json"))
        rows = [call for call in calls[str(path)] if not call["refs"] or call["name"] not in many]
        for call in rows:
            observed = run(oracle, path.with_suffix(".json"), call, "--no-gas")
            panics += observed[0] == "panic"
            if differs(call, observed):
                bad.append(f"{path.name}::{call['name']}({', '.join(call['args'])}): Lean "
                           f"{call['status']} {call['values']}, Cairo {observed[0]} {observed[1]}")
        ref_calls = sum(call["refs"] > 0 for call in rows)
        return "accepted", len(rows), panics, bad, ref_calls, len(calls[str(path)]) - len(rows)

    with ThreadPoolExecutor(jobs) as pool:
        results = list(pool.map(one, paths))
    kinds = Counter(r[0] for r in results)
    bad = [m for r in results for m in r[3]]
    direct, skipped = (sum(r[k] for r in results if len(r) > 4) for k in (4, 5))
    line = (f"{kinds['accepted']} accepted, {kinds['warned']} accepted with warnings, "
            f"{kinds['unsupported']} unsupported, {kinds['invalid']} invalid, "
            f"{kinds['crashed']} read but crash the compiler, "
            f"{len(bad)} mismatches; "
            f"{sum(r[1] for r in results)} calls, {direct} of them with `ref` parameters, "
            f"{sum(r[2] for r in results)} panics, {skipped} calls that the runner cannot show, "
            f"{unsettled} calls without a result in the fuel")
    return verdicts, line, bad


def differs(call, observed):
    return (call["status"], call["values"]) != observed


def metered_run(oracle, sierra, call, budget):
    """The ending with a gas counter, or `None` if the runner refuses the entry."""
    done = subprocess.run(
        [oracle, "run", sierra, f"--available-gas={budget}", "--entry", f"::{call['name']}",
         *(f"--arg={x}" for x in call["args"])], capture_output=True, text=True, timeout=120)
    if done.returncode and "Not enough gas to call function." in done.stderr:
        return None
    require(done.returncode == 0, f"{call['unit']}::{call['name']}: {done.stderr.strip()[:300]}")
    result = json.loads(done.stdout)
    return result["status"], result["values"]


def has_counter(oracle, sierra, call):
    """The Sierra function has a gas counter. The runner takes no budget for the others."""
    done = subprocess.run(
        [oracle, "run", sierra, f"--available-gas={SMALL}", "--entry", f"::{call['name']}",
         *(f"--arg={x}" for x in call["args"])], capture_output=True, text=True, timeout=120)
    if done.returncode == 0:
        return True
    require("expected an implicit gas result" in done.stderr,
            f"{call['unit']}::{call['name']}: {done.stderr.strip()[:300]}")
    return False


def least(low, high, holds):
    """The least number for which `holds`. It fails at `low` and holds at `high`."""
    while high - low > 1:
        middle = (low + high) // 2
        low, high = (low, middle) if holds(middle) else (middle, high)
    return high


def check_metered_call(oracle, sierra, call, rng):
    """Finds both boundaries of one call. Gives them, or the reason why the call is wrong."""
    expected = (call["status"], call["values"])

    def at(budget):
        return metered_run(oracle, sierra, call, budget)

    if call["status"] == "unsettled":
        seen = at(SMALL)
        return None if seen == OUT_OF_GAS else f"{seen} for a run without a result"
    if at(0) is not None or at(PLENTY) != expected:
        return f"budgets 0 and {PLENTY} give {at(0)} and {at(PLENTY)}"
    enter = least(0, PLENTY, lambda g: at(g) is not None)
    enough = least(enter - 1, PLENTY, lambda g: at(g) == expected)
    if enough > enter and call["sites"] == 0:
        return f"out of gas at {enough - 1}, but the run passes no gas site"
    # The search assumes this order, so it is tested at the boundaries and at random budgets.
    for low, high, wanted in ((0, enter - 1, None), (enter, enough - 1, OUT_OF_GAS),
                              (enough, PLENTY, expected)):
        for budget in {low, high, rng.randint(low, high)} if low <= high else ():
            seen = at(budget)
            if seen != wanted:
                return f"budget {budget} gives {seen}, expected {wanted}"
    return enter, enough


def check_metered(oracle, folder, paths, cap, fuel, jobs, seed):
    """Compiles accepted programs with gas withdrawal and compares their runs."""
    folder.mkdir()
    _, calls, _ = read_files(paths, cap, fuel, keep=True)

    def one(path):
        rng = random.Random(f"{seed}/{path.name}")
        sierra = folder / f"{path.stem}.json"
        done = subprocess.run([oracle, "compile", "-o", sierra, path.name], cwd=path.parent,
                              capture_output=True, text=True, timeout=300)
        require(done.returncode == 0, f"{path.name}: {done.stderr.strip()[:300]}")
        counts, bad = Counter(), []
        for call in calls[str(path)]:
            if call["refs"]:
                continue
            where = f"{path.name}::{call['name']}({', '.join(call['args'])})"
            if not has_counter(oracle, sierra, call):
                # Upstream may fold a branch and drop its gas sites. The reverse is a mistake.
                counts["folded" if call["metered"] else "plain"] += 1
                if call["status"] == "unsettled" or differs(call, run(oracle, sierra, call)):
                    bad.append(f"{where}: another result without a gas counter")
                continue
            if not call["metered"]:
                bad.append(f"{where}: Cairo has a gas counter, but Lean has no gas site")
                continue
            found = check_metered_call(oracle, sierra, call, rng)
            if isinstance(found, str):
                bad.append(f"{where}: {found}")
            elif found is None:
                counts["endless"] += 1
            else:
                counts["metered"] += 1
                counts["starved"] += found[1] > found[0]
        return counts, bad

    with ThreadPoolExecutor(jobs) as pool:
        results = list(pool.map(one, paths))
    total = sum((r[0] for r in results), Counter())
    bad = [m for r in results for m in r[1]]
    line = (f"{len(paths)} programs; {total['metered']} calls with both boundaries, "
            f"{total['starved']} of them out of gas below the second, {total['endless']} calls "
            f"without a result in the fuel out of gas, {total['plain']} calls without a gas "
            f"counter, {total['folded']} calls where only Lean has a gas site; "
            f"{len(bad)} mismatches")
    return line, bad


def check_countdown(oracle, tmp):
    """Lean puts one gas site in each round of a loop. So upstream has to charge the same amount
    for each more round, at every one of 13 starts."""
    path = tmp / "countdown.cairo"
    path.write_text("fn count(mut n: u8) -> u8 { while n != 0 { n -= 1; } n }\n", encoding="utf-8")
    subprocess.run([oracle, "compile", "-o", "countdown.json", path.name], cwd=tmp, check=True)
    needs = []
    for n in (*range(1, 12), 254, 255):
        call = {"unit": "countdown", "name": "count", "args": [str(n)], "status": "success",
                "values": ["0"], "sites": n + 1}
        found = check_metered_call(oracle, tmp / "countdown.json", call, random.Random(n))
        require(isinstance(found, tuple), f"countdown({n}): {found}")
        needs.append((n, found[1]))
    # Controls: a wrong claim about the gas sites or the result is found.
    for wrong in ({"sites": 0}, {"values": ["1"]}):
        require(isinstance(check_metered_call(oracle, tmp / "countdown.json", {**call, **wrong},
                                              random.Random(0)), str), f"{wrong} is accepted")
    price = needs[1][1] - needs[0][1]
    require(price > 0 and all(b - needs[0][1] == price * (n - 1) for n, b in needs),
            f"the countdown is not linear in its gas sites: {needs}")
    print(f"countdown: {needs[0][1]} gas for 1 round, {price} for each more, "
          f"{needs[-1][1]} for 255", flush=True)


def check_tables(oracle, tmp, jobs, show_items):
    """The programs written by hand: operations, corpus helpers and order probes."""
    rows = lean("table")
    items = [row for row in rows if "item" in row]
    calls = [row for row in rows if "unit" in row]
    require([row["gas"] for row in rows if "gas" in row] == [OUT_OF_GAS[1]],
            "Lean has another gas message")
    for row in rows:
        if "embedded" in row:
            path = CORPUS_DIR / row["embedded"] / "program.cairo"
            require(row["text"] == path.read_text(encoding="utf-8"),
                    f"SourceExamples.lean has another text than {path.relative_to(ROOT)}")
    found = check_items(items)
    if show_items:
        for (file, text), line in sorted(found.items(), key=lambda x: (x[0][0], x[1])):
            print(f"{file}:{line}: {text}")

    names = {unit: list(dict.fromkeys(c["name"] for c in calls if c["unit"] == unit))
             for unit in ("operations", "order", *CORPUS)}
    require(set(names["order"]) == set(ORDER), "the probes differ between Lean and this tool")
    texts = {
        "operations": (OPERATION_HEAD, {n: operation(n) + "\n" for n in names["operations"]}),
        "order": (ORDER_HEAD, {n: f"fn {n}(mut x: felt252) -> {out} {{ {body} }}\n"
                               for n, (out, body) in ORDER.items()}),
    }
    sources = {unit: head + "".join(fns.values()) for unit, (head, fns) in texts.items()}
    for unit in CORPUS:
        path = CORPUS_DIR / unit / "program.cairo"
        sources[unit] = path.read_text(encoding="utf-8")
        texts[unit] = (sources[unit], dict.fromkeys(names[unit], ""))
    for unit, (head, fns) in texts.items():
        (tmp / unit).mkdir()
        for name, text in fns.items():
            (tmp / unit / f"{name}.cairo").write_text(head + text, encoding="utf-8")
    read = lean("texts", tmp)
    refused = {row["file"] for row in read if row["verdict"] != "accepted"}
    require(refused == UNREAD, f"the reader refuses {sorted(refused ^ UNREAD)[:5]} unexpectedly")

    for unit, text in sources.items():
        (tmp / f"{unit}.cairo").write_text(text, encoding="utf-8")
        verdict, message = compiles(oracle, tmp / f"{unit}.cairo")
        require(verdict == "ok", f"{unit} does not compile: {message}")
    with ThreadPoolExecutor(jobs) as pool:
        observed = list(pool.map(
            lambda c: run(oracle, tmp / f"{c['unit']}.json", c, "--no-gas"), calls))
    bad = [f"{c['unit']}::{c['name']}({', '.join(c['args'])}): Lean {c['status']} {c['values']}, "
           f"Cairo {o[0]} {o[1]}" for c, o in zip(calls, observed) if differs(c, o)]
    # The comparison must notice an answer that reads tuples strictly from left to right.
    probe = next(k for k, c in enumerate(calls)
                 if c["name"] == "tuple_place" and c["args"] == ["1"])
    require(differs({**calls[probe], "values": ["1", "7"]}, observed[probe]),
            "the comparison accepts a strict tuple")
    panics = sum(status == "panic" for status, _ in observed)
    functions = {(c["unit"], c["name"]) for c in calls}
    print(f"tables: {len(calls)} calls of {len(functions)} functions, "
          f"{panics} panics, {len(found)} corelib items, {len(read) - len(refused)} texts read, "
          f"{len(bad)} mismatches", flush=True)
    return bad


def check_corpus(oracle, tmp, jobs, show):
    """Every corpus program: verdict, helpers on sampled inputs, and the pinned result of `main`."""
    pins = {}
    for line in (ROOT / "conformance/profiles/2.22.0/MANIFEST.sha256").read_text().splitlines():
        digest, name = line.split(maxsplit=1)
        pins[name] = digest
    names = {p.name for p in (ROOT / "conformance/corpus").iterdir() if p.is_dir()}
    for name in names:
        for part in ("program.cairo", "run.json"):
            digest = hashlib.sha256((CORPUS_DIR / name / part).read_bytes()).hexdigest()
            require(pins.get(f"{name}/{part}") == digest, f"{name}/{part} is not the pinned file")
    paths = []
    for source in sorted(CORPUS_DIR / name / "program.cairo" for name in names):
        paths.append(tmp / f"{source.parent.name}.cairo")
        paths[-1].write_bytes(source.read_bytes())
    verdicts, line, bad = judge(oracle, paths, 60, 4000, jobs)
    _, calls, _ = read_files([p for p in paths if verdicts[str(p)][0] == "accepted"], 1, 4000)
    for path, rows in calls.items():
        name = Path(path).stem
        pinned = json.loads((CORPUS_DIR / name / "run.json").read_text(encoding="utf-8"))
        entry = next((r for r in rows if r["name"] == "main"), None)
        require(entry is not None, f"{name}: `main` has no result in the fuel")
        if differs(entry, (pinned["status"], pinned["values"])):
            bad.append(f"{name}: `main` differs from the pinned run")
    for path, (kind, reason) in verdicts.items():
        if show or kind in ("invalid", "mismatch"):
            print(f"  {Path(path).stem}: {kind}{': ' * bool(reason)}{reason}")
        if kind == "invalid":
            bad.append(f"{Path(path).stem}: a corpus program is called invalid: {reason}")
    print(f"corpus: {line}", flush=True)
    return bad, [p for p in paths if verdicts[str(p)][0] == "accepted"]


def check_refusals(oracle, tmp, jobs):
    """Texts that only have to be refused, texts on which the compiler panics, and legal texts that
    nothing may call invalid."""
    paths = write_all(tmp / "refused", REFUSED)
    verdicts, _, bad = judge(oracle, paths, 1, 100, jobs)
    for path, text in zip(paths, REFUSED):
        if verdicts[str(path)][0] == "accepted" or compiles(oracle, path)[0] != "refused":
            bad.append(f"{text!r}: {verdicts[str(path)]}, but both sides have to refuse it")
    paths = write_all(tmp / "panics", PANICS)
    verdicts, _, _ = read_files(paths, 1, 100)
    for path, text in zip(paths, PANICS):
        found = verdicts[str(path)][0], compiles(oracle, path)[0]
        if found != ("unsupported", "panicked"):
            bad.append(f"{text!r}: {found}, expected `unsupported` and a panic of the compiler")
    paths = write_all(tmp / "legal", LEGAL)
    _, line, found = judge(oracle, paths, 60, 2000, jobs)
    for path, text in zip(paths, LEGAL):
        if compiles(oracle, path)[0] == "refused":
            found.append(f"{text!r} is not legal")
    print(f"other refusals: {len(REFUSED)} texts; panics of the compiler: {len(PANICS)} texts; "
          f"legal programs: {line}", flush=True)
    return bad + found


def write_all(folder, texts):
    folder.mkdir()
    paths = [folder / f"p{k}.cairo" for k in range(len(texts))]
    for path, text in zip(paths, texts):
        path.write_text(text, encoding="utf-8")
    return paths


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--oracle", type=Path, default=ROOT / "rs/target/release/hc-oracle")
    parser.add_argument("--items", action="store_true", help="print the corelib line of each item")
    parser.add_argument("--verdicts", action="store_true",
                        help="print the verdict on each corpus file, and generated texts that fail")
    parser.add_argument("--source-only", action="store_true", help="skip the tables")
    parser.add_argument("--quick", action="store_true",
                        help="skip the tables and use few random texts, unless a number is given")
    parser.add_argument("--programs", type=int, help="number of random programs (60)")
    parser.add_argument("--units", type=int, help="number of random declarations (200)")
    parser.add_argument("--flows", type=int, help="number of random control flows (400)")
    parser.add_argument("--opened", type=int, help="number of random open types (600)")
    parser.add_argument("--mutants", type=int, help="number of mutants (300)")
    parser.add_argument("--seed", type=int, default=0)
    args = parser.parse_args()
    for name, count, few in (("programs", 60, 6), ("units", 200, 40), ("flows", 400, 80),
                             ("opened", 600, 120), ("mutants", 300, 40)):
        if getattr(args, name) is None:
            setattr(args, name, few if args.quick else count)
    oracle = args.oracle.resolve()
    version = subprocess.check_output([oracle, "version"], text=True)
    require(VERSION in version, f"the oracle is {version.strip()}, expected {VERSION}")
    jobs = int(os.environ.get("HC_CHECK_JOBS", "2"))

    with tempfile.TemporaryDirectory() as folder:
        tmp = Path(folder)
        for part in ("tables", "corpus"):
            (tmp / part).mkdir()
        bad = []
        if not (args.source_only or args.quick):
            bad += check_tables(oracle, tmp / "tables", jobs, args.items)
        trees = lean("trees")[0]
        print(f"trees: {trees['written']} of {trees['trees']} small trees have a text, "
              "and no two have the same", flush=True)
        found, accepted = check_corpus(oracle, tmp / "corpus", jobs, args.verdicts)
        bad += found
        check_countdown(oracle, tmp)
        line, found = check_metered(oracle, tmp / "corpus_gas", accepted, 6, 4000, jobs, args.seed)
        print(f"corpus with gas: {line}", flush=True)
        bad += found

        illegal = write_all(tmp / "illegal", ILLEGAL)
        verdicts, line, found = judge(oracle, illegal, 1, 100, jobs)
        for path, text in zip(illegal, ILLEGAL):
            if verdicts[str(path)][0] != "invalid":
                found.append(f"{text!r}: {verdicts[str(path)]}, expected invalid")
        print(f"illegal programs: {line}", flush=True)
        bad += found
        bad += check_refusals(oracle, tmp, jobs)

        texts = [items(random.Random(f"{args.seed}/items/{k}")) for k in range(args.units)]
        units = write_all(tmp / "units", texts)
        verdicts, line, found = judge(oracle, units, 20, 3000, jobs)
        kinds = {kind for kind, _ in verdicts.values()}
        if args.units >= 200 and not {"accepted", "invalid"} <= kinds:
            found.append("the random declarations are all legal or all illegal")
        print(f"random declarations: {line}", flush=True)
        bad += found

        texts = [flow(random.Random(f"{args.seed}/flow/{k}")) for k in range(args.flows)]
        verdicts, line, found = judge(oracle, write_all(tmp / "flows", texts), 12, 1500, jobs,
                                      crashes=True)
        if args.flows >= 200 and not any("in the head of a `while`" in reason
                                         for _, reason in verdicts.values()):
            found.append("no random control flow jumps in the head of a loop")
        if args.flows >= 200 and not any("that never gives a value" in reason
                                         for _, reason in verdicts.values()):
            found.append("no random control flow leaves on the right side of `&&` or `||`")
        print(f"random control flow: {line}", flush=True)
        bad += found

        texts = [opened(random.Random(f"{args.seed}/opened/{k}")) for k in range(args.opened)]
        verdicts, line, found = judge(oracle, write_all(tmp / "opened", texts), 4, 400, jobs)
        # The part is useless if it only writes texts that the reader refuses, or none of them.
        reasons = Counter(kind if "not known yet" not in reason else "open"
                          for kind, reason in verdicts.values())
        if args.opened >= 100 and not (reasons["accepted"] and reasons["open"]):
            found.append(f"the random open types are one-sided: {dict(reasons)}")
        print(f"random open types: {line}", flush=True)
        bad += found

        texts = [program(random.Random(f"{args.seed}/{k}")) for k in range(args.programs)]
        generated = write_all(tmp / "generated", texts)
        verdicts, line, found = judge(oracle, generated, 8, 3000, jobs)
        found += [f"{Path(p).name}: a random program is {v}" for p, v in verdicts.items()
                  if v[0] != "accepted"]
        print(f"random programs: {line}", flush=True)
        bad += found
        line, found = check_metered(oracle, tmp / "generated_gas", generated, 2, 3000, jobs,
                                    args.seed)
        print(f"random programs with gas: {line}", flush=True)
        bad += found

        parents = [p.read_text(encoding="utf-8") for p in accepted + generated]
        rng = random.Random(f"{args.seed}/mutants")
        mutants = [mutant(rng, rng.choice(parents)) for _ in range(args.mutants)] if parents else []
        _, line, found = judge(oracle, write_all(tmp / "mutants", mutants), 4, 2000, jobs)
        print(f"mutants: {line}", flush=True)
        bad += found
        for message in bad[:20]:
            print(f"[CAIRO-SEM] {message}")
            stem = message.split(".cairo")[0]
            for kind in ("units", "flows", "opened", "generated", "mutants"):
                if (tmp / kind / f"{stem}.cairo").exists() and args.verdicts:
                    print((tmp / kind / f"{stem}.cairo").read_text(encoding="utf-8"))
    return 1 if bad else 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (ValueError, subprocess.SubprocessError, OSError) as error:
        sys.exit(f"[CAIRO-SEM] {error}")
