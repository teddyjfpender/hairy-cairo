"""Differential tests for the native Cairo frontend on generated, non-corpus programs.

Run python3 -I tools/check_native_generated.py --oracle HC_ORACLE --hs HC_HS [--rust HC].
Both compilers see the exact same freshly generated source. Every accepted case
also checks CASM parity on the native Sierra and runs both Sierra programs in the
pinned VM on boundary and seeded runtime inputs, including panic paths.
"""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
import json
import os
from pathlib import Path
import random
import subprocess
import sys
import tempfile
import textwrap

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import UPSTREAM_VERSION, sha256_file  # noqa: E402
import generated_evidence as evidence  # noqa: E402
import native_evidence  # noqa: E402
from check_sierra import casm  # noqa: E402

PRIME = 2**251 + 17 * 2**192 + 1


@dataclass(frozen=True)
class Case:
    name: str
    source: str
    inputs: tuple[tuple[int, ...], ...] = ((),)
    valid: bool = True
    oracle_diagnostic: str = "error"


def unary(*values):
    return tuple((x,) for x in dict.fromkeys(values))


def gas_cases():
    """Make both gas counters observable before and after each operation.

    The returned gas values participate in the same strict equality as all
    other outputs. Runtime inputs cover both sides of each branch and varying
    recursion depths. In unmetered builds the counters should stay at zero.
    """
    felt, small = "felt252", "u32"
    cases = (
        ("literal", "", felt, felt, "x + 1"),
        ("multiply", "", felt, felt, "x * x + x * 6 + 9"),
        ("withdraw", "", felt, felt, "{ core::gas::withdraw_gas().expect('gas'); x + 2 }"),
        ("withdraw_all", "", felt, felt,
         "{ core::gas::withdraw_gas_all(core::gas::get_builtin_costs()).expect('gas'); x + 2 }"),
        ("call", "#[inline(never)] fn square(x: felt252) -> felt252 { x*x }",
         felt, felt, "square(x) + 3"),
        ("box", "#[inline(never)] fn first(x: Box<(u32,u64)>) -> u32 { let (a,_) = x.unbox(); a }",
         small, small, "first(BoxTrait::new((x,5)))"),
        ("inline", "#[inline(always)] fn combine(a: felt252, b: felt252) -> felt252 { a*b + b }",
         felt, felt, "combine(x, 7)"),
        ("inline_small", "fn twice(x: felt252) -> felt252 { x+x }", felt, felt, "twice(x) + 2"),
        ("branch", "", felt, felt, "if x == 0 { 5 } else { 9 }"),
        ("branch_work", "", felt, felt, "if x == 0 { 5 } else { x*x + x + 9 }"),
        ("u32_add", "", small, small, "x + 1"),
        ("u32_mul", "", small, small, "x * 4"),
        ("u32_cmp", "", small, felt, "if x < 4 { 3 } else { 5 }"),
        ("cast", "", felt, small, "x.try_into().unwrap()"),
        ("cast_ok", "", small, felt, "x.into()"),
        ("cast_constant", "", small, small, "x + 0x123_felt252.try_into().unwrap()"),
        ("abs", "", felt, felt, "if x != 0 { x } else { 1 }"),
        ("range", "", small, felt, "{ let mut s=0; for i in 0..x { s += i.into(); }; s }"),
        ("while", "", small, felt, "{ let mut i=0; let mut y=0; while i<x { y+=i.into(); i+=1; }; y }"),
        ("arr", "", felt, small, "array![x,1,2].len()"),
        ("ordered_u256", "", felt, felt,
         "{ let word: u256 = x.into(); (word % 19).try_into().unwrap() }"),
        ("poseidon_update", """
            use core::poseidon::PoseidonTrait;
            use core::hash::HashStateTrait;
        """, felt, felt, "PoseidonTrait::new().update(x).update(x + 1).finalize()"),
        ("dict_squash", "use core::dict::SquashedFelt252DictTrait;", small, small,
         "{ let mut slots: Felt252Dict<u32> = Default::default(); "
         "slots.insert(1,x); slots.insert(3,2); slots.squash().into_entries().len() }"),
        ("empty_loop", "", small, small,
         "{ let mut a = array![]; let mut i = 0; while i < x { "
         "a.append(3 * i + 1); i += 1; }; a.len() }"),
        ("arr_get", "", small, felt, "*array![1,2,3,4,5,6,7,8,9,10,11].at(x)"),
        ("front_read", "#[inline(never)] fn front(a: @Array<felt252>) -> felt252 { *a.at(0) }",
         felt, felt, "front(@array![x, 7])"),
        ("rec", "fn rec(x:u32) -> felt252 { if x == 0 { 1 } else { rec(x-1) * 11 } }",
         small, felt, "rec(x)"),
        ("fib", "fn rec(x:u32,a:felt252,b:felt252) -> felt252 { if x == 0 { a } else { rec(x-1,b,a+b) } }",
         small, felt, "rec(x,0,1)"),
        ("mutual", """
            #[inline(never)] fn left(x: u32) -> felt252 { if x == 0 { 3 } else { right(x-1) } }
            #[inline(never)] fn right(x: u32) -> felt252 { if x == 0 { 4 } else { left(x-1) } }
        """, small, felt, "right(x)"),
        ("cycles", """
            #[inline(never)] fn a(x: u32) -> felt252 {
                if x == 0 { 0 } else if x < 2 { c(x-1) } else { b(x-1) }
            }
            #[inline(never)] fn b(x: u32) -> felt252 {
                if x == 0 { 1 } else if x < 3 { a(x-1) } else { c(x-1) }
            }
            #[inline(never)] fn c(x: u32) -> felt252 {
                if x == 0 { 2 } else if x < 4 { b(x-1) } else { a(x-1) }
            }
        """, small, felt, "a(x)"),
    )
    for name, prefix, arg, result, expr in cases:
        yield Case(f"gas_{name}", f"""
            use core::testing::{{get_available_gas, get_unspent_gas}};
            {prefix}
            fn main(x: {arg}) -> ({result}, u128, u128, u128, u128) {{
                let before = get_unspent_gas();
                let start = get_available_gas();
                let value = {expr};
                let after = get_unspent_gas();
                let end = get_available_gas();
                (value, before, start, after, end)
            }}
            """, unary(0, 1, 5, 12))


def generate(seed: int, target=UPSTREAM_VERSION):
    rng = random.Random(seed)
    yield Case("inline_scoped_return", """
        #[inline(always)]
        fn inner(n: felt252) -> felt252 {
            let x = match n { 0 => { return 3; }, _ => n };
            x + 1
        }
        #[inline(always)]
        fn outer(n: felt252) -> felt252 {
            let y = match n { 1 => { return 5; }, _ => inner(n) };
            y * 7
        }
        fn main() -> (felt252, felt252, felt252) { (outer(0), outer(1), outer(2)) }
    """)
    yield Case("inline_nested_literal", """
        fn first(x: felt252) -> felt252 { x + 5 }
        fn second(x: felt252) -> felt252 { x + 11 }
        fn main() -> felt252 { second(first(3)) }
    """)
    for width in (8, 16, 32, 64, 128):
        t = f"u{width}"
        hi = 2**width - 1
        pairs = ((0, 0), (0, 1), (hi, 1), (hi, hi), (hi // 2, 3),
                 (rng.randrange(hi), rng.randrange(hi) or 1))
        yield Case(f"{t}_overflow", f"""
            use core::num::traits::{{CheckedAdd, WrappingAdd, WrappingSub}};
            fn main(a: {t}, b: {t}) -> (Option<{t}>, {t}, {t}) {{
                (a.checked_add(b), a.wrapping_sub(b), a.wrapping_add(b))
            }}""", pairs)
        yield Case(f"{t}_product", f"fn main(a: {t}, b: {t}) -> {t} {{ a * b }}", pairs)
        yield Case(f"{t}_divmod", f"fn main(a: {t}, b: {t}) -> ({t}, {t}) {{ (a / b, a % b) }}", pairs)
        yield Case(f"{t}_narrow", f"""
            fn main(x: felt252) -> Option<{t}> {{ x.try_into() }}
            """, unary(0, 1, hi, hi + 1, PRIME - 1, rng.randrange(hi)))
        signed = f"i{width}"
        limit = 2**(width - 1)
        yield Case(f"{signed}_arithmetic", f"""
            fn main(raw: felt252) -> ({signed}, {signed}, {signed}) {{
                let n: {signed} = raw.try_into().unwrap();
                (n / 3, n % 3, n * -2)
            }}""", unary(0, 1, PRIME - 1, PRIME - limit, limit - 1, limit,
                           (rng.randrange(-limit, limit)) % PRIME))
        yield Case(f"{t}_step", f"""
            fn main(x: {t}) -> ({t}, {t}) {{ (x + 1, x - 1) }}
            """, unary(0, 1, hi - 1, hi))
        yield Case(f"{signed}_step", f"""
            fn main(raw: felt252) -> ({signed}, {signed}) {{
                let n: {signed} = raw.try_into().unwrap();
                (n + 1, n - 1)
            }}
            """, unary(PRIME - limit, PRIME - limit + 1, 0, limit - 2, limit - 1))
    yield from gas_cases()
    # Exercise the exact jump-table thresholds, nonmonotonic source order,
    # a sparse outlier, and capture of the original value in the fallback.
    for kind, count in (("u8", 6), ("u32", 7), ("i16", 11), ("felt252", 8), ("felt252", 9)):
        order = list(range(count))
        rng.shuffle(order)
        arms = " ".join(f"{n} => {7*n+3}," for n in order)
        yield Case(f"numeric_match_{kind}_{count}", f"""
            fn main(x: {kind}) -> {kind} {{
                match x {{ {arms} 95 => 99, other => other }}
            }}""", unary(0, 1, count//2, count-1, count, 95, 96, 127))
    yield Case("specialized_loop", """
        fn main(n: u32) -> (u32, u32) {
            let mut x: u32 = 19;
            let mut total: u32 = 0;
            for i in 0..n {
                x = (x * 37 + 11) % 7919;
                if i == 7 { break; }
                total += x;
            };
            (x, total)
        }
        """, unary(0, 1, 2, 7, 8, 31))
    yield Case("nested_initial_state", """
        fn main(goal: u32) -> (u32, u32) {
            let mut i = 2;
            loop {
                let mut j = i;
                let found = loop {
                    if j >= 9 { break false; }
                    if i * j == goal { break true; }
                    j += 1;
                };
                if found { break (i, j); }
                i += 1;
                if i == 8 { break (0, 0); }
            }
        }
        """, unary(0, 4, 6, 9, 21, 25, 49, 63, 97))
    yield Case("array_initial_state", """
        #[inline(never)]
        fn build(n: u32) -> Array<u32> {
            let mut out = array![];
            let mut i = 0;
            while i != n {
                out.append(i * 11 + 1);
                i += 1;
            };
            out
        }
        fn main(n: u32) -> (u32, u32, u32) {
            let mut left = build(n);
            let mut right = build(n + 1);
            left.append(290);
            right.append(310);
            (left.len(), *left.at(n), *right.at(n))
        }
        """, unary(0, 1, 9, 31))
    yield Case("neutral_field_effects", """
        fn advance(ref n: felt252) -> felt252 { n += 1; n }
        fn main(mut n: felt252) -> (felt252, felt252, felt252, felt252) {
            let zero: u32 = 0;
            let a = advance(ref n) * zero.into();
            let b = advance(ref n) + zero.into();
            let c = 1 * advance(ref n);
            (a, b, c, n)
        }
        """, unary(0, 1, 9, PRIME - 1))
    yield Case("specialized_mutation", """
        fn step(ref n: u32, amount: u32) { n += amount; }
        fn main(x: u32, n: u32) -> u32 {
            let mut y: u32 = 3;
            for _ in 0..n {
                y = (y * 29 + 5) % 701;
                step(ref y, x);
                y += 1;
            };
            y
        }
        """, ((0, 0), (1, 1), (2, 5), (33, 20), (2**32-1, 1)))
    yield Case("private_array_effects", """
        fn advance(ref n: felt252) -> felt252 { n += 1; n }
        fn main(mut n: felt252) -> (felt252, u32, felt252) {
            let len = array![advance(ref n), advance(ref n), n].len();
            let more = array![n, n + 1];
            let observed = more.len();
            (n, len + observed, *more.at(1))
        }
        """, unary(0, 5, PRIME - 1))
    yield Case("array_front", """
        #[inline(never)]
        fn read(words: Span<felt252>) -> (felt252, u32) {
            match words.get(0) {
                Some(boxed) => (*boxed.unbox() + *words.at(0), words.len()),
                None => (17, words.len()),
            }
        }
        fn main(x: felt252) -> (felt252, u32, felt252, u32) {
            let mut words: Array<felt252> = array![];
            if x != 0 { words.append(x); };
            let (a, n) = read(words.span());
            words.append(99);
            (a, n, *words.at(0), words.len())
        }
        """, unary(0, 1, 97, PRIME - 1))
    yield Case("empty_array_front", """
        fn main(x: felt252) -> felt252 {
            let mut words: Array<felt252> = array![];
            if x != 0 { words.append(x); };
            *words.at(0)
        }
        """, unary(0, 1, PRIME - 1))
    yield Case("fixed_span", """
        #[inline(never)]
        fn read(words: @[felt252; 3]) -> felt252 {
            let mut s = words.span();
            *s.pop_front().unwrap() + *s.at(1)
        }
        fn main(x: felt252) -> (felt252, felt252, felt252) {
            let words = [x, 7, x + 11];
            let fixed = [17, 19, 23].span();
            (read(@words), *words.span().at(1), *fixed.at(2))
        }
        """, unary(0, 1, 11, PRIME - 1))
    yield Case("fixed_span_box", """
        fn main(x: u32) -> (u32, u32) {
            let words = BoxTrait::new(@[x, 7_u32, x]);
            let s = (@words).span();
            (*s.at(0), *s.at(1))
        }
        """, unary(0, 7, 65536, 2**32 - 1))
    yield Case("fixed_span_empty", """
        fn main() -> u32 {
            let words: [felt252; 0] = [];
            words.span().len()
        }
        """, ((),))
    yield Case("fixed_repeat_once", """
        #[inline(never)]
        fn advance(ref x: felt252) -> felt252 { x += 1; x }
        fn main(mut x: felt252) -> (felt252, felt252, felt252, felt252) {
            let [a, b, c] = [advance(ref x); 3];
            (x, a, b, c)
        }
        """, unary(0, 37, PRIME - 1))
    yield Case("fixed_repeat_one_linear", """
        fn main(x: u64) -> u64 {
            let [words] = [array![x]; 1];
            *words.at(0)
        }
        """, unary(0, 37, 2**64 - 1))
    yield Case("fixed_span_linear", """
        fn main(x: felt252) -> (u32, felt252, felt252) {
            let words = [array![x, 7], array![x + 11]];
            let s = words.span();
            let n = s.len();
            let a = *s.at(0).at(0);
            let [_, last] = words;
            (n, a, *last.at(0))
        }
        """, unary(0, 13, PRIME - 1))
    bounded_header = """
        #[feature("bounded-int-utils")]
        use core::internal::bounded_int::{BoundedInt, DivRemHelper, div_rem, upcast};
        impl Divide of DivRemHelper<u32, BoundedInt<512,512>> {
            type DivT = BoundedInt<0,8388607>;
            type RemT = BoundedInt<0,511>;
        }
        """
    yield Case("bounded_divrem_constant", bounded_header + """
        fn main() -> (u32,u32) {
            let rhs: NonZero<BoundedInt<512,512>> = 512;
            let (q,r) = div_rem(1234567_u32, rhs);
            (upcast(q), upcast(r))
        }
        """)
    yield Case("bounded_divrem_mutated", bounded_header + """
        #[inline(never)]
        fn write(ref value: u32, input: u32) { value = input; }
        fn main(input: u32) -> (u32,u32) {
            let mut value = 1234567_u32;
            let rhs: NonZero<BoundedInt<512,512>> = 512;
            write(ref value, input);
            let (q,r) = div_rem(value, rhs);
            (upcast(q), upcast(r))
        }
        """, unary(0, 511, 512, 1234567, 2**32 - 1))
    yield Case("bounded_divrem_conditional", bounded_header + """
        fn main(input: u32) -> (u32,u32) {
            let mut value = 1234567_u32;
            if input < 800 { value = input; }
            let (q,r) = div_rem::<u32, BoundedInt<512,512>>(value, 512);
            (upcast(q), upcast(r))
        }
        """, unary(0, 511, 799, 800, 2**32 - 1))
    divisor = 19
    yield Case("bounded_divrem", f"""
        #[feature("bounded-int-utils")]
        use core::internal::bounded_int::{{BoundedInt, DivRemHelper, UnitInt, div_rem, upcast}};
        impl Divide of DivRemHelper<u16, UnitInt<{divisor}>> {{
            type DivT = BoundedInt<0, {65535 // divisor}>;
            type RemT = BoundedInt<0, {divisor - 1}>;
        }}
        fn main(x: u16) -> (u16, u8) {{
            let (q,r) = div_rem::<u16, UnitInt<{divisor}>>(x, {divisor});
            (upcast(q), upcast(r))
        }}
        """, unary(0, 1, divisor - 1, divisor, 65535))
    mask = 2**128 - 1
    for op, symbol in (("add", "+"), ("sub", "-")):
        yield Case(f"u256_unit_{op}", f"""
            fn main(lo: u128, hi: u128) -> u256 {{
                u256 {{ low: lo, high: hi }} {symbol} 1
            }}
            """, ((0, 0), (1, 0), (mask, 0), (0, 1), (mask, 1), (0, mask), (mask, mask)))
    yield Case("u256_projection", """
        fn main(lo: u128, hi: u128) -> u256 {
            let x = u256 { low: lo, high: hi };
            x + (x & 7) + (x & 255)
        }
        """, ((0, 0), (7, 1), (mask, 0), (mask, mask), (mask - 2, mask)))
    yield Case("u256_limb_order", """
        fn main(a: u128, b: u128, c: u128, d: u128) -> (u32, u32, u32, u32, u32) {
            let x = u256 { low: a, high: b };
            let y = u256 { low: c, high: d };
            (if x < y { 1 } else { 0 }, if x > y { 1 } else { 0 },
             if x <= y { 1 } else { 0 }, if x >= y { 1 } else { 0 },
             if x != 0 && y == 0 { 1 } else { 0 })
        }
        """, ((0, 0, 0, 0), (0, 1, mask, 0), (mask, 0, 0, 1), (2, 7, 3, 7),
               (1, 1, 1, 1), (0, 1, 0, 0), (mask, 0, 0, 0), (mask, mask, mask, mask)))
    yield Case("literal_try", f"""
        fn main() -> (Option<u8>, i8, Option<i8>, Option<i8>, Option<u128>, i128) {{
            (256_felt252.try_into(), (-128_felt252).try_into().unwrap(),
             {PRIME - 1}_felt252.try_into(), (-129_felt252).try_into(), (-1_felt252).try_into(),
             (-{2**127}_felt252).try_into().unwrap())
        }}
        """, ((),))
    yield Case("literal_address", f"""
        use starknet::{{ContractAddress, ClassHash}};
        fn main() -> (ContractAddress, Option<ContractAddress>, ClassHash, Option<ClassHash>) {{
            ({2**251 - 1}_felt252.try_into().unwrap(), {2**251}_felt252.try_into(),
             7_felt252.try_into().unwrap(), (-1_felt252).try_into())
        }}
        """, ((),))
    yield Case("literal_address_failure", f"""
        fn main() -> starknet::ContractAddress {{ {2**251}_felt252.try_into().unwrap() }}
        """, ((),))
    limbs = (
        (0, 0, 0, 0), (0, 0, mask, mask), (1, 0, mask, mask), (mask, 0, 1, 0),
        (mask, mask, 1, 0), (1, mask, 1, 1), (0, 1, 0, 1), (0, 1, mask, 0),
        (mask, mask, mask, mask), (mask, 1, mask, 0), (1, 1, mask, 0),
        (mask, 0, 1, 1), (mask, 0, 2, 1), (2**64, 2**64, 2**64, 0),
    ) + tuple(tuple(rng.getrandbits(128) for _ in range(4)) for _ in range(2))
    for op in ("add", "sub", "mul"):
        method = op.title()
        yield Case(f"u256_limbs_{op}", f"""
            use core::num::traits::{{Checked{method}, Overflowing{method}, Wrapping{method}}};
            fn main(a: u128, b: u128, c: u128, d: u128) -> (Option<u256>, (u256, bool), u256) {{
                let lhs = u256 {{ low: a, high: b }};
                let rhs = u256 {{ low: c, high: d }};
                (lhs.checked_{op}(rhs), lhs.overflowing_{op}(rhs), lhs.wrapping_{op}(rhs))
            }}""", limbs)
        symbol = {"add": "+", "sub": "-", "mul": "*"}[op]
        yield Case(f"u256_panic_{op}", f"""
            fn main(a: u128, b: u128, c: u128, d: u128) -> u256 {{
                let lhs = u256 {{ low: a, high: b }};
                let rhs = u256 {{ low: c, high: d }};
                lhs {symbol} rhs
            }}""", limbs)
    yield Case("relay_checked_limbs", """
        use core::num::traits::{CheckedAdd, CheckedSub};
        fn main(a: u128, b: u128, c: u128, d: u128) -> Option<u256> {
            let x = u256 { low: a, high: b };
            let y = u256 { low: c, high: d };
            let total = x.checked_add(y)?;
            total.checked_sub(x)
        }""", limbs)
    yield Case("relay_nested_arms", """
        fn main(x: u32, y: felt252) -> (u32, felt252) {
            let mut z = y;
            let v = if x == 0 {
                z += 3;
                None
            } else if x == 1 {
                z += 4;
                Some(y + 9)
            } else {
                z *= y;
                Some(y - 1)
            };
            match v { Some(a) => (x + 1, a + z), None => (x, z) }
        }""", ((0, 8), (1, 9), (2, 7), (3, PRIME - 1), (2**32 - 1, 13)))
    yield Case("u256_mulmod", """
        use core::math::u256_mul_mod_n;
        fn main(x: u128, y: u128) -> u256 {
            let a = u256 { low: x, high: y };
            let b = u256 { low: y, high: x };
            let m: u256 = 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff1;
            u256_mul_mod_n(a, b, m.try_into().unwrap())
        }
        """, ((0, 0), (0, 1), (1, 7), (2**128-1, 2**128-1), (2**127, 2**128-5)))
    yield Case("signed_range", """
        fn main(low: felt252, high: felt252) -> felt252 {
            let a: i16 = low.try_into().unwrap();
            let b: i16 = high.try_into().unwrap();
            let mut result = 0;
            for i in a..b { result = result * 5 + i.into(); };
            result
        }
        """, ((0, 0), (3, 1), (PRIME-4, 4), (PRIME-32768, PRIME-32766), (32764, 32767)))
    for i in range(3):
        step, limit, radix = rng.randrange(2, 6), rng.randrange(10, 21), rng.randrange(2, 31)
        inputs = unary(0, 1, step - 1, step, limit, limit + 1, limit * 3)
        yield Case(f"loop_{i}", f"""
            fn fold(ref hash: felt252, n: u32) -> bool {{
                for i in 0..n {{
                    if i == {limit} {{ return false; }}
                    if i % {step} == 1 {{ continue; }}
                    hash = hash * {radix} + i.into();
                }};
                true
            }}
            fn main(n: u32) -> (bool, felt252) {{
                let mut hash = 1;
                let ok = fold(ref hash, n);
                (ok, hash)
            }}""", inputs)
        yield Case(f"recursion_{i}", f"""
            fn even(n: u32) -> felt252 {{
                if n == 0 {{ 1 }} else {{ odd(n - 1) * {radix} }}
            }}
            fn odd(n: u32) -> felt252 {{
                if n == 0 {{ 0 }} else {{ even(n - 1) + {step} }}
            }}
            fn main(n: u32) -> felt252 {{ even(n) }}
            """, inputs)
        yield Case(f"option_{i}", f"""
            fn consume(ref it: Span<u32>) -> Option<u32> {{
                let mut sum = 0;
                for _ in 0_u32..{step} {{ sum += *it.pop_front()?; }};
                Some(sum)
            }}
            fn main(n: u32) -> (Option<u32>, u32) {{
                let mut a = array![];
                for i in 0..n {{ a.append(i); }};
                let mut it = a.span();
                let x = consume(ref it);
                (x, it.len())
            }}""", inputs)
    yield Case("enum_generic", """
        #[derive(Copy, Drop)] enum Choice<T> { First: T, Both: (T, T), Neither }
        fn value<T, +Copy<T>, +Drop<T>>(c: @Choice<T>) -> Option<T> {
            match c {
                Choice::First(x) => Some(*x),
                Choice::Both((_, y)) => Some(*y),
                Choice::Neither => None,
            }
        }
        fn main(x: u32) -> (Option<u32>, Option<felt252>) {
            let a = if x < 10 { Choice::First(x) } else { Choice::Both((x, 1)) };
            let b = if x == 0 { Choice::Neither } else { Choice::First('present') };
            (value(@a), value(@b))
        }""", unary(0, 1, 9, 10, 2**32 - 1))
    yield Case("serde_nested", """
        #[derive(Drop, Serde, PartialEq)]
        struct Batch { tag: u64, values: Array<Option<u128>> }
        fn main(x: u64) -> (u32, bool, bool) {
            let b = Batch { tag: x, values: array![None, Some(x.into()), Some(13)] };
            let mut data = array![];
            b.serialize(ref data);
            let mut it = data.span();
            let y: Batch = Serde::deserialize(ref it).unwrap();
            (data.len(), @b == @y, it.is_empty())
        }""", unary(0, 1, 2**64 - 1))
    yield Case("serde_malformed", """
        #[derive(Drop, Serde)] enum Value { Byte: u8, List: Array<u32>, Empty }
        fn main(tag: felt252, size: felt252) -> (bool, u32) {
            let mut words = array![tag, size, 12, 13].span();
            let v = Serde::<Value>::deserialize(ref words);
            (v.is_some(), words.len())
        }""", ((0, 1), (0, 257), (1, 0), (1, 1), (1, 2), (1, 4), (1, PRIME - 1), (2, 0), (3, 1)))
    yield Case("aliased_ref", """
        fn set(ref x: u32, ref y: u32) { x += 2; y += 1; }
        fn main(mut n: u32) -> u32 { set(ref n, ref n); n }
        """, unary(0, 42, 2**32 - 3, 2**32 - 2))
    yield Case("span_malformed", """
        fn main(n: felt252) -> (bool, u32) {
            let mut words = array![n, 0, 1].span();
            let v = Serde::<Span<felt252>>::deserialize(ref words);
            (v.is_some(), words.len())
        }""", unary(0, 1, 2, 3, 2**32 - 1, 2**32, PRIME - 1))
    # Read *again* after failure. The specialized felt span decoder advances
    # past a bad length but never consumes a partial slice. The generic reader
    # for other element types advances through the first bad element.
    yield Case("serde_felt_cursor", """
        #[derive(Drop, Serde)] struct Packet { data: Span<felt252>, end: u8 }
        fn main(size: felt252, tag: felt252) -> (bool, u32, Option<felt252>) {
            let mut words = array![size, 7, tag, 19].span();
            let item = Serde::<Packet>::deserialize(ref words);
            let remaining = words.len();
            (item.is_some(), remaining, Serde::<felt252>::deserialize(ref words))
        }""", ((0, 3), (1, 255), (1, 256), (2, 256), (3, 1), (4, 1), (2**32, 1)))
    yield Case("serde_typed_cursor", """
        #[derive(Drop, Serde)] struct Packet { data: Span<u8>, end: u8 }
        fn main(size: felt252, tag: felt252) -> (bool, u32, Option<felt252>) {
            let mut words = array![size, 7, tag, 19].span();
            let item = Serde::<Packet>::deserialize(ref words);
            let remaining = words.len();
            (item.is_some(), remaining, Serde::<felt252>::deserialize(ref words))
        }""", ((0, 3), (1, 255), (1, 256), (2, 256), (3, 1), (4, 1), (2**32, 1)))
    yield Case("box_project", """
        #[inline(never)]
        fn take(pair: Box<(felt252, u64, felt252)>) -> Box<u64> {
            let (_, x, _) = pair.unbox();
            BoxTrait::new(x)
        }
        fn main(n: u64) -> u64 { take(BoxTrait::new((3, n, 8))).unbox() }
        """, unary(0, 1, 2**64 - 1))
    yield Case("format_panic", """
        fn main(x: u64) -> u64 {
            if x > 99 { panic!("bad {} ({:x})", x, x); }
            x * 3
        }""", unary(0, 99, 100, 65539, 2**64 - 1))
    for bits in (8, 16, 32, 64, 128):
        yield Case(f"format_radix_u{bits}", f"""
            fn main(x: u{bits}) {{
                panic!("{{}}|{{:x}}|{{:?}}", x, x, x);
            }}""", unary(0, 9, 10, 15, 16, 100, 2**bits - 1))
    yield Case("format_signed", """
        fn main(x: felt252) {
            let n: i128 = x.try_into().unwrap();
            panic!("{}: {}", n, n < 0);
        }""", unary(0, 7, PRIME - 19, PRIME - 2**127))
    yield Case("format_wide", """
        fn main(lo: u128, hi: u128) {
            let n = u256 { low: lo, high: hi };
            panic!("decimal {} hex {:x}", n, n);
        }""", ((0, 0), (mask, 0), (0, 1), (1, 1), (mask, mask)))
    yield Case("format_long", """
        fn main(x: u64, y: u128) {
            panic!("abcdefghijklmnopqrstuvwxyz {:?} 1234567890123456789012345678901 {}", x, y);
        }""", ((0, 0), (7, 123), (2**64 - 1, mask)))
    yield Case("append_word", """
        fn main(word: felt252, count: usize) {
            let mut value: ByteArray = "0123456789ABCDEFGHIJKLM";
            value.append_word(word, count);
            panic!("{}", value);
        }""", tuple((2**(8*n) - 1, n) for n in (0, 1, 7, 8, 9, 15, 16, 22, 30, 31))
                 + ((0, 32), (0, 2**32 - 1)))
    yield Case("bytearray_pending_decode", """
        fn main(word: felt252, len: felt252) -> (bool, usize) {
            let mut s = array![0, word, len, 7].span();
            let value = Serde::<ByteArray>::deserialize(ref s);
            (value.is_some(), s.len())
        }""", ((0, 0), (1, 0), (255, 1), (256, 1), (65535, 2), (65536, 2),
               (2**240-1, 30), (2**240, 30), (1, 31), (1, PRIME-1), (PRIME-1, 30)))
    yield Case("bytearray_pending_data", """
        fn main(first: felt252, word: felt252) -> (bool, usize) {
            let mut s = array![1, first, word, 2, 7].span();
            let value = Serde::<ByteArray>::deserialize(ref s);
            (value.is_some(), s.len())
        }""", ((0, 0), (2**248-1, 65535), (2**248, 2), (PRIME-1, 0), (0, 65536)))
    yield Case("bytearray_index_extreme", """
        fn main(i: u32) -> Option<u8> {
            let text: ByteArray = "ABCDEFGHIJKLMNOPQRSTUVWXYZ123456789";
            text.at(i)
        }""", unary(0, 1, 30, 31, 32, 34, 35, 36, 2**32-1))
    yield Case("bytearray_loop_entry", """
        fn main(n: u32) -> (u32, u8) {
            let mut text: ByteArray = "abcd";
            let mut i = 0;
            while i < n {
                text.append_byte((i % 26).try_into().unwrap());
                i += 1;
            };
            (text.len(), text[0])
        }""", unary(0, 1, 26, 27, 28, 58, 59))
    yield Case("bytearray_join", """
        fn main(n: usize) -> (bool, bool, usize, u8, u8) {
            let mut left: ByteArray = "xyz";
            for i in 0..n { left.append_byte((i + 1).try_into().unwrap()); };
            let right: ByteArray = "abcdefghijklmnopqrstuvwxyz0123456789";
            let joined = ByteArrayTrait::concat(@left, @right);
            let via_add = left.clone() + right.clone();
            left += right;
            (joined == left, via_add != joined, left.len(), left[n+3], left[n+38])
        }""", unary(0, 1, 15, 26, 27, 28, 29, 31, 62))
    yield Case("bytearray_copy", """
        fn main(n: usize) {
            let mut msg: ByteArray = "ABCDEFGHIJKLMNOPQRSTUVWXYZ";
            for i in 0..n { msg.append_byte((i + 61).try_into().unwrap()); };
            let snapshot = @msg;
            msg.append(snapshot);
            let reverse = msg.rev();
            panic!("{} or {}", msg, reverse);
        }""", unary(0, 5, 6, 35))
    for bits in (256, 512):
        width = bits // 8
        boundary = bits // 4 - bits // 32
        yield Case(f"sha{bits}_bytes", f"""
            fn main(n: usize) -> [u{width}; 8] {{
                let mut msg: ByteArray = "";
                for i in 0..n {{
                    let byte: u8 = ((i * 137 + 53) % 256).try_into().unwrap();
                    msg.append_byte(byte);
                }};
                core::sha{bits}::compute_sha{bits}_byte_array(@msg)
            }}""", unary(0, 1, 3, 4, 7, 8, 15, 16, 17, 30, 31, 32, 46, 47, 48,
                         61, 62, 63, 64, boundary - 1, boundary, boundary + 1, 127, 128, 129))
    yield Case("keccak_words", """
        fn main(n: u32, tail: u64, count: usize) -> (u256, u32, u64, u64) {
            let mut words: Array<u64> = Default::default();
            for word in 0..n { words.append(word.into()); };
            let value = core::keccak::cairo_keccak(ref words, tail, count);
            (value, words.len(), *words.at(n), *words.at(words.len() - 1))
        }""", tuple((16, 2**64-1, i) for i in range(9))
                 + ((0, 7, 1), (1, 0, 0), (15, 2**64-1, 7), (17, 0, 3),
                    (31, 256, 2), (33, 255, 7), (3, 1, 2**32-1)))
    yield Case("keccak_bytes", """
        fn main(n: u32) -> u256 {
            let mut data: ByteArray = Default::default();
            for i in 0..n { data.append_byte((i + 1).try_into().unwrap()); };
            core::keccak::compute_keccak_byte_array(@data)
        }""", unary(0, 1, 7, 8, 9, 30, 31, 32, 62, 127, 135, 136, 137))
    yield Case("keccak_endian", """
        fn main(low: u128, high: u128) -> (u256, u256) {
            let words = array![u256 { low, high }, 0x0123456789abcdef].span();
            (core::keccak::keccak_u256s_be_inputs(words),
             core::keccak::keccak_u256s_le_inputs(words))
        }""", ((0, 0), (1, 2), (2**64, 2**64 - 1), (mask, mask)))
    yield Case("keccak_without_ref", """
        fn main() -> u256 {
            let words: Array<u64> = Default::default();
            core::keccak::cairo_keccak(words, 0, 0)
        }""", (), False)
    # Exercise both packing widths, the 31-byte ByteArray word boundary and
    # the first input requiring an additional block for the SHA-2 length.
    for bits, width, lengths in (
        (256, 32, (0, 1, 3, 4, 30, 31, 32, 55, 56, 64)),
        (512, 64, (0, 1, 7, 8, 30, 31, 32, 111, 112, 128)),
    ):
        yield Case(f"sha{bits}_bytes_incrementing", f"""
            fn main(n: u32) -> [u{width}; 8] {{
                let mut data: ByteArray = Default::default();
                for i in 0..n {{ data.append_byte((i + 1).try_into().unwrap()); }};
                core::sha{bits}::compute_sha{bits}_byte_array(@data)
            }}""", unary(*lengths))
    yield Case("sha256_tail", """
        fn main(last: u32, len: usize) -> [u32; 8] {
            let words = array![0xdead_beef_u32, 0x12345678];
            core::sha256::compute_sha256_u32_array(words, last, len)
        }""", tuple((2**32 - 1, n) for n in range(5)) + ((0, 2), (0xaabbcc, 3)))
    yield Case("sha256_bounded", """
        fn main(last: u32) -> [u32; 8] {
            let len: core::sha256::u2 = 2;
            core::sha256::compute_sha256_u32_array_safe(array![], last, len)
        }""", unary(0, 0x1234, 2**32 - 1))
    yield Case("sha512_tail", """
        fn main(last: u64) -> [u64; 8] {
            let len: core::sha512::u3 = 7;
            core::sha512::compute_sha512_u64_array(array![0xdeadbeef], last, len)
        }""", unary(0, 0x1234, 2**64 - 1))
    yield Case("multi_pop_both", """
        fn main(n: usize) -> (u32, usize) {
            let mut a = array![];
            for i in 0..n { a.append(i); };
            let mut s = a.span();
            let x = match s.multi_pop_front::<2>() {
                Some(b) => { let [v, w] = (*b).unbox(); 10 * v + w },
                None => 100,
            };
            let y = match s.multi_pop_back::<3>() {
                Some(b) => { let [p, _, q] = (*b).unbox(); 3 * p + q },
                None => 17,
            };
            (x + y, s.len())
        }""", unary(0, 1, 2, 3, 4, 5, 6, 12))
    yield Case("narrow_division", """
        fn main(a: u128, b: u32) -> (u8, u16, u8, u8) {
            let last = (a % 256).try_into().unwrap();
            let top = (b / 65536).try_into().unwrap();
            let zero = (b % 1).try_into().unwrap();
            let checked = (b % 257).try_into().unwrap();
            (last, top, zero, checked)
        }""", ((0, 0), (255, 1), (256, 256), (mask, 65536), (mask, 2**32 - 1)))
    yield Case("short_circuit", """
        fn bump(ref n: u32) -> bool { n += 1; n < 7 }
        fn main(mut n: u32) -> (bool, bool, u32) {
            let a = n < 4 && bump(ref n);
            let b = n < 2 || bump(ref n);
            (a, b, n)
        }""", unary(0, 1, 2, 3, 4, 6, 8, 2**32 - 1))
    yield Case("condition_writes", """
        #[inline(never)]
        fn advance(ref n: u32, limit: u32) -> bool { n += 1; n <= limit }
        fn main(mut n: u32) -> (u32, felt252) {
            let y = if (n > 0 && advance(ref n, 4)) || (n < 9 && advance(ref n, 7)) {
                13
            } else {
                97
            };
            (n, y)
        }""", unary(0, 1, 3, 4, 5, 7, 8, 9, 2**32 - 1))
    yield Case("condition_consume", """
        fn main(x: u32) -> (u32, u32) {
            let mut a = array![x, 4, 5];
            if x > 1 && a.pop_front().unwrap() < 7 && a.pop_front().unwrap() == 4 {
                a.append(12);
            } else {
                a.append(81);
            }
            (*a.at(0), a.len())
        }""", unary(0, 1, 2, 4, 6, 8, 2**32 - 1))
    yield Case("condition_loop", """
        fn main(n: u32) -> (u32, u32) {
            let mut a = array![3_u32, 4, 5, 7];
            let mut k = 0;
            while k < n && !a.is_empty() && a.pop_front().unwrap() != n {
                k += 1;
            };
            (k, a.len())
        }""", unary(0, 1, 2, 3, 4, 5, 6, 7, 255))
    yield Case("condition_early_exit", """
        fn main(x: u32) -> u32 {
            if x == 0 || ({ if x == 1 { return 19; } x < 8 }) {
                102
            } else {
                114
            }
        }""", unary(0, 1, 2, 7, 8, 9))
    yield Case("dictionary", """
        use core::dict::Felt252Dict;
        fn main(k: felt252, v: u64) -> u64 {
            let mut balances: Felt252Dict<u64> = Default::default();
            balances.insert(k, v);
            balances.insert(k + 1, balances.get(k) + 1);
            balances.get(k + 1)
        }""", ((0, 0), (PRIME - 1, 15), (9, 2**64 - 1)))
    yield Case("dict_nullable", """
        use core::nullable::{FromNullableResult, match_nullable};

        fn read(v: Nullable<u32>) -> u32 {
            match match_nullable(v) {
                FromNullableResult::Null => 99,
                FromNullableResult::NotNull(value) => value.unbox(),
            }
        }
        fn main(k: felt252, x: u32) -> (u32, u32, u32) {
            let mut slots: Felt252Dict<Nullable<u32>> = Default::default();
            slots.insert(k, NullableTrait::new(x));
            let old = read(slots.get(k));
            let missing = read(slots.get(k + 1));
            slots.insert(k, Default::default());
            (old, missing, read(slots.get(k)))
        }""", ((0, 0), (1, 9), (PRIME - 1, 2**32 - 1)))
    yield Case("dict_nullable_entry", """
        use core::dict::Felt252DictEntryTrait;
        fn main(x: u32) -> u32 {
            let mut slots: Felt252Dict<Nullable<u32>> = Default::default();
            slots.insert(1, NullableTrait::new(x));
            let (entry, old) = slots.entry(1);
            let n = old.deref() + 1;
            slots = entry.finalize(NullableTrait::new(n));
            slots.get(1).deref()
        }""", unary(0, 1, 7, 2**32 - 1))
    yield Case("dict_nullable_cleanup", """
        fn main(x: u32) -> u32 {
            let mut slots: Felt252Dict<Nullable<u32>> = Default::default();
            slots.insert(1, NullableTrait::new(x));
            let (_, old) = slots.entry(1);
            old.deref()
        }""", unary(0, 7, 2**32 - 1))
    yield Case("dict_nullable_squash", """
        use core::dict::SquashedFelt252DictTrait;
        fn main(k: felt252) -> u32 {
            let mut slots: Felt252Dict<Nullable<u32>> = Default::default();
            slots.insert(1, NullableTrait::new(9));
            slots.insert(k, Default::default());
            slots.squash().into_entries().len()
        }""", unary(0, 1, 2, PRIME - 1))
    yield Case("dict_linear_payload", """
        fn main() -> u32 {
            let mut slots: Felt252Dict<Nullable<Array<u32>>> = Default::default();
            slots.insert(1, NullableTrait::new(array![1_u32]));
            77
        }""", ((),))
    yield Case("dict_linear_get", """
        fn main() -> u32 {
            let mut slots: Felt252Dict<Nullable<Array<u32>>> = Default::default();
            slots.insert(1, NullableTrait::new(array![1_u32]));
            let _ = slots.get(1);
            77
        }""", (), False)
    yield Case("dict_null_deref", """
        fn main() -> u32 {
            let missing: Nullable<u32> = Default::default();
            missing.deref()
        }""", ((),))
    yield Case("dict_ref_last", """
        fn inc(ref slots: Felt252Dict<u32>) -> u32 { slots.get(1) + 1 }
        fn main(x: u32) -> (u32, u32) {
            let mut slots: Felt252Dict<u32> = Default::default();
            slots.insert(1, x);
            let first = inc(ref slots);
            (first, slots.get(1))
        }""", unary(0, 1, 2**32 - 1))
    yield Case("dict_final_arithmetic", """
        fn main(x: u32) -> u32 {
            let mut slots: Felt252Dict<u32> = Default::default();
            slots.insert(1, x);
            slots.get(1) * 3 + 2
        }""", unary(0, 1, (2**32 - 1) // 3, 2**32 - 1))
    yield Case("dict_invalid_value", """
        fn main() {
            let mut invalid: Felt252Dict<u256> = Default::default();
            invalid.insert(1, 3);
        }""", (), False)
    yield Case("ec_state_sub", """
        use core::ec::{EcPointTrait, EcStateTrait};
        fn main(x: felt252) -> (felt252, bool) {
            let p = EcPointTrait::new_nz_from_x(x).unwrap();
            let mut state = EcStateTrait::init();
            state.sub(p);
            let neg = state.finalize_nz().unwrap();
            let mut pair = EcStateTrait::init();
            pair.add(p);
            EcStateTrait::sub(ref pair, p);
            (neg.y(), pair.finalize_nz().is_none())
        }""", unary(0, 1, 3, 9, 21, PRIME - 1))
    yield Case("ec_point_mul", """
        use core::ec::{EcPoint, EcPointTrait};
        fn main(k: felt252) -> felt252 {
            let p: EcPoint = EcPointTrait::new_nz_from_x(1).unwrap().into();
            match p.mul(k).try_into() {
                Some(nz) => nz.x(),
                None => 0,
            }
        }""", unary(0, 1, 3, 19, 2**60))
    yield Case("ec_identity", """
        use core::ec::{EcPoint, EcPointTrait};
        fn main(x: felt252) -> (felt252, felt252, bool) {
            let p: EcPoint = EcPointTrait::new_nz_from_x(x).unwrap().into();
            let z = p + (-p);
            let left: NonZero<EcPoint> = (z + p).try_into().unwrap();
            let right: NonZero<EcPoint> = (p + z).try_into().unwrap();
            let diff: Option<NonZero<EcPoint>> = (p - p).try_into();
            (left.x(), right.x(), diff.is_none())
        }""", unary(0, 1, 3, 9, 21, PRIME - 1))
    yield Case("ordered_hash", """
        use core::pedersen::pedersen;
        #[inline(never)]
        fn combine(a: felt252, b: felt252) -> felt252 {
            let wa: u256 = a.into();
            let wb: u256 = b.into();
            if wa < wb { pedersen(a,b) } else { pedersen(b,a) }
        }
        fn main(a: felt252, b: felt252) -> (felt252, felt252) {
            (combine(a,b), combine(b,a))
        }""", ((0, 0), (1, 0), (1, 2), (2**128, 1),
                (2**128+1, 2**128), (PRIME - 1, 2**128)))
    yield Case("shared_span", """
        #[inline(never)]
        fn read(mut data: Span<felt252>) -> felt252 {
            let mut acc = 0;
            while let Some(word) = data.pop_front() { acc = acc * 7 + *word; };
            acc
        }
        fn main(a: felt252, b: felt252) -> (felt252, felt252, felt252) {
            let first = read(array![a, b].span());
            let second = read(array![b, a].span());
            (first, second, read(array![a, b].span()))
        }""", ((0, 0), (1, 9), (7, PRIME - 1)))
    yield Case("span_mutated", """
        fn tick(ref n: u32) -> u32 { n += 1; n }
        fn main(mut n: u32) -> (u32, u32, u32, u32) {
            let mut first = array![n, tick(ref n)].span();
            let mut second = array![n, tick(ref n)].span();
            (*first.pop_front().unwrap(), *first.pop_front().unwrap(),
             *second.pop_front().unwrap(), *second.pop_front().unwrap())
        }""", unary(0, 7, 2**32 - 3, 2**32 - 2, 2**32 - 1))
    yield Case("poseidon_static", """
        use core::poseidon::PoseidonTrait;
        use core::hash::{HashStateTrait, HashStateExTrait};
        fn main(a: felt252, b: felt252) -> (felt252, felt252, felt252, felt252) {
            (PoseidonTrait::new().finalize(),
             PoseidonTrait::new().update(a).finalize(),
             PoseidonTrait::new().update_with(a).update_with(b).finalize(),
             PoseidonTrait::new().update(a).update(b).update(1).update(0).update(a).finalize())
        }""", ((0, 0), (1, 2), (PRIME - 1, PRIME - 2)))
    yield Case("poseidon_effects", """
        use core::poseidon::PoseidonTrait;
        use core::hash::HashStateTrait;
        fn tick(ref n: u32) -> felt252 { n += 1; n.into() }
        fn main(mut n: u32) -> (u32, felt252) {
            let out = PoseidonTrait::new()
                .update(tick(ref n)).update(tick(ref n))
                .update(tick(ref n)).update(tick(ref n)).finalize();
            (n, out)
        }""", unary(0, 9, 2**32 - 5, 2**32 - 3, 2**32 - 1))
    words = (0, 1, 2**128 - 1, 2**128, PRIME - 2, PRIME - 1, PRIME,
             PRIME + 1, PRIME + 2**128 - 1, 2**256 - 1)
    for suffix, result, tail in (("option", "Option<felt252>", ""),
                                 ("unwrap", "felt252", ".unwrap()")):
        yield Case(f"wide_modulus_{suffix}", f"""
            fn main(low: u128, high: u128) -> {result} {{
                u256 {{ low, high }}.try_into(){tail}
            }}""", tuple((x % 2**128, x // 2**128) for x in words))
    yield Case("wide_literal_division", """
        fn main(low: u128, high: u128) -> (u256, u256) {
            let n = u256 { low, high };
            (n / 18446744073709551617, n % 170141183460469231731687303715884105731)
        }""", tuple((x % 2**128, x // 2**128) for x in words))
    yield Case("wide_cast", """
        fn main(x: felt252) -> (u128, u128, Option<felt252>) {
            let y: u256 = x.into();
            (y.low, y.high, y.try_into())
        }""", unary(0, 1, 2**128 - 1, 2**128, PRIME - 1))
    yield Case("gas_costs_parameter", """
        use core::gas::{BuiltinCosts, withdraw_gas_all, get_builtin_costs};
        fn request(table: BuiltinCosts) -> Option<()> nopanic { withdraw_gas_all(table) }
        fn main() -> bool { request(get_builtin_costs()).is_some() }
        """, ((),))
    yield Case("gas_explicit_recursive", """
        fn chain(n: felt252) -> felt252 {
            if n == 0 { return 0; }
            core::gas::withdraw_gas_all(core::gas::get_builtin_costs()).expect('Out of gas');
            core::pedersen::pedersen(chain(n - 1), n)
        }
        fn main(n: felt252) -> felt252 { chain(n) }
        """, unary(0, 1, 7, 14))
    yield Case("gas_guarded_recursion", """
        use core::gas::{BuiltinCosts, withdraw_gas_all, get_builtin_costs};
        fn sum(n: felt252, table: BuiltinCosts) -> felt252 {
            if n == 0 { return 0; }
            let Some(_) = withdraw_gas_all(table) else { core::panic_with_felt252('Out of gas'); };
            n + sum(n - 1, table)
        }
        fn main(n: felt252) -> felt252 { sum(n, get_builtin_costs()) }
        """, unary(0, 1, 7, 21))
    yield Case("gas_failure_recursion", """
        fn count(n: felt252) -> felt252 {
            if n == 0 { return 0; }
            match core::gas::withdraw_gas() { Some(_) => n, None => count(n - 1) }
        }
        fn main(n: felt252) -> felt252 { count(n) }
        """, unary(0, 1, 7, 21))
    yield Case("gas_poseidon_span", """
        fn main(n: u32) -> (felt252, u128, u128) {
            let mut data: Array<felt252> = array![];
            for i in 0..n { data.append(i.into()); }
            let value = core::poseidon::poseidon_hash_span(data.span());
            (value, core::testing::get_available_gas(), core::testing::get_unspent_gas())
        }""", unary(0, 1, 2, 3, 4, 5, 16, 17))
    yield Case("legacy_checked", """
        use core::integer::{u128_checked_add, u128_checked_sub, u128_checked_mul};
        fn main(x: u128) -> Option<u128> {
            let y = u128_checked_add(x, 11)?;
            let z = u128_checked_sub(y, 30)?;
            u128_checked_mul(z, 3)
        }
        """, unary(0, 18, 19, 20, 2**127, 2**128 - 1))
    yield Case("legacy_overflow", """
        #[feature("corelib-internal-use")]
        mod arithmetic {
            pub fn checked(x: u32) -> (Result<u32, u32>, u32) nopanic {
                (core::integer::u32_overflowing_add(x, 1), core::integer::u32_wrapping_sub(x, 2))
            }
        }
        fn main(x: u32) -> (Result<u32, u32>, u32) { arithmetic::checked(x) }
        """, unary(0, 1, 2, 2**32 - 1))
    yield Case("specialize_ref", """
        fn step(ref n: u8, v: u8, factor: u8) -> u8 {
            if n == 0 {
                n = v;
                if factor == 1 { n } else { n * factor }
            } else { n += v; n + factor }
        }
        fn main(x: u8) -> (u8, u8, u8, u8) {
            let mut n = 0;
            let first = step(ref n, x, 1);
            let second = step(ref n, x, 3);
            let last = step(ref n, 1, 2);
            (first, second, last, n)
        }""", unary(0, 1, 2, 123, 126, 127, 128, 255))
    yield Case("specialize_recurrence", """
        fn series(x: felt252, n: felt252) -> felt252 {
            if n == 0 { x } else if n == 1 { x + 1 }
            else { series(x + 1, n - 1) + series(x * 3, n - 2) }
        }
        fn main(x: felt252) -> (felt252, felt252, felt252) {
            (series(x, 0), series(x, 1), series(x, 9))
        }""", unary(0, 1, 2, PRIME - 1))
    yield Case("specialize_overflow", """
        fn choose(n: u8, factor: u8, flag: felt252) -> u8 {
            if flag == 0 { n * factor } else if n == 0 { 42 } else { n + factor }
        }
        fn main(x: felt252) -> u8 {
            if x == 0 { choose(200, 2, 0) } else { choose(0, 2, x) }
        }""", unary(0, 1, PRIME - 1))
    yield Case("specialize_zero", """
        #[inline(never)]
        fn accumulate(k: u32, n: u32) -> u32 {
            let scale = |x: u32| x * k + 1;
            let mut acc = 0;
            let mut i = 0;
            while i != n {
                acc += scale(i) + k;
                i += 1;
            }
            acc
        }
        fn main(n: u32) -> u32 { accumulate(5, n) }
        """, unary(0, 1, 2, 19, 35))
    yield Case("specialize_zero_effects", """
        #[inline(never)]
        fn tick(ref x: u8) -> u8 { x += 1; x }
        fn main(mut x: u8) -> (u8, u8) {
            let y = 0 * tick(ref x) + (x + 1) * 0;
            (x, y)
        }""", unary(0, 1, 253, 254, 255))
    yield Case("specialize_continue", """
        fn main(n: u32) -> u32 {
            let mut i = 0_u32;
            let mut acc = 0_u32;
            while i < n {
                i += 1;
                if i == 2 { acc += 31; continue; }
                if i == 5 { return acc; }
                acc += i;
            };
            acc
        }""", unary(0, 1, 2, 3, 4, 5, 6, 2**32 - 1))
    yield Case("specialize_continuation", """
        use core::testing::{get_available_gas, get_unspent_gas};
        fn main() -> (u64, u128, u128) {
            let mut i: u64 = 0;
            let mut total: u64 = 0;
            while i != 25 { total += i * i; i += 1; }
            (total, get_available_gas(), get_unspent_gas())
        }""", ((),))
    yield Case("loop_reference_order", """
        #[inline(never)]
        fn odd(i: u32) -> bool { i % 2 != 0 }
        fn main(n: u32) -> (u64, u32) {
            let mut total: u64 = 0;
            let mut i = 0;
            while i != n {
                if odd(i) { total += i.into(); }
                i += 1;
            }
            (total, i)
        }""", unary(0, 1, 2, 7, 10, 31))
    yield Case("duplicated_computation", """
        fn main(x: felt252, y: felt252) -> (felt252, felt252) {
            let v = x * 23 + y;
            let first = if x == 0 { v + y } else { v * x };
            (first, v)
        }""", ((0, 8), (1, 4), (PRIME - 1, 7), (PRIME - 9, PRIME - 11)))
    yield Case("shared_projections", """
        #[derive(Copy, Drop)]
        struct Fields { a: u32, b: u32, c: u32 }
        #[inline(never)]
        fn read(x: Box<Fields>) -> (u32,u32,u32,u32) {
            let f = x.unbox();
            (f.c, f.a, f.b, f.c)
        }
        fn main(x: u32) -> (u32,u32,u32,u32) {
            read(BoxTrait::new(Fields { a: x, b: 37, c: 91 }))
        }""", unary(0, 1, 2, 2**32 - 1))
    yield Case("dominating_immediate", """
        fn main(x: felt252, b: felt252) -> felt252 {
            let a = x + 19;
            if b == 0 { a * 19 } else { a + 19 }
        }""", ((3, 0), (5, 1), (PRIME - 3, 0), (PRIME - 1, 7)))
    yield Case("sibling_immediates", """
        fn main(x: felt252, b: felt252) -> (felt252, felt252) {
            let y = if b == 0 { x * 19 } else { x + 19 };
            (y, y - 19)
        }""", ((3, 0), (5, 1), (PRIME - 3, 0), (PRIME - 1, 7)))
    yield Case("thread_match", """
        fn main(x: felt252) -> (u32, u32) {
            let mut count = 0;
            let value = match x.try_into() {
                Some(n) => {
                    let n: u32 = n;
                    if n == 0 { count += 2; 7 } else { count += 1; n }
                },
                None => { count += 3; 11 },
            };
            (value, count)
        }""", unary(0, 1, 2**32 - 1, 2**32, PRIME - 1))
    yield Case("thread_span", """
        fn main(x: u32) -> (u32, u32, u32) {
            let mut words = array![x, 7, 11];
            let mut result = 0;
            let mut i = 0;
            while i < x {
                match words.pop_front() {
                    Some(v) => { if v == 7 { result += 2; } else { result += 1; } },
                    None => { result += 9; break; },
                };
                i += 1;
            };
            (result, i, words.len())
        }""", unary(0, 1, 2, 3, 4, 7, 2**32 - 1))
    yield Case("thread_branch", """
        fn main(x: felt252) -> (felt252, u32) {
            let mut s = 0;
            let v = if x == 0 { s = 1; Some(x + 1) } else { s = 2; None };
            let y = match v { Some(n) => n + 4, None => x * x };
            (y, s)
        }""", unary(0, 1, 31, PRIME - 1))

    # A word indexes its least significant byte first. A string indexes its
    # first character first, both in complete words and the pending word.
    packed = int.from_bytes(bytes(range(1, 32)), "big")
    positions = (0, 1, 14, 15, 16, 17, 29, 30, 31, 32, 2**32 - 1)
    yield Case("bytes31_index", """
        fn main(raw: felt252, i: usize) -> (u8, u8) {
            let word: bytes31 = raw.try_into().unwrap();
            (word.at(i), word[i])
        }""", tuple((packed, i) for i in positions) + ((0x6162, 0), (0x6162, 1)))
    yield Case("bytearray_index", """
        fn main(i: usize, x: u8) -> (u8, u8, usize) {
            let mut text = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789Hello";
            text.append_byte(x);
            (text.at(i).unwrap_or(0), text[i], text.len())
        }""", tuple((i, 0xfe) for i in positions + (59, 60, 61, 62, 63, 66, 67, 68)))
    yield Case("inline_alias", """
        #[inline]
        fn mix(ref x: felt252, y: felt252, ref z: felt252) -> felt252 {
            let previous = x;
            x = y + z;
            z = previous * x;
            x - z
        }
        fn main(x: felt252, y: felt252) -> (felt252, felt252, felt252, felt252) {
            let mut a = x;
            let mut b = y;
            let p = mix(ref a, x + 3, ref b);
            let q = mix(ref b, p, ref a);
            (p, q, a, b)
        }""", ((0, 0), (7, 19), (PRIME - 1, PRIME - 2)))
    yield Case("inline_shadow", """
        #[inline(always)]
        fn rotate<T>(pair: (T, T)) -> (T, T) {
            let (a, b) = pair;
            (b, a)
        }
        fn main(a: u32, b: u32) -> (u32, u32, u32) {
            let (x, y) = rotate((a, b));
            let (a, y) = rotate((y, a + x));
            (a, y, x)
        }""", ((0, 0), (3, 9), (2**32 - 1, 1), (2**32 - 2, 1)))
    yield Case("inline_control", """
        #[inline(always)]
        fn shift(x: u8) -> u8 {
            if x == 0 { return 53; } else { x + 1 }
        }
        #[inline]
        fn outer(x: u8) -> u8 { shift(x) + shift(x / 2) }
        fn main(x: u8) -> (u8, u8) { (outer(x), shift(0)) }
        """, unary(0, 1, 2, 100, 169, 170, 254, 255))
    yield Case("inline_move", """
        #[inline(always)]
        fn push(ref values: Array<u32>, x: u32) { values.append(x + 1); }
        fn main(x: u32) -> (u32, u32) {
            let mut values = array![];
            push(ref values, 2);
            push(ref values, x);
            (*values.at(0), *values.at(1))
        }""", unary(0, 1, 3, 2**32 - 2, 2**32 - 1))
    yield Case("static_box_mix", """
        #[derive(Drop)]
        enum Num { Small: u16, Pair: (u8, u64), Zero }
        #[inline(never)]
        fn get(x: Box<Num>) -> u64 {
            match x.unbox() {
                Num::Small(n) => n.into(),
                Num::Pair(pair) => { let (a, b) = pair; a.into() + b },
                Num::Zero => 0,
            }
        }
        fn main(x: u64) -> (u64, u64, u64, u64) {
            let b = BoxTrait::new((x, x + 1));
            let (first, second) = b.unbox();
            (get(BoxTrait::new(Num::Small(7))), get(BoxTrait::new(Num::Pair((1, 55)))),
             get(BoxTrait::new(Num::Zero)), second - first)
        }""", unary(0, 1, 100, 2**64 - 1))
    yield Case("m31_constants", """
        use core::qm31::{QM31Trait, m31, m31_ops, qm31_const};
        fn main() -> (m31, m31, m31, m31) {
            let [a, b, c, d] = qm31_const::<6, 3, 17, 30>().unpack();
            (m31_ops::add(a, 5), m31_ops::sub(b, 7), m31_ops::mul(c, 9), m31_ops::div(d, 11))
        }""")
    yield Case("qm31_constants", """
        use core::qm31::{QM31Trait, m31, qm31_const};
        fn main() -> [m31; 4] {
            let a = qm31_const::<6, 3, 17, 30>();
            let b = qm31_const::<29, 7, 23, 37>();
            (((a + b) * a - b) / a).unpack()
        }""")
    guarantees = """
        extern type BoundedIntGuarantee<const MIN: felt252, const MAX: felt252>;
        type R = BoundedIntGuarantee<0, 0xffffffff>;
        extern fn u128_to_u32_guarantees(value: u128) -> (R, R, R, R) nopanic;
        extern fn bounded_int_guarantee_verify<const MIN: felt252, const MAX: felt252>(
            guarantee: BoundedIntGuarantee<MIN, MAX>,
        ) implicits(RangeCheck) nopanic;

        fn main(x: u128) {
            let (a, b, c, d) = u128_to_u32_guarantees(x);
            bounded_int_guarantee_verify(b);
            bounded_int_guarantee_verify(d);
            bounded_int_guarantee_verify(a);
            bounded_int_guarantee_verify(c);
        }"""
    if target == "2.22.0":
        guarantees = guarantees.replace("extern ", "#[allow(extern_outside_corelib)] extern ")
    yield Case("consume_guarantees", guarantees, unary(0, 1, 2**64, 2**128 - 1))
    yield Case("duplicate_guarantee", guarantees.replace(
        "bounded_int_guarantee_verify(c);",
        "bounded_int_guarantee_verify(c); bounded_int_guarantee_verify(a);"), (), False)
    yield Case("missing_guarantee", guarantees.replace(
        "bounded_int_guarantee_verify(c);", "let _ = c;"), (), False)
    yield Case("constant_call_prefix", """
        #[inline(never)]
        fn step(x: u32, delta: u32) -> u32 { x + delta }
        #[inline(never)]
        fn mix(x: u32, y: u32, z: u32) -> u32 { x * y + z }
        fn main(seed: u32) -> (u32, u32) {
            let x = mix(3, 5, step(seed, 2));
            (step(step(x, 1), 11), mix(7, x, step(seed, 3)))
        }""", unary(0, 1, 32, 2**32 - 32, 2**32 - 1))
    # A tuple reads its places after all members have run. Calls, operators,
    # struct literals and array! read each operand at once.
    order = """
        #[derive(Copy, Drop)]
        struct S { a: felt252, b: felt252 }
        #[inline(always)]
        fn g(ref y: felt252) -> felt252 { y += 1; y }
        #[inline(never)]
        fn h(ref y: felt252) -> felt252 { y *= 2; y }
        fn digits(a: felt252, b: felt252, c: felt252) -> felt252 { a * 100 + b * 10 + c }
        """
    for name, result, body in (
        ("tuple", "(felt252, (felt252, (felt252, felt252)), felt252)",
         "(x, ({ x += 1; x }, (x + 0, { x *= 3; x })), { x += 5; x })"),
        ("inlined", "(felt252, felt252, felt252, felt252, felt252)", "(g(ref x), x, g(ref x), h(ref x), x)"),
        ("fixed_array", "([felt252; 3], [felt252; 2])", "([x, { x += 7; x }, x + 1], [x; 2])"),
        ("array", "(felt252, felt252, felt252)",
         "let v = array![x, { x += 7; x }, x]; (*v[0], *v[1], *v[2])"),
        ("struct", "(S, S, S, felt252)",
         "let mut s = S { b: { x += 7; x }, a: x };"
         " (s, S { a: x, b: { x += 1; x } }, S { a: { s.b = 9; 1 }, ..s }, { s.a = x; s.b })"),
        ("arguments", "(felt252, felt252, bool)",
         "(digits(x, { x += 7; x }, x), x - { x *= 2; x }, x == { x += 1; x })"),
        ("snapshots", "(felt252, felt252, felt252, felt252)",
         "let mut s = S { a: x, b: 2 };"
         " let (p, q, r, t) = (@s.a, *@s.a, @*@x, { s.a += 9; x += 3; s.a }); (*p, q, *r, t)"),
        ("copies", "(felt252, felt252, felt252, felt252)",
         "(x.clone(), x.into(), if x == 0 { x } else { x }, { x += 7; x })"),
        ("loop", "(felt252, felt252, felt252)",
         "(x, loop { x += 1; if x != 4 { break x; } }, { while x != 9 { x = 9; } x })"),
        ("panic", "(felt252, u8)",
         "let mut k: u8 = x.try_into().unwrap(); (x, { x += 1; k += 200; k })"),
        ("moves", "(felt252, u32, u32, u32)",
         "let mut v = array![x]; let (w, n) = (v, v.len());"
         " let mut l = array![x]; let (u, _k) = (l, { l.append(2); x }); (*w[0], w.len(), n, u.len())"),
        ("let_else", "(felt252, felt252)",
         "let mut o = Some(x); ({ let Some(z) = o else { panic!(\"none\") }; z }, { o = None; o.unwrap_or(5) })"),
    ):
        yield Case(f"order_{name}", f"{order}fn f(mut x: felt252) -> {result} {{ {body} }}\n"
                   f"        fn main(x: felt252) -> {result} {{ f(x) }}", unary(0, 1, 3, 100))
    # The members of a tuple are fields with their positions as names.
    member = """
        #[derive(Drop)]
        struct S { t: (Array<felt252>, felt252), v: felt252 }
        #[inline(never)]
        fn step(ref y: felt252) { y = y * 3 + 1; }
        #[inline(never)]
        fn view(q: @(felt252, (u32, felt252))) -> felt252 { *q.0 + *q.1.1 }
        fn first<T, U, +Drop<T>, +Drop<U>>(q: (T, U)) -> T { q.0 }
        fn pair(a: felt252) -> (felt252, felt252) { (a + 1, a + 2) }
        """
    for name, body in (
        ("read", "let q = (x, (x + 1, 7)); q.0 + q.1.0 * q.1.1 + pair(x).1"),
        ("snapshot", "let q = (x, (3_u32, 5)); view(@q) + (@q.1).0.clone().into() + q.0"),
        ("box", "let q = BoxTrait::new((x, 9_felt252)); q.0 - q.1"),
        ("generic", "first((x, 2)) + first((4, array![x]))"),
        ("closure", "let q = (x, 4); let f = |y: felt252| y * q.0 + q.1; f(3) + q.0"),
        ("moves", "let q = (array![x, 2], (array![3], x)); let a = q.0; let b = q.1.0; *a[0] + *a[1] + *b[0] + q.1.1"),
        ("nested_moves", "let q = (S { t: (array![x, 2], 5), v: 6 }, array![7]);"
         " let a = q.0.t.0; let b = q.1; *a[0] + q.0.t.1 + q.0.v + *b[0]"),
        ("branches", "let q = (array![x], array![x + 8]); if x == 3 { let a = q.0; *a[0] } else { let b = q.1; *b[0] }"),
        ("store", "let mut q = (x, (x, 1)); q.0 = q.1.0 * 2; q.1.1 += q.0; q.1 = (q.1.1, 5); q.0 * 100 + q.1.0 + q.1.1"),
        ("in_struct", "let mut s = S { t: (array![x], 1), v: x }; s.t.1 = s.v + 2; s.t.0.append(s.t.1);"
         " s.v *= 2; *s.t.0[1] + s.t.0.len().into() + s.v"),
        ("ref", "let mut q = (x, (x, 6)); step(ref q.0); step(ref q.1.1); q.0 * 1000 + q.1.0 + q.1.1"),
        ("order", "let mut q = (x, 2); let t = (q.0, { q = (5, 6); 1 }, q.1);"
         " t.0 * 100 + t.1 * 10 + t.2 + q.0 + { q.0 = 9; q.1 } * q.0"),
        ("loop", "let mut q = (0_u8, x); while q.0 != 5 { q.1 = q.1 * 2 + 1; q.0 += 1; } q.1"),
    ):
        yield Case(f"member_{name}", f"{member}fn main(x: felt252) -> felt252 {{ {body} }}", unary(0, 1, 3, 100))
    # The pinned compiler denies this deprecation warning at its CLI.
    # Only one arm passes the deferred result of the first mask to a call.
    # The other arm has to hold it in the same cell when they join.
    yield Case("deferred_before_split", """
        #[inline(never)]
        fn mix(a: u64, b: u64) -> u64 { a ^ b }
        fn main(a: u64, m: u64) -> u64 {
            let v = (m / 3) & a;
            if m % 2 == 1 {
                if m % 4 == 0 { let _x = mix(mix(m, v), (a * a) % 9); }
                let _y = mix(mix(m, v), (a * a) % 9);
            }
            a + m + ((m / 3) & a)
        }""", ((5, 8), (5, 7), (6, 3), (2**32, 1), (2**64 - 1, 2)))
    yield Case("legacy_deprecated", "fn main() -> u32 { core::integer::u32_wrapping_add(1, 2) }",
               (), False, "warning[E2066]")
    negatives = {
        "sha512_wrong_tail_type": """
            fn main(n: u32) -> [u64; 8] {
                core::sha512::compute_sha512_u64_array(array![], 0, n)
            }""",
        "sha256_excess_tail": """
            fn main() -> [u32; 8] {
                core::sha256::compute_sha256_u32_array_safe(array![], 0, 4)
            }""",
        "bad_inline_policy": "#[inline(sometimes)] fn main() {}",
        "legacy_checked_width": "fn main(x: u64) -> Option<u32> { core::integer::u32_checked_add(x, 7) }",
        "gas_bad_costs": "fn main() -> Option<()> { core::gas::withdraw_gas_all(()) }",
        "bad_inline_repeat": "#[inline] #[inline(never)] fn main() {}",
        "inline_recursive": "#[inline(always)] fn f(n:u32)->u32 { if n==0 {0} else {f(n-1)} } fn main()->u32 {f(3)}",
        "moved_into_match": """
            fn main(x: felt252) -> u32 {
                let data = array![x];
                let maybe = if x == 0 { Some(data) } else { None };
                match maybe { Some(_) => data.len(), None => 0 }
            }""",
        "bad_syntax": "fn main(x: felt252) -> felt252 { x + }",
        "wrong_result": "fn main() -> bool { 0 }",
        "negative_u8": "fn main() -> u8 { -1 }",
        "overflow_u16": "fn main() -> u16 { 65536 }",
        "missing_type": "fn main() { let _ = array![]; }",
        "fixed_repeat_zero": "fn main() -> u32 { let words = [7; 0]; words.span().len() }",
        "fixed_repeat_linear": "fn main() -> u32 { let words = [array![7]; 2]; words.span().len() }",
        "fixed_span_uninferred": "fn main() -> u32 { let words = []; words.span().len() }",
        "bad_arg": "fn f(x: u8) {} fn main() { f(4_u64); }",
        "missing_ref": "fn f(ref x: u8) {} fn main() { let mut x = 4; f(x); }",
        "immutable": "fn main() { let n = 0; n = 1; }",
        "unknown_module": "fn main() -> bool { bogus::is_zero(0_u32) }",
        "invalid_downcast": "fn main(x: u64) -> u32 { x.into() }",
        "bad_match": "fn main(x: Option<u8>) -> u8 { match x { Some(n) => n } }",
        "bad_field": "#[derive(Drop)] struct A { x: u8 } fn main(x: A) -> u8 { x.y }",
        "bad_member": "fn main(x: felt252) -> felt252 { let q = (x, 1); q.2 }",
        "bad_member_zeros": "fn main(x: felt252) -> felt252 { let q = (x, 1); q.00 }",
        "bad_member_suffix": "fn main(x: felt252) -> felt252 { let q = (x, 1); q.0_u8 }",
        "member_of_array": "fn main(x: felt252) -> felt252 { let q = [x, 1]; q.0 }",
        "member_of_struct": "#[derive(Drop)] struct A { x: u8 } fn main(x: A) -> u8 { x.0 }",
        "member_moved": "fn main() -> u32 { let q = (array![1], 2); let a = q.0; let b = q.0; a.len() + b.len() }",
        "member_immutable": "fn main() -> u8 { let q = (1, 2); q.0 = 3; q.0 }",
        "member_of_snapshot": "fn main() -> u8 { let q = (1, 2); let s = @q; s.0 = 3; q.0 }",
        "missing_drop": "struct A { x: u8 } fn main() { let _ = A { x: 1 }; }",
        "missing_copy": "fn main() -> (Array<u8>, Array<u8>) { let a = array![1]; (a, a) }",
        "moved_array": "fn take(x: Array<u8>) {} fn main() -> u32 { let a = array![1]; take(a); a.len() }",
        "invalid_desnap": "fn main(x: @Array<u8>) -> Array<u8> { *x }",
        "panic_in_nopanic": "fn main(x: u8) -> u8 nopanic { x + 1 }",
        "unknown_symbol": "fn main() -> u32 { missing }",
        "cyclic_alias": "type A = B; type B = A; fn main(x: A) {}",
    }
    for name, source in negatives.items():
        yield Case(name, source, (), False)


class Failed(Exception):
    pass


def command(*args, native=False, reject=False, diagnostic="error"):
    env = dict(os.environ, HC_ORACLE="/nonexistent/hc-oracle") if native else None
    run = subprocess.run(args, capture_output=True, timeout=45, env=env)
    compiler = Path(args[0]).name
    detail = run.stderr.decode("utf8", errors="replace").strip().replace("\n", " ")[:260]
    if reject:
        if not run.returncode:
            raise Failed(f"{compiler} accepted invalid source")
        marker = "FE-" if native else diagnostic
        if run.returncode < 0 or run.stdout or marker not in detail:
            raise Failed(f"{compiler} failed without a diagnostic ({run.returncode}) {detail}")
        return run
    elif run.returncode:
        raise Failed(f"{compiler} {args[1]} failed ({run.returncode}) {detail}")
    return run.stdout


def check(args, folder, case, metered, row):
    here = folder / case.name / ("metered" if metered else "unmetered")
    here.mkdir(parents=True, exist_ok=False)
    source = here / "program.cairo"
    source.write_text(textwrap.dedent(case.source).strip() + "\n", encoding="utf8")
    reference, native = here / "oracle.json", here / "native.json"
    ref_casm, native_casm = here / "oracle.casm", here / "native.casm"
    flags = [] if metered else ["--no-gas"]
    target = ["--target-cairo", args.target_cairo]
    ref = [args.oracle, "compile", source, "-o", reference, *flags]
    ours = [args.hs, "compile-cairo", source, "-o", native, "--frontend", "native", *flags, *target]
    row["source_sha256"] = sha256_file(source)
    if not case.valid:
        upstream = command(*ref, reject=True, diagnostic=case.oracle_diagnostic)
        local = command(*ours, native=True, reject=True)
        if set(here.iterdir()) != {source}:
            raise Failed("invalid input published output")
        negative = {"reference": evidence.diagnostic(upstream, source, False),
                    "native": evidence.diagnostic(local, source, True)}
        row.update(status="rejected", diagnostics=negative)
        if negative["native"]["code"].endswith("-0"):
            row["status"] = "unsupported"
            raise Failed(f"unsupported input cannot satisfy a diagnostic case: {negative}")
        return 0
    command(*ref)
    if args.checker:
        ours += ["--lir", here / "lir.json", "--lir-cert", here / "lir-cert.json"]
    command(*ours, native=True)
    row["sierra"] = evidence.program_pair(reference, native)
    if args.checker:
        receipt = command(args.checker, "lir-sierra", here / "lir.json", native, here / "lir-cert.json", "--json")
        (here / "lir-receipt.json").write_bytes(receipt)
        row["lir"] = native_evidence.checked_lir(here, args.target_cairo, row["mode"],
                                                  json.loads(native.read_bytes()), sha256_file(native))
    command(args.oracle, "casm", native, "-o", ref_casm, *flags)
    command(args.hs, "compile-sierra", native, "-o", native_casm, *flags, *target, native=True)
    expected_casm = casm(ref_casm)
    if expected_casm != casm(native_casm):
        raise Failed("Haskell backend CASM mismatch")
    row["casm"] = {"oracle": sha256_file(ref_casm), "haskell": sha256_file(native_casm)}
    if args.rust:
        rust_casm = here / "rust.casm"
        command(args.rust, "compile-sierra", native, "-o", rust_casm, *flags, *target, native=True)
        if expected_casm != casm(rust_casm):
            raise Failed("Rust backend CASM mismatch")
        row["casm"]["rust"] = sha256_file(rust_casm)
    row["runs"] = []
    panics = 0
    for sample in case.inputs:
        values = [item for n in sample for item in ("--arg", str(n))]

        def run(program):
            report = json.loads(command(args.oracle, "run", program, *values, *flags))
            return {k: report[k] for k in ("status", "values", "resources")}

        expected, observed = run(reference), run(native)
        row["runs"].append({"reference": expected, "native": observed})
        if any(observed[k] != expected[k] for k in ("status", "values")):
            raise Failed(f"input {sample} gives {observed}, expected {expected}")
        panics += expected["status"] == "panic"
    if row["source_sha256"] != sha256_file(source):
        raise Failed("generated source changed")
    row["status"] = "executed"
    return panics


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--oracle", type=Path, required=True)
    parser.add_argument("--hs", type=Path, required=True)
    parser.add_argument("--rust", type=Path, help="also verify Rust CASM on each native program")
    parser.add_argument("--target-cairo", choices=[UPSTREAM_VERSION], default=UPSTREAM_VERSION)
    parser.add_argument("--checker", type=Path, help="also replay each placed Lowered witness")
    parser.add_argument("--report", type=Path)
    parser.add_argument("--floor", type=Path)
    parser.add_argument("--propose-floor", type=Path)
    parser.add_argument("--negative-only", action="store_true")
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--seed", type=int, default=21906)
    parser.add_argument("--only", action="append", help="filter by case-name substring")
    parser.add_argument("--work", type=Path, help="retain generated files for inspection")
    args = parser.parse_args()
    if args.floor or args.propose_floor:
        if args.only or args.negative_only or not args.rust:
            parser.error("an inventory pin requires the full generated suite and both producers")
    version = command(args.oracle, "--version").decode().strip().split()
    if len(version) != 2 or version[1] != args.target_cairo:
        parser.error("oracle target does not match --target-cairo")
    cases = [c for c in generate(args.seed, args.target_cairo)
             if (not args.only or any(s in c.name for s in args.only)) and (not args.negative_only or not c.valid)]
    evidence.require(len({c.name for c in cases}) == len(cases), "duplicate generated case")
    report = {"format": "hc-generated/v1", "target": args.target_cairo, "seed": args.seed,
              "generator_sha256": sha256_file(Path(__file__)), "cases": {}}

    if not cases or args.jobs < 1:
        parser.error("select at least one case and one worker")
    tasks = [(c, m) for c in cases for m in (True, False)]
    with tempfile.TemporaryDirectory(prefix="hc-generated-") as tmp:
        folder = args.work or Path(tmp)

        def case_id(case, metered):
            return ("metered/" if metered else "unmetered/") + case.name

        for case, metered in tasks:
            mode = "metered" if metered else "unmetered"
            report["cases"][case_id(case, metered)] = {
                "mode": mode, "budget": (1 << 40) if metered and case.valid else None,
                "inputs": [[str(x) for x in sample] for sample in case.inputs],
                "flags": ["--frontend", "native", "--target-cairo", args.target_cairo]
                         + ([] if metered else ["--no-gas"]),
            }

        def evaluate(task):
            row = report["cases"][case_id(*task)]
            try:
                return check(args, folder, *task, row)
            except (Failed, ValueError, OSError, subprocess.TimeoutExpired) as error:
                row.setdefault("status", "failed")
                row["error"] = str(error)
                return str(error)

        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            results = list(pool.map(evaluate, tasks))
    failures = comparisons = refusals = panics = 0
    for (case, metered), result in zip(tasks, results):
        if isinstance(result, str):
            mode = "metered" if metered else "unmetered"
            print(case.name, mode, result, file=sys.stderr)
            failures += 1
        elif case.valid:
            comparisons += len(case.inputs)
            panics += result
        else:
            refusals += 1
    evidence.save(args.report, report)
    if not failures:
        if args.floor:
            evidence.check_floor(report, json.loads(args.floor.read_bytes()))
        if args.propose_floor:
            evidence.save(args.propose_floor, evidence.freeze(report))
    print(f"Generated {len(cases)} cases with seed {args.seed}. "
          f"{comparisons} VM comparisons passed including {panics} panics, "
          f"{refusals} negative checks passed, {failures} failed across both modes.")
    return int(failures != 0)


if __name__ == "__main__":
    sys.exit(main())
