"""Run the source-to-Sierra check on the corpus, and require that it refuses wrong programs.

For each corpus program this compiles the Cairo file without gas with both front ends (the pinned
2.22.0 compiler and `hc-hs`), and runs `hc-check source-sierra` on the file and the Sierra. If the check
accepts, both backends (`hc` and `hc-hs`) compile the Sierra to CASM, `hc-check source-casm` decides the
claim from the source bytes to each CASM, and `main` runs once, so that the claim speaks about a run.
That makes four routes. A result is `exact` (equal outcomes, for Sierra types without panics), `exact-words`
(equal outcomes, with the words of a panic read from the memory of the run), `panic-results` (for CASM: equal
outcomes up to the words of a panic) or a refusal with its reason. If the source has a loop or recursion, the claim about
Sierra speaks only about runs that end, and the result says so (`ENDING`). For CASM these three hold for every
accepted run at every placement of memory, and each call has a run at an honest placement. With `every-run-`
before the name the second part is not proved, because the reference prover has no advice for some operation.

The same runs again on the default compilation, with gas. A program without a gas counter gets the same claims,
under `with-gas`. If its Sierra is the one from above, its mutants are not repeated.

A program with a gas counter is under `metered`. Its result for Sierra is `sound-only`: every finished Sierra run ends as the source does without a
gas limit, or out of gas at a gas site of the source after a start with too little gas for the sites up to there
(`gas_per_site`). For CASM `sound-only-words` says the same about every accepted run, with the words of its panic.
`sound-only` hides them, so there the second case is a panic with any words.

`tools/check_source_runs.lean` takes the programs without a gas counter whose claim reaches CASM. The Cairo VM runs
`main` of each different CASM, and Lean decides at three placements of that memory that it is an accepted run with
the outcome of the source semantics. No such placement is honest, because the VM leaves no gaps.

Wrong programs must be refused:

* `CONTROLS` are pairs of texts that differ in one place. The Sierra of each text must be accepted for
  its own text and refused for the other one. `edits` changes the Sierra itself.
* `starved` changes the withdrawals of a program with a gas counter, so that it always runs out of gas, or
  goes on without gas. One of the pairs always ends with the words of a run out of gas. The pairs for loops and recursion are also compiled with gas.
* `MISREAD` are pairs whose results have the same cells but types that `main` reads in different ways. The Sierra of
  the second text must be refused for the first one, because its result type cannot be read.
  The same holds down to CASM, compiled with gas, and with a gas counter (`looping`). `unnamed_loop` takes the names from a program
  that has a claim with gas.
* `MESSAGES` are pairs of texts that differ only in the words of their panics, or in one result. Each text must have
  the recorded claim for its own compiled program, on both front ends and both backends, and without a gas counter
  also compiled with gas. It must be refused with the program of the other text, with its own Sierra and the CASM of
  the other text, which differs in the message alone, and with the costs of the other Sierra file.
* `mute` changes the words of a run out of gas in the Sierra of a program with a gas counter.
* `REFUSED` are texts whose own Sierra must be refused, because a rule of the check excludes them.
* `endless` is a Sierra program that never returns. It must be refused for a source without loops and
  recursion. For a source with a loop it is accepted, and the result must say what the claim covers.
* `stale` is a Sierra program that returns an old range-check pointer. The claim about Sierra does not compare
  that pointer, so the check accepts it. The pinned compiler refuses to compile it.
* `ORDERS` are texts whose result depends on the order of evaluation. On both front ends `main` must give the
  recorded values, and the Sierra must be accepted.
* `sierra_mutants` and `source_mutants` change one place in an accepted corpus program or its text. An
  accepted mutant must be in `survivors` of tools/source_sierra.json, which lists them for review.

tools/source_sierra.json records everything, and a full run fails if anything differs. Use --update after
a review. This tool only reports. The proofs are in checker/HairyCairoChecker/SourceSierra. Needs
`make corpus lean hs rs`.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
CORPUS = ROOT / "build/targets/2.22.0/corpus"
EXPECTED = ROOT / "tools/source_sierra.json"
ROUTES = ("upstream", "native")
BACKENDS = ("rust", "haskell")
SUB = "fn f(x: u8, y: u8) -> u8 {\n    x - y\n}\n"
WORD = "fn f(x: u8, y: u8) -> u8 {\n    assert(x < y, 'zero');\n    x\n}\n"
CALLS = ("fn a(x: felt252) -> felt252 {\n    x + 1\n}\nfn b(x: felt252) -> felt252 {\n    x + 2\n}\n"
         "fn f(x: felt252) -> felt252 {\n    a(x) * 3 + b(x)\n}\n")
CHECKED = "use core::num::traits::WrappingAdd;\nfn f(x: u32, y: u32) -> u32 {\n    x + y\n}\n"
SIGNED = "fn f(x: i64, y: i64) -> i64 {\n    x - y\n}\n"
# The typing gate reads one form of enum with three variants as an argument: a word, a pair of it, and unit.
# The name and the width differ from the corpus program.
MATCH = ("#[derive(Drop, Copy)]\nenum Form {\n    Square: u16,\n    Rect: (u16, u16),\n    Empty,\n}\n"
         "fn f(s: Form) -> u16 {\n    match s {\n        Form::Square(x) => x,\n"
         "        Form::Rect((x, y)) => x / 2 + y / 4,\n        Form::Empty => 7,\n    }\n}\n")
TWO = ("#[derive(Drop, Copy)]\nenum Two {\n    Some_: u8,\n    None_,\n}\n"
       "fn f(x: Two) -> u8 {\n    match x {\n        Two::Some_(v) => v,\n        Two::None_ => 9,\n    }\n}\n")
FIELDS = ("#[derive(Copy, Drop)]\nstruct S {\n    a: felt252,\n    b: felt252,\n}\n"
          "fn f(s: S) -> S {\n    S { a: s.b, b: s.a + 1 }\n}\n")
CHOICE = "fn f(x: Option<u8>, y: u8) -> u8 {\n    match x {\n        Some(v) => v - y,\n        None => y,\n    }\n}\n"
NEGATE = "fn f(x: i8, y: i8) -> i8 {\n    -x + y\n}\n"
SIGNS = "fn f(x: i32, y: i32) -> i32 {\n    x / y\n}\n"
WIDE = "fn f(x: u128, y: u128) -> u128 {\n    x * y + x\n}\n"
NARROW = "fn f(x: felt252) -> Option<i16> {\n    x.try_into()\n}\n"
# Numbers with several limbs.
LONG = "fn f(x: u256, y: u256) -> u256 {\n    x * y + x\n}\n"
LIMBS = "fn f(x: u256) -> u256 {\n    u256 { low: x.high, high: x.low }\n}\n"
SPLIT = "fn f(x: u256, y: u256) -> u256 {\n    x / y\n}\n"
UPPER = ("use core::num::traits::WideMul;\nfn f(x: u256, y: u256) -> u256 {\n    let p = x.wide_mul(y);\n"
         "    u256 { low: p.limb2, high: p.limb3 }\n}\n")
ROOT_OF = "use core::num::traits::Sqrt;\nfn f(x: u256, y: u128) -> u128 {\n    x.sqrt() / 2 + y.sqrt().into()\n}\n"
INVERSE = ("use core::math::u256_inv_mod;\nfn f(x: u256, n: NonZero<u256>) -> u256 {\n    match u256_inv_mod(x, n) {\n"
           "        Some(v) => v.into(),\n        None => 7,\n    }\n}\n")
LONG_DIVISION = ("use core::integer::u512_safe_div_rem_by_u256;\nuse core::num::traits::WideMul;\n"
                 "fn f(x: u256, y: u256, n: NonZero<u256>) -> u256 {\n"
                 "    let (_, r) = u512_safe_div_rem_by_u256(x.wide_mul(y), n);\n    r\n}\n")
# A product of a product: its lower limb is the whole first product where the upper limb is zero.
FEE = "fn f(x: u256, y: u256) -> u256 {\n    x * 997 * y / 1000\n}\n"
# A function without a gas counter in a function with one: the caller keeps its counter over the call.
TOLL = ("#[inline(never)]\nfn toll(x: u8) -> u8 {\n    if x < 9 {\n        x + 1\n    } else {\n        4\n    }\n}\n"
        "fn f(n: u8, x: u8) -> u8 {\n    if n == 0 {\n        x\n    } else {\n        f(n - 1, toll(x))\n    }\n}\n")
# Loops and recursion. A loop is a Sierra function that calls itself.
SUM = ("fn f(n: u8) -> u8 {\n    let mut i: u8 = 0;\n    let mut s: u8 = 1;\n    while i != n {\n        s += i;\n"
       "        i += 1;\n    }\n    s\n}\n")
SKIP = ("fn f(n: u8) -> u8 {\n    let mut i: u8 = 0;\n    let mut s: u8 = 0;\n    loop {\n        if i == n {\n"
        "            break;\n        }\n        i += 1;\n        if i == 3 {\n            continue;\n        }\n"
        "        s += 2;\n    }\n    s\n}\n")
EARLY = ("fn f(n: u8, m: u8) -> u8 {\n    let mut i: u8 = 0;\n    while i != n {\n        if i == m {\n"
         "            return 7;\n        }\n        i += 1;\n    }\n    i\n}\n")
NEVER = ("fn f(n: u8) -> u8 {\n    let mut i: u8 = n;\n    loop {\n        if i == 5 {\n            return i;\n        }\n"
         "        i += 1;\n    }\n}\n")
REFS = ("fn step(ref a: u8, ref b: u8) {\n    a += 1;\n    b += a;\n}\nfn f(n: u8) -> u8 {\n    let mut x: u8 = 0;\n"
        "    let mut y: u8 = n;\n    while x != 4 {\n        step(ref x, ref y);\n    }\n    y\n}\n")
NESTED = ("fn f(n: u8) -> u8 {\n    let mut i: u8 = 0;\n    let mut s: u8 = 0;\n    while i != n {\n"
          "        let mut j: u8 = 0;\n        while j != i {\n            s += 1;\n            j += 1;\n        }\n"
          "        i += 1;\n    }\n    s\n}\n")
POWER = "fn f(x: felt252, n: felt252) -> felt252 {\n    if n == 0 {\n        1\n    } else {\n        x * f(x, n - 1)\n    }\n}\n"
PARITY = ("fn even(n: u8) -> bool {\n    if n == 0 {\n        true\n    } else {\n        odd(n - 1)\n    }\n}\n"
          "fn odd(n: u8) -> bool {\n    if n == 0 {\n        false\n    } else {\n        even(n - 1)\n    }\n}\n")
# The first text of each pair is the original.
CONTROLS = {
    "swapped operands": (SUB, SUB.replace("x - y", "y - x")),
    "swapped signed operands": (SIGNED, SIGNED.replace("x - y", "y - x")),
    "changed constant": (CALLS, CALLS.replace("x + 2", "x + 4")),
    "wrong panic word": (WORD, WORD.replace("zero", "Zero")),
    "wrong operation": (CHECKED, CHECKED.replace("+", "-")),
    "dropped overflow check": (CHECKED, CHECKED.replace("x + y", "x.wrapping_add(y)")),
    "dropped assertion": (WORD, WORD.replace("    assert(x < y, 'zero');\n", "")),
    "weaker comparison": ("fn f(x: u8, y: u8) -> bool {\n    x < y\n}\n",
                          "fn f(x: u8, y: u8) -> bool {\n    x <= y\n}\n"),
    "another match arm": (MATCH, MATCH.replace("Empty => 7", "Empty => 6")),
    "exchanged payload fields": (MATCH, MATCH.replace("x / 2 + y / 4", "y / 2 + x / 4")),
    "enum with two variants": (TWO, TWO.replace("None_ => 9", "None_ => 8")),
    "negated `bool`": ("fn f(x: bool) -> bool {\n    !x\n}\n", "fn f(x: bool) -> bool {\n    x\n}\n"),
    "exchanged struct fields": (FIELDS, FIELDS.replace("a: s.b, b: s.a + 1", "a: s.a + 1, b: s.b")),
    "another option arm": (CHOICE, CHOICE.replace("None => y", "None => 0")),
    "dropped negation": (NEGATE, NEGATE.replace("-x", "x")),
    "remainder for quotient": (SIGNS, SIGNS.replace("x / y", "x % y")),
    "constant division": ("fn f() -> u8 {\n    9 / 4\n}\n", "fn f() -> u8 {\n    9 / 3\n}\n"),
    "swapped signed division": (SIGNS, SIGNS.replace("x / y", "y / x")),
    "other product": (WIDE, WIDE.replace("x * y + x", "x * x + y")),
    "other target type": (NARROW, NARROW.replace("i16", "i8")),
    "wide: other product": (LONG, LONG.replace("x * y + x", "x * x + y")),
    "wide: exchanged limbs": (LIMBS, LIMBS.replace("low: x.high, high: x.low", "low: x.low, high: x.high")),
    "wide: weaker comparison": ("fn f(x: u256, y: u256) -> bool {\n    x < y\n}\n",
                                "fn f(x: u256, y: u256) -> bool {\n    x <= y\n}\n"),
    "wide: remainder for quotient": (SPLIT, SPLIT.replace("x / y", "x % y")),
    "wide: other limb of a product": (UPPER, UPPER.replace("p.limb3", "p.limb1")),
    "wide: other root": (ROOT_OF, ROOT_OF.replace("x.sqrt() / 2", "x.sqrt() / 3")),
    "wide: no inverse": (INVERSE, INVERSE.replace("None => 7", "None => 0")),
    "wide: other factor": (LONG_DIVISION, LONG_DIVISION.replace("x.wide_mul(y)", "x.wide_mul(x)")),
    "wide: other fee": (FEE, FEE.replace("997", "996")),
    "recursion: call without a counter": (TOLL, TOLL.replace("        4\n", "        5\n")),
    "loop: other start value": (SUM, SUM.replace("s: u8 = 1", "s: u8 = 0")),
    "loop: other step": (SUM, SUM.replace("s += i;\n        i += 1", "i += 1;\n        s += i")),
    "loop: other bound": (SUM, SUM.replace("i != n", "i < n")),
    "loop: `continue` for `break`": (SKIP, SKIP.replace("i == 3 {\n            continue", "i == 3 {\n            break")),
    "loop: other early `return`": (EARLY, EARLY.replace("return 7", "return i")),
    "loop: `return` for `break`": (EARLY, EARLY.replace("return 7", "break")),
    "loop: of type never": (NEVER, NEVER.replace("i == 5", "i == 6")),
    "loop: exchanged `ref`s": (REFS, REFS.replace("ref x, ref y", "ref y, ref x")),
    "loop: nested": (NESTED, NESTED.replace("s += 1", "s += 2")),
    "recursion: other base": (POWER, POWER.replace("        1\n", "        x\n")),
    "recursion: other argument": (POWER, POWER.replace("n - 1", "n - 2")),
    "recursion: mutual": (PARITY, PARITY.replace("odd(n - 1)", "even(n - 1)")),
    "recursion: always out of gas": (PARITY, re.sub(r"\b(true|false)\b", "panic(array!['Out of gas'])", PARITY)),
    "exchanged functions of equal type": (CALLS, CALLS.replace("fn a", "fn c").replace(
        "fn b", "fn a").replace("fn c", "fn b")),
}


FIB = ("fn fib(n: felt252) -> felt252 {\n    assert(n != 40, 'forty');\n    if n == 0 {\n        0\n    } else if n == 1 {\n"
       "        1\n    } else {\n        fib(n - 1) + fib(n - 2)\n    }\n}\nfn main() -> felt252 {\n    fib(5)\n}\n")
LIMITS = "fn f(x: u8, y: u8) -> u8 {\n    assert(x < y, 'low');\n    assert(y < 100, 'high');\n    x\n}\n"
TOTAL = ("fn main() -> u64 {\n    let mut i: u64 = 0;\n    let mut s: u64 = 0;\n    while i != 9 {\n        assert(s != 77, 'low');\n"
         "        s += i;\n        i += 1;\n    }\n    assert(s != 5, 'high');\n    s\n}\n")


def swapped(text):
    return text.replace("'low'", "'?'").replace("'high'", "'low'").replace("'?'", "'high'")


# Signed products and conversions need locals and casts, for which the reference prover has no advice.
SIGNED_LIMIT = "fn f(x: i8, y: i8) -> i8 {\n    assert(x < y, 'low');\n    x * y\n}\n"
NARROWED = ("fn f(x: felt252) -> felt252 {\n    let v: Option<i128> = x.try_into();\n    match v {\n        Some(v) => v.into(),\n"
            "        None => 77,\n    }\n}\n")
# Two texts, the words of a panic in which their CASM differs, and the claim of each text. The words are `None` if the
# programs differ in more or in something else.
MESSAGES = {
    "wrong word": (WORD, WORD.replace("zero", "Zero"), ("zero", "Zero"), "exact-words"),
    "swapped messages": (LIMITS, swapped(LIMITS), ("low", "high"), "exact-words"),
    "message of the library": (LIMITS, LIMITS.replace("low", "u8_sub Overflow"), ("low", "u8_sub Overflow"), "exact-words"),
    "wrong result": (CALLS, CALLS.replace("x + 2", "x + 4"), None, "exact"),
    "no run shown: wrong word": (SIGNED_LIMIT, SIGNED_LIMIT.replace("low", "Low"), ("low", "Low"), "every-run-exact-words"),
    "no run shown: wrong result": (NARROWED, NARROWED.replace("77", "78"), None, "every-run-exact"),
    "with gas: wrong word": (FIB, FIB.replace("forty", "Forty"), ("forty", "Forty"), "sound-only-words"),
    "with gas: swapped messages": (TOTAL, swapped(TOTAL), ("low", "high"), "sound-only-words"),
    "with gas: a user panic as `Out of gas`": (FIB, FIB.replace("forty", "Out of gas"), None, "sound-only-words"),
}
NO_PRICE = "a call cycle without gas has no price for the CASM pass"
# Texts that the check must refuse with their own Sierra, and a part of the reason.
REFUSED = {
    "value and `ref` parameters": ("fn f(x: felt252, ref y: felt252) {\n    y = y - x;\n}\n", "written order"),
    "bitwise operation": ("fn f(x: u8, y: u8) -> u8 {\n    x & y\n}\n", "parameters"),
    "enum argument without payloads": ("#[derive(Drop, Copy)]\nenum C {\n    A,\n    B,\n    D,\n}\nfn f(c: C) -> u8 {\n"
                                       "    match c {\n        C::A => 1,\n        C::B => 2,\n        C::D => 3,\n    }\n}\n",
                                       "declared Sierra types"),
    "`Result` argument": ("fn f(x: Result<u8, u8>) -> u8 {\n    match x {\n        Ok(v) => v,\n        Err(e) => e,\n    }\n}\n",
                          "declared Sierra types"),
    "panic result with a `Result`": ("fn f(x: u8, y: u8) -> Result<u8, u8> {\n    Ok(x - y)\n}\n",
                                     "a panic result with a value of a type"),
}
ENDING = ", only runs that end"


def called(out, body, of="u8"):
    return f"fn f(x: {of}) -> {out} {{\n    {body}\n}}\nfn main() -> {out} {{\n    f(6)\n}}\n"


# A user can write a type with the form of a panic result. The native front end has no `Panic`.
FORM = called("Result<(felt252,), (core::panics::Panic, Array<felt252>)>", "Ok((x,))", "felt252")
THREE, NO_FORM = "(felt252, felt252, felt252)", "but not with its name"
# The text, the text of the Sierra, a part of the reason, the front ends, and whether the panic result loses
# its name.
MISREAD = {
    "`Ok` as a tuple": (called(THREE, "(0, 0, (x / 2 + 100).into())"), called("Result<u8, u8>", "Ok(x / 2 + 100)"),
                        "a panic result with a value of a type", ROUTES, False),
    "`Err` as a tuple": (called(THREE, "(0, 1, (x / 2 + 100).into())"), called("Result<u8, u8>", "Err(x / 2 + 100)"),
                         "a panic result with a value of a type", ROUTES, False),
    "user type as a value": (called("felt252", "x", "felt252"), FORM, NO_FORM, ROUTES[:1], False),
    "user type as a tuple": (called(THREE, "(0, 0, x)", "felt252"), FORM, NO_FORM, ROUTES[:1], False),
    "panic result without its name": (called(THREE, "(0, 0, (x / 2 + 100).into())"), called("u8", "x / 2 + 100"),
                                      NO_FORM, ROUTES, True),
}
UNREAD = "a panic result with a value of a type"
SPINS = "fn spins(n: u32) -> u32 {\n    if n == 0 {\n        0\n    } else {\n        spins(n - 1)\n    }\n}\n"


def looping(text):
    """The text with a call in `f` that can run out of gas."""
    return text.replace("{\n    ", "{\n    spins(3);\n    ", 1) + SPINS


# A program that never returns, a source without a loop, and one with a loop.
SPIN = "fn spin(x: felt252) -> felt252 {\n    spin(x)\n}\nfn f(x: felt252) -> felt252 {\n    spin(x)\n}\n"
SAME = "fn f(x: felt252) -> felt252 {\n    x\n}\n"
COUNT = "fn f(x: felt252) -> felt252 {\n    let mut i = x;\n    while i != 5 {\n        i += 1;\n    }\n    i\n}\n"
PAIR, TRIPLE = "(felt252, felt252)", "(felt252, felt252, felt252)"
PRIME = 2**251 + 17 * 2**192 + 1


def probe(out, body, before=""):
    return (f"{before}fn f(a: felt252) -> {out} {{\n    let mut x = a;\n    {body}\n}}\n"
            f"fn main() -> {out} {{\n    f(1)\n}}\n")


INLINED = "#[inline(always)]\nfn g(ref y: felt252) -> felt252 {\n    y += 1;\n    y\n}\n"
STRUCT = "#[derive(Copy, Drop)]\nstruct S {\n    a: felt252,\n    b: felt252,\n}\n"
DIGITS = "fn digits(a: felt252, b: felt252) -> felt252 {\n    a * 10 + b\n}\n"
# The text and the values of `main`.
ORDERS = {
    "tuple": (probe(PAIR, "(x, { x = 7; x })"), (7, 7)),
    "nested tuple": (probe(f"(felt252, {PAIR})", "(x, (x, { x = 3; x }))"), (3, 3, 3)),
    "inlined calls": (probe(TRIPLE, "(g(ref x), x, g(ref x))", INLINED), (2, 3, 3)),
    "computed member": (probe(PAIR, "(x + 0, { x = 7; x })"), (1, 7)),
    "blocks": (probe(TRIPLE, "({ x += 1; x }, { x += 1; x }, { x += 1; x })"), (4, 4, 4)),
    "whole struct": (probe(f"(S, {PAIR})", "let mut s = S { a: x, b: 2 };\n    (s, (s.b, { s.a = 9; x }))", STRUCT),
                     (9, 2, 2, 1)),
    "struct literal": (probe("S", "S { a: x, b: { x = 7; x } }", STRUCT), (1, 7)),
    "struct literal, other order": (probe("S", "S { b: { x = 7; x }, a: x }", STRUCT), (7, 7)),
    "operator": (probe("felt252", "x - { x = 7; x }"), (1 - 7,)),
    "arguments": (probe("felt252", "digits(x, { x = 7; x })", DIGITS), (17,)),
}


def require(ok, why):
    if not ok:
        raise ValueError(why)


def run(*command):
    done = subprocess.run(list(map(str, command)), text=True, capture_output=True, timeout=600)
    require(done.returncode == 0, f"{Path(command[0]).name} failed: {(done.stderr + done.stdout)[-400:]}")


def plain(gas):
    """Compiled without gas unless `gas`."""
    return () if gas else ("--no-gas",)


def sierra(route, source, out, options, gas=False):
    tool = (options.oracle, "compile") if route == "upstream" else (options.hs, "compile-cairo")
    run(*tool, source, "-o", out, *plain(gas))


def counted(program):
    """The program has a gas counter."""
    kinds = {d["long_id"]["generic_id"] for d in json.loads(program.read_bytes())["type_declarations"]}
    return "GasBuiltin" in kinds


def verdict(options, command, *files, more=("--no-gas",)):
    """The answer of the checker. Any end other than an answer is an error."""
    done = subprocess.run([str(options.checker), command, *map(str, files), *more, "--json"],
                          text=True, capture_output=True, timeout=600)
    lines = done.stdout.strip().splitlines()
    require(done.returncode in (0, 1) and len(lines) == 1, f"{command}: {(done.stderr + done.stdout)[-400:]}")
    answer = json.loads(lines[0])
    require((answer["result"] == "accepted") == (done.returncode == 0), f"{command}: unclear answer")
    return answer


def against(options, source, program, gas=False, original=None):
    """The verdict on a source file and a Sierra file. With gas the pinned compiler prices the
    Sierra first, and a file that it refuses to price raises an error. With `original` the costs are
    those of that program, under the digest of this one."""
    if not gas:
        return verdict(options, "source-sierra", source, program)
    costs = program.with_suffix(".costs")
    run(options.oracle, "gas-costs", original or program, "-o", costs)
    if original:
        old, new = (hashlib.sha256(x.read_bytes()).hexdigest() for x in (original, program))
        text = costs.read_text()
        require(old in text, "the costs do not name their Sierra file")
        costs.write_text(text.replace(old, new))
    return verdict(options, "source-sierra", source, program, more=("--costs", costs))


def short(answer):
    if answer["result"] == "accepted":
        # Only a claim about Sierra has this key. A claim about CASM without a gas counter gives a run for each call, or
        # says that it does not. `sound-only` gives none, and its bound on the steps is only the trace limit of
        # accepted runs.
        require(answer.get("runs") in (None, "every run stops", "only runs that end"), f"unclear answer: {answer}")
        # The reason why no run is proved to exist. It must be there exactly if the name of the claim says so.
        require(answer["policy"].startswith("every-run-") == (answer.get("no_run") == "OBL-TARGET: no advice"),
                f"unclear answer: {answer}")
        return answer["policy"] + (ENDING if answer.get("runs") == "only runs that end" else "")
    return "refused: " + answer["reason"].split(" (other policy")[0].replace("\n", " ")[:160]


def lowered(backend, program, scratch, options, gas=False, prefix=""):
    """The CASM of one backend, its certificate and the costs of the Sierra, or `None` without a price."""
    out, cert, costs = (scratch / (prefix + x) for x in ("casm.json", "cert.json", "costs.json"))
    tool = (options.rust, "compile") if backend == "rust" else (options.hs, "compile-sierra")
    amounts = ("--gas-meta", scratch / "meta.json", "--target-cairo", "2.22.0") if gas else ("--no-gas",)
    run(*tool, program, "-o", out, "--cert-v1", cert, "--claims", "registry", *amounts)
    try:
        run(options.oracle, "gas-costs", program, "-o", costs)
    except ValueError as error:
        # A call cycle without a gas counter has no price, so no CASM pass speaks about it.
        require("unexpected cycle" in str(error), str(error))
        return None
    return out, cert, costs


def casm(backend, source, program, scratch, options, gas=False):
    """From the bytes to the CASM of one backend."""
    files = lowered(backend, program, scratch, options, gas)
    if files is None:
        return {"result": "refused", "reason": NO_PRICE}
    return verdict(options, "source-casm", source, program, *files, more=plain(gas))


def witness(program, options, gas=False):
    """Runs `main`. An accepted program without a run would have an empty claim."""
    done = subprocess.run(list(map(str, (options.oracle, "run", program, *plain(gas)))),
                          text=True, capture_output=True, timeout=600)
    require(done.returncode == 0, f"no run: {done.stderr[-400:]}")
    row = json.loads(done.stdout)
    return {"status": row["status"], "values": row["values"]}


def same_run(expected, changed, options, route, scratch, gas):
    """Compares the run of an accepted mutant. A mutant can be Sierra that the pinned compiler refuses."""
    kind, content = changed
    path = scratch / "survivor.json"
    if kind == "sierra":
        path.write_text(json.dumps(content))
    else:
        (scratch / "survivor.cairo").write_text(content)
        sierra(route, scratch / "survivor.cairo", path, options, gas)
    try:
        return "same run" if witness(path, options, gas) == expected else ""
    except ValueError:
        return "invalid Sierra"


def mutate(row, options, route, source, program, scratch, gas):
    """Checks mutants of an accepted program. Records the accepted ones and returns the number of all.
    With a gas counter a mutant without a price does not count."""
    count, accepted = 0, []
    text = source.read_text()
    sierras = spread(list(sierra_mutants(json.loads(program.read_bytes()))), options.mutants)
    for label, changed in sierras:
        (scratch / "mutant.json").write_text(json.dumps(changed))
        try:
            answer = against(options, source, scratch / "mutant.json", gas)
        except ValueError as error:
            require(gas and str(error).startswith("hc-oracle"), str(error))
            continue
        accepted += [(label, ("sierra", changed))] if answer["result"] == "accepted" else []
        count += 1
    for label, changed in spread(list(source_mutants(text)), options.mutants):
        (scratch / "mutant.cairo").write_text(changed)
        answer = against(options, scratch / "mutant.cairo", program, gas)
        accepted += [(label, ("source", changed))] if answer["result"] == "accepted" else []
        count += 1
    # An accepted mutant must also give the results of the original when `main` runs.
    row["survivors"] = {label: same_run(row["run"], files, options, route, scratch, gas) for label, files in accepted}
    require(all(row["survivors"].values()), f"an accepted mutant of {source.parent.name} runs differently")
    return count


def one(source, route, program, scratch, options, gas, again=False):
    """The results for one compiled program, the seconds of its check and the number of mutants. With `again` the
    same Sierra has had its run and its mutants."""
    start = time.monotonic()
    answer = against(options, source, program, gas)
    seconds = time.monotonic() - start
    result, mutants = {"sierra": short(answer)}, 0
    if answer["result"] == "accepted":
        result["casm"] = {b: short(casm(b, source, program, scratch, options, gas)) for b in BACKENDS}
        if not again:
            result["run"] = witness(program, options, gas)
            mutants = mutate(result, options, route, source, program, scratch, gas)
    return result, seconds, mutants


def check(job):
    name, route, options = job
    source = CORPUS / name / "program.cairo"
    with tempfile.TemporaryDirectory(dir=options.scratch) as directory:
        scratch = Path(directory)
        program, metered = scratch / "program.json", scratch / "metered.json"
        try:
            sierra(route, source, program, options)
            compiled = True
        except ValueError:
            # A program can need gas. The recorded result shows any other failure.
            compiled = False
        result, seconds, mutants = (one(source, route, program, scratch, options, False) if compiled else
                                    ({"sierra": "refused: the compiler refuses it without gas"}, 0.0, 0))
        sierra(route, source, metered, options, True)
        key = "metered" if counted(metered) else "with-gas"
        again = compiled and program.read_bytes() == metered.read_bytes()
        result[key], more, tried = one(source, route, metered, scratch, options, True, again)
        seconds, mutants = max(seconds, more), mutants + tried
        if key == "with-gas":
            for backend, found in result[key].get("casm", {}).items():
                if not found.startswith("refused"):
                    keep(name, route, backend, source, metered, scratch, options)
    return name, route, result, seconds, mutants


def keep(name, route, backend, source, program, scratch, options):
    """Records a run of the Cairo VM for `replayed`. Equal programs of other routes have one run."""
    files = [source, program, *lowered(backend, program, scratch, options, True)]
    key = hashlib.sha256(files[1].read_bytes() + files[2].read_bytes()).hexdigest()
    folder = options.runs / key
    try:
        folder.mkdir()
    except FileExistsError:
        return
    for i, file in enumerate(files):
        (folder / str(i)).write_bytes(file.read_bytes())
    run(options.oracle, "vm-run", program, "--casm", files[2], "-o", folder / "run")
    # The row comes last, because a folder without it is not finished.
    (folder / "row").write_text(json.dumps([f"{name} {route} {backend}", *(str(folder / str(i)) for i in range(5)),
                                            str(folder / "run")]))


def replayed(job):
    """Compares runs of the Cairo VM with the source, in Lean. Returns the rows of the report."""
    k, rows, options = job
    manifest = options.runs / f"manifest{k}"
    manifest.write_text(json.dumps(rows))
    done = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--run", str(ROOT / "tools/check_source_runs.lean"),
                           str(manifest)], cwd=ROOT / "checker", text=True, capture_output=True, timeout=1800)
    require(done.returncode == 0, f"VM runs: {(done.stderr + done.stdout)[-600:]}")
    found = [json.loads(line) for line in done.stdout.splitlines()]
    require([x["name"] for x in found] == [x[0] for x in rows], "VM runs: other programs")
    return found


def spread(rows, most):
    """At most `most` rows, evenly spaced. Zero means all."""
    if most == 0 or len(rows) <= most:
        return rows
    return [rows[i * len(rows) // most] for i in range(most)]


# These give their cells on, so an exchange changes nothing or only the types of Sierra.
COPIES = {"store_temp", "store_local", "dup", "drop", "rename", "snapshot_take", "branch_align", "jump",
          "struct_construct", "struct_deconstruct", "upcast", "bool_to_felt252", "disable_ap_tracking"}


def sierra_mutants(program):
    """Programs that differ in one place: exchanged operands or results, exchanged branch targets,
    another library function of the same shape, or another constant."""
    generic = {d["id"]["id"]: d["long_id"]["generic_id"] for d in program["libfunc_declarations"]}
    shapes = {}
    for s in program["statements"]:
        if (call := s.get("Invocation")) and generic[call["libfunc_id"]["id"]] not in COPIES:
            shape = (len(call["args"]), tuple(len(b["results"]) for b in call["branches"]))
            shapes.setdefault(shape, {}).setdefault(call["libfunc_id"]["id"], call["libfunc_id"])

    def copy():
        return json.loads(json.dumps(program))

    for i, s in enumerate(program["statements"]):
        if call := s.get("Invocation"):
            label = f"statement {i} {call['libfunc_id'].get('debug_name')}"
            if len(call["args"]) > 1 and call["args"][-1] != call["args"][-2]:
                new = copy()
                row = new["statements"][i]["Invocation"]["args"]
                row[-1], row[-2] = row[-2], row[-1]
                yield f"{label}: operands", new
            if len(call["branches"]) == 2:
                new = copy()
                row = new["statements"][i]["Invocation"]["branches"]
                row[0]["target"], row[1]["target"] = row[1]["target"], row[0]["target"]
                yield f"{label}: branches", new
            shape = (len(call["args"]), tuple(len(b["results"]) for b in call["branches"]))
            own = generic[call["libfunc_id"]["id"]]
            others = shapes.get(shape, {}) if own not in COPIES else {}
            other = next((others[k] for k in sorted(others) if k > call["libfunc_id"]["id"]), None)
            if other:
                new = copy()
                new["statements"][i]["Invocation"]["libfunc_id"] = other
                yield f"{label}: now {other.get('debug_name')}", new
        elif len(s["Return"]) > 1:
            new = copy()
            row = new["statements"][i]["Return"]
            row[-1], row[-2] = row[-2], row[-1]
            yield f"statement {i} return: operands", new
    for i, t in enumerate(program["type_declarations"]):
        args = t["long_id"]["generic_args"]
        if t["long_id"]["generic_id"] == "Const" and len(args) == 2 and "Value" in args[1]:
            new = copy()
            value = new["type_declarations"][i]["long_id"]["generic_args"][1]["Value"]
            sign, words = value
            value[1] = [words[0] ^ 1, *words[1:]] if words else [1]
            value[0] = sign or 1
            yield f"type {t['id'].get('debug_name')}: value", new


# One text replaced by another. The first group is what is replaced.
EDITS = ((r" (\+) ", "-"), (r" (-) ", "+"), (r" (\*) ", "+"), (r" (/) ", "%"), (r" (%) ", "/"), (r" (<) ", "<="),
         (r" (>) ", ">="), (r" (==) ", "!="), (r" (&&) ", "||"), (r" (\|\|) ", "&&"), (r"\b(true)\b", "false"),
         (r"\b(false)\b", "true"), (r"\b(overflowing_add)\(", "overflowing_sub"),
         (r"\b(wrapping_add)\(", "wrapping_sub"), (r"(?<![\w'])(\d+)(?![\w.'])", None))


def source_mutants(text):
    """Texts with one operator, literal or method changed. Comments and imports stay."""
    for pattern, new in EDITS:
        for m in re.finditer(pattern, text):
            line = text[text.rfind("\n", 0, m.start()) + 1:m.start()]
            if "//" in line or line.startswith("use "):
                continue
            word = new or str(int(m[1]) ^ 1)
            number = text.count("\n", 0, m.start()) + 1
            yield (f"line {number} column {m.start(1) - text.rfind(chr(10), 0, m.start(1))}: {m[1]} now {word}",
                   text[:m.start(1)] + word + text[m.end(1):])


def edits(program):
    """Changes of a Sierra program whose first function takes a range check and returns one."""
    f = program["funcs"][0]
    require("RangeCheck" in f["signature"]["param_types"][0]["debug_name"], "no range check")

    def moved(p):
        """The range check comes second, with every type at its variable."""
        g = p["funcs"][0]
        for row in (g["params"], g["signature"]["param_types"]):
            row[0], row[1] = row[1], row[0]

    def returned(p):
        """The results are exchanged."""
        at = p["funcs"][0]["entry_point"]
        row = next(s["Return"] for s in p["statements"][at:] if "Return" in s)
        require(len(row) == 2, "two results expected")
        row.reverse()

    def branches(p):
        """The first statement with two exits has them exchanged."""
        row = next(s["Invocation"]["branches"] for s in p["statements"]
                   if "Invocation" in s and len(s["Invocation"]["branches"]) == 2)
        row[0]["results"], row[1]["results"] = row[1]["results"], row[0]["results"]

    for change in (moved, returned, branches):
        copy = json.loads(json.dumps(program))
        change(copy)
        require(copy != program, "no change")
        yield change.__name__, copy


def starved(program):
    """Changes of all withdrawals, and a part of the reason for the refusal. The gas equations refuse
    both: with both exits at the failure the paths disagree, and with exchanged exits a cycle has no
    withdrawal. `exits_ordered` in Controls.lean shows that the comparison with the source refuses them
    too."""
    kinds = {d["id"]["id"]: d["long_id"]["generic_id"] for d in program["libfunc_declarations"]}
    for label, targets, why in (("always out of gas", (1, 1), "two gas variable values"),
                                ("exchanged exits", (1, 0), "unexpected cycle")):
        copy, count = json.loads(json.dumps(program)), 0
        for s in copy["statements"]:
            if "Invocation" in s and kinds[s["Invocation"]["libfunc_id"]["id"]] == "withdraw_gas":
                row = s["Invocation"]["branches"]
                old = [b["target"] for b in row]
                for b, k in zip(row, targets):
                    b["target"] = old[k]
                count += 1
        require(count, "no withdrawal")
        yield label, copy, count, why


def starve(job):
    """The metered `PARITY`. Its two functions call each other, so the source has two gas sites on the
    cycle, and the compiler puts one withdrawal there. The check must accept that, and refuse the changes.
    A change has no price, because its credit no longer adds up. So the amounts of the original stay."""
    _, route, options = job
    count = 0
    with tempfile.TemporaryDirectory(dir=options.scratch) as directory:
        source, program = Path(directory) / "program.cairo", Path(directory) / "program.json"
        source.write_text(PARITY)
        sierra(route, source, program, options, True)
        answer = against(options, source, program, True)
        require(answer["result"] == "accepted", f"starved {route}: {answer}")
        for label, changed, sites, why in starved(json.loads(program.read_bytes())):
            require(sites == 1, f"starved {route}: {sites} withdrawals")
            path = Path(directory) / "changed.json"
            path.write_text(json.dumps(changed))
            answer = against(options, source, path, True, program)
            require(answer["result"] == "refused" and why in answer["reason"],
                    f"starved {route}: {label}: {answer}")
            count += 1
    return count


def control(job):
    """One pair of texts, or the edits, on one route. Returns the number of refusals."""
    name, route, options, gas = job
    count = 0
    with tempfile.TemporaryDirectory(dir=options.scratch) as directory:
        folder = Path(directory)
        texts = CONTROLS.get(name, (CHECKED,))
        for i, text in enumerate(texts):
            # Both have the same file name, so that the names of the functions agree.
            (folder / str(i)).mkdir()
            (folder / str(i) / "program.cairo").write_text(text)
            sierra(route, folder / str(i) / "program.cairo", folder / f"{i}.json", options, gas)
        for i in range(len(texts)):
            for j in range(len(texts)):
                answer = against(options, folder / str(i) / "program.cairo", folder / f"{j}.json", gas)
                require((answer["result"] == "accepted") == (i == j),
                        f"{name} {route}: text {i}, Sierra of text {j}: {short(answer)}")
                count += i != j
        if name not in CONTROLS:
            for change, program in edits(json.loads((folder / "0.json").read_bytes())):
                (folder / "edited.json").write_text(json.dumps(program))
                answer = against(options, folder / "0/program.cairo", folder / "edited.json", gas, folder / "0.json")
                require(answer["result"] == "refused", f"{name} {route}: accepted: {change}")
                count += 1
    return count


def refusal(job):
    """A text whose own Sierra is refused, for the expected reason."""
    name, route, options = job
    text, why = REFUSED[name]
    with tempfile.TemporaryDirectory(dir=options.scratch) as directory:
        source, program = Path(directory) / "program.cairo", Path(directory) / "program.json"
        source.write_text(text)
        sierra(route, source, program, options)
        answer = verdict(options, "source-sierra", source, program)
        require(answer["result"] == "refused" and why in answer["reason"], f"{name} {route}: {answer}")
    return 1


def nameless(program):
    """Removes the name of every panic result."""
    p, count = json.loads(program.read_bytes()), 0
    for t in p["type_declarations"]:
        for a in t["long_id"]["generic_args"][:1]:
            if (a.get("UserType", {}).get("debug_name") or "").startswith("core::panics::PanicResult"):
                a["UserType"]["debug_name"] = None
                count += 1
    require(count, "no panic result")
    program.write_text(json.dumps(p))


def refused_below(label, source, program, scratch, options, gas):
    """No backend gives a claim down to CASM for this source and this Sierra. The reason can come from the CASM
    pass, which reads the types first. Returns the number of refusals."""
    for backend in BACKENDS:
        answer = casm(backend, source, program, scratch, options, gas)
        require(answer["result"] == "refused" and answer["reason"] != NO_PRICE, f"{label} {backend}: {answer}")
    return len(BACKENDS)


def misread(job):
    """One pair of `MISREAD`, compiled without gas, with gas, and with a call that can run out of gas. The first text
    must be accepted with its own Sierra, and without a gas counter also down to CASM."""
    name, route, options = job
    text, other, why, _, unnamed = MISREAD[name]
    count = 0
    with tempfile.TemporaryDirectory(dir=options.scratch) as directory:
        scratch = Path(directory)
        source, program = scratch / "program.cairo", scratch / "program.json"
        for gas, counter in ((False, False), (True, False), (True, True)):
            label = f"{name} {route}{' with gas' if gas else ''}{' and a counter' if counter else ''}"
            own, wrong = (looping(text), looping(other)) if counter else (text, other)
            source.write_text(own)
            sierra(route, source, program, options, gas)
            require(counted(program) == counter, f"{label}: gas counter")
            answer = against(options, source, program, gas)
            require(answer["result"] == "accepted", f"{label}: {answer}")
            if not counter:
                for backend in BACKENDS:
                    answer = casm(backend, source, program, scratch, options, gas)
                    require(short(answer) in ("exact", "exact-words"), f"{label} {backend}: {answer}")
            source.write_text(wrong)
            sierra(route, source, program, options, gas)
            if unnamed:
                nameless(program)
            source.write_text(own)
            answer = against(options, source, program, gas)
            # With a call that can run out of gas the user type is the value of a real panic result.
            reasons = (why, UNREAD) if counter else (why,)
            require(answer["result"] == "refused" and any(x in answer["reason"] for x in reasons), f"{label}: {answer}")
            count += 1 + refused_below(label, source, program, scratch, options, gas)
    return count


def unnamed_loop(job):
    """`FIB`, which has a claim down to CASM with gas, after its panic results have lost their names. The CASM pass
    knows the types by their identifiers, so here the comparison with the source refuses it."""
    _, route, options = job
    with tempfile.TemporaryDirectory(dir=options.scratch) as directory:
        scratch = Path(directory)
        source, program = scratch / "program.cairo", scratch / "program.json"
        source.write_text(FIB)
        sierra(route, source, program, options, True)
        nameless(program)
        for backend in BACKENDS:
            answer = casm(backend, source, program, scratch, options, True)
            require(answer["result"] == "refused" and NO_FORM in answer["reason"], f"nameless {route} {backend}: {answer}")
    return len(BACKENDS)


def short_string(text):
    return int.from_bytes(text.encode(), "big")


def message(job):
    """One pair of `MESSAGES` on one front end, with both backends."""
    name, route, options, gas = job
    *texts, words, claim = MESSAGES[name]
    count = 0
    with tempfile.TemporaryDirectory(dir=options.scratch) as directory:
        scratch = Path(directory)
        sources, programs = [], []
        for i, text in enumerate(texts):
            (scratch / str(i)).mkdir()
            sources.append(scratch / str(i) / "program.cairo")
            programs.append(scratch / f"{i}.json")
            sources[i].write_text(text)
            sierra(route, sources[i], programs[i], options, gas)
            require(counted(programs[i]) == claim.startswith("sound-only"), f"{name} {route}: gas counter")
        for backend in BACKENDS:
            label = f"{name} {route} {backend}{' with gas' if gas else ''}"
            files = [lowered(backend, p, scratch, options, gas, f"{i}-") for i, p in enumerate(programs)]
            require(None not in files, f"{label}: no price")
            code = [[int(x, 0) for x in json.loads(f[0].read_bytes())["bytecode"]] for f in files]
            changed = {x for a, b in zip(*code) for x in (a, b) if a != b}
            require(words is None or len(code[0]) == len(code[1]) and changed == {short_string(w) for w in words},
                    f"{label}: the CASM differs in more than the message: {changed}")
            for i in range(2):
                own = verdict(options, "source-casm", sources[i], programs[i], *files[i], more=plain(gas))
                require(short(own) == claim, f"{label}: text {i}: {own}")
                (other, cert, costs), mine = files[1 - i], files[i]
                for what, wrong in (("the program", (programs[1 - i], other, cert, costs)),
                                    ("the CASM", (programs[i], other, cert, mine[2])),
                                    ("only the code", (programs[i], other, *mine[1:])),
                                    ("only the costs", (programs[i], *mine[:2], costs))):
                    answer = verdict(options, "source-casm", sources[i], *wrong, more=plain(gas))
                    require(answer["result"] == "refused", f"{label}: text {i} with {what} of the other one: {answer}")
                    reasons = {"the program": ("not proved that the Sierra result",),
                               "only the costs": ("another Sierra file", "OBL-META-SOLVE")}.get(what, ("",))
                    require(any(x in answer["reason"] for x in reasons), f"{label}: {what}: {answer}")
                    count += 1
    return count


def mute(job):
    """`FIB` whose run out of gas has other words. The source gives the words of a run out of gas, so this is wrong
    although the program panics in the right place."""
    _, route, options = job
    with tempfile.TemporaryDirectory(dir=options.scratch) as directory:
        scratch = Path(directory)
        source, program = scratch / "program.cairo", scratch / "program.json"
        source.write_text(FIB)
        sierra(route, source, program, options, True)
        p, count = json.loads(program.read_bytes()), 0
        for t in p["type_declarations"]:
            args = t["long_id"]["generic_args"]
            if t["long_id"]["generic_id"] == "Const" and "Value" in args[-1]:
                limbs = args[-1]["Value"][1]
                if sum(x << 32 * k for k, x in enumerate(limbs)) == short_string("Out of gas"):
                    limbs[0] ^= 1
                    count += 1
        require(count == 1, f"mute {route}: {count} messages")
        program.write_text(json.dumps(p))
        for backend in BACKENDS:
            answer = casm(backend, source, program, scratch, options, True)
            require(answer["result"] == "refused" and "not proved that the Sierra result" in answer["reason"],
                    f"mute {route} {backend}: {answer}")
    return len(BACKENDS)


def endless(job):
    """A Sierra program that calls itself without end. Its names make the function on the cycle a helper of the
    corelib, which the source does not have."""
    _, route, options = job
    with tempfile.TemporaryDirectory(dir=options.scratch) as directory:
        folder = Path(directory)
        source, program, renamed = (folder / x for x in ("program.cairo", "program.json", "renamed.json"))
        source.write_text(SPIN)
        sierra(route, source, program, options)
        names = re.findall(r'"debug_name": ?"([\w:]+::spin)"', program.read_text())
        require(names, f"endless {route}: no function `spin`")
        renamed.write_text(program.read_text().replace(f'"{names[0]}"', '"core::spin"'))
        source.write_text(SAME)
        answer = verdict(options, "source-sierra", source, renamed)
        require(answer["result"] == "refused" and "has a cycle" in answer["reason"], f"endless {route}: {answer}")
        # The limit of the claim, not a wish: nothing refuses it here, so the result must say so.
        source.write_text(COUNT)
        answer = verdict(options, "source-sierra", source, renamed)
        require(short(answer) == "exact" + ENDING, f"endless {route}: {answer}")
    return 1


def stale(job):
    """`x - y` with a copy of the range-check pointer at its start, which every exit returns."""
    _, route, options = job
    with tempfile.TemporaryDirectory(dir=options.scratch) as directory:
        source, program = Path(directory) / "program.cairo", Path(directory) / "program.json"
        source.write_text(SUB)
        sierra(route, source, program, options)
        p = json.loads(program.read_bytes())
        f, old = p["funcs"][0], {"id": 10**6, "debug_name": None}
        require(f["entry_point"] == 0 and "RangeCheck" in f["signature"]["param_types"][0]["debug_name"],
                f"stale {route}: no range check first")
        end = min([g["entry_point"] for g in p["funcs"][1:]], default=len(p["statements"]))
        returns = [s["Return"] for s in p["statements"][:end] if "Return" in s]
        for row in returns:
            row[0] = old
        for s in p["statements"]:
            for b in s.get("Invocation", {}).get("branches", ()):
                if b["target"] != "Fallthrough":
                    b["target"]["Statement"] += 1
        for g in p["funcs"][1:]:
            g["entry_point"] += 1
        dup, rc = {"id": 10**6, "debug_name": "dup<RangeCheck>"}, f["params"][0]["id"]
        p["libfunc_declarations"].append({"id": dup, "long_id": {
            "generic_id": "dup", "generic_args": [{"Type": f["signature"]["param_types"][0]}]}})
        p["statements"].insert(0, {"Invocation": {"libfunc_id": dup, "args": [rc], "branches": [
            {"target": "Fallthrough", "results": [rc, old]}]}})
        require(returns, f"stale {route}: no return")
        program.write_text(json.dumps(p))
        answer = verdict(options, "source-sierra", source, program)
        # The limit of the claim, not a wish.
        require(short(answer) == "panic-results", f"stale {route}: {answer}")
        done = subprocess.run([str(options.oracle), "casm", str(program), "-o", str(program.with_suffix(".casm"))],
                              text=True, capture_output=True, timeout=600)
        require(done.returncode != 0 and "dup<RangeCheck>" in done.stderr, f"stale {route}: {done.stderr[-400:]}")
    return 0


def order(job):
    """One text whose result depends on the order of evaluation."""
    name, route, options = job
    text, values = ORDERS[name]
    with tempfile.TemporaryDirectory(dir=options.scratch) as directory:
        source, program = Path(directory) / "program.cairo", Path(directory) / "program.json"
        source.write_text(text)
        sierra(route, source, program, options)
        run_, answer = witness(program, options), verdict(options, "source-sierra", source, program)
        expected = [str(v % PRIME) for v in values]
        require(run_ == {"status": "success", "values": expected}, f"order: {name} {route}: {run_}")
        require(short(answer) == "exact", f"order: {name} {route}: {answer}")
    return 0


def cause(text):
    """The part of the check that a reason comes from."""
    if not text.startswith("refused"):
        return text
    return "refused by the source reader" if "source reader" in text else (
        "refused by the compiler" if "compiler refuses" in text else "refused")


def summarize(results):
    out = {}
    for route in ROUTES:
        rows = [r[route] for r in results.values() if route in r]
        out[route] = {"source to Sierra": Counter(cause(r["sierra"]) for r in rows)}
        for backend in BACKENDS:
            out[route][f"source to CASM, {backend}"] = Counter(cause(r["casm"][backend]) for r in rows if "casm" in r)
        for key, label in (("with-gas", "with gas and no counter"), ("metered", "with a gas counter")):
            some = [r[key] for r in rows if key in r]
            out[route][f"{label}, source to Sierra"] = Counter(cause(r["sierra"]) for r in some)
            for backend in BACKENDS:
                out[route][f"{label}, source to CASM, {backend}"] = Counter(
                    cause(r["casm"][backend]) for r in some if "casm" in r)
    return out


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("programs", nargs="*", help="corpus programs. The default is all of them")
    parser.add_argument("--jobs", type=int, default=int(os.environ.get("HC_CHECK_JOBS", "2")))
    parser.add_argument("--update", action="store_true", help="rewrite tools/source_sierra.json")
    parser.add_argument("--mutants", type=int, default=8,
                        help="Sierra and source mutants for each accepted program and front end. 0: all, not compared")
    parser.add_argument("--checker", type=Path, default=ROOT / "checker/.lake/build/bin/hc-check")
    parser.add_argument("--oracle", type=Path, default=ROOT / "rs/target/release/hc-oracle")
    parser.add_argument("--rust", type=Path, default=ROOT / "rs/target/release/hc")
    parser.add_argument("--hs", type=Path, required=True)
    parser.add_argument("--scratch", type=Path, help="folder for temporary files")
    options = parser.parse_args()
    names = options.programs or sorted(p.name for p in CORPUS.iterdir() if p.is_dir())
    require(names, "no corpus")
    require(not options.update or not options.programs and options.mutants == parser.get_default("mutants"),
            "--update needs the whole corpus and the default mutants")
    results, failures, refused, slowest, mutants, runs = {}, [], 0, 0.0, 0, []
    with tempfile.TemporaryDirectory(dir=options.scratch) as directory, ThreadPoolExecutor(options.jobs) as pool:
        options.runs = Path(directory)
        rows = [pool.submit(check, (n, r, options)) for n in names for r in ROUTES]
        tests = [pool.submit(control, (n, r, options, gas)) for n in (*CONTROLS, "edits") for r in ROUTES
                 for gas in (False, True)]
        tests += [pool.submit(starve, ("starved", r, options)) for r in ROUTES]
        tests += [pool.submit(misread, (n, r, options)) for n in MISREAD for r in MISREAD[n][3]]
        tests += [pool.submit(message, (n, r, options, gas)) for n in MESSAGES for r in ROUTES
                  for gas in ((True,) if MESSAGES[n][3].startswith("sound-only") else (False, True))]
        tests += [pool.submit(f, ("", r, options)) for f in (unnamed_loop, mute) for r in ROUTES]
        tests += [pool.submit(endless, ("endless", r, options)) for r in ROUTES]
        tests += [pool.submit(stale, ("stale", r, options)) for r in ROUTES]
        tests += [pool.submit(order, (n, r, options)) for n in ORDERS for r in ROUTES]
        tests += [pool.submit(refusal, (n, r, options)) for n in REFUSED for r in ROUTES]
        for future in rows:
            try:
                name, route, result, seconds, tried = future.result()
                mutants += tried
                results.setdefault(name, {})[route] = result
                slowest = max(slowest, seconds)
            except (ValueError, subprocess.SubprocessError, OSError) as error:
                failures.append(str(error))
        for future in tests:
            try:
                refused += future.result()
            except (ValueError, subprocess.SubprocessError, OSError, StopIteration) as error:
                failures.append(f"control: {error}")
        kept = sorted(json.loads(x.read_bytes()) for x in options.runs.glob("*/row"))
        parts = [(k, kept[k::options.jobs], options) for k in range(options.jobs) if kept[k::options.jobs]]
        for future in [pool.submit(replayed, x) for x in parts]:
            try:
                runs += future.result()
            except (ValueError, subprocess.SubprocessError, OSError) as error:
                failures.append(str(error))
    if options.update and not failures:
        EXPECTED.write_text(json.dumps(results, indent=1, sort_keys=True) + "\n")
    expected = json.loads(EXPECTED.read_bytes()) if EXPECTED.exists() else {}
    if not options.programs and set(expected) != set(results):
        failures.append("the programs differ from tools/source_sierra.json")
    survivors = {f"{n} {r}{label}": x["survivors"] for n in results for r, y in results[n].items()
                 for label, x in (("", y), (" with gas", y.get("metered", y.get("with-gas", {})))) if x.get("survivors")}
    if options.mutants == parser.get_default("mutants"):
        failures += [f"{n}: {results[n]}, recorded {expected.get(n)}"
                     for n in sorted(results) if results[n] != expected.get(n)]
    print(json.dumps(dict(summary=summarize(results), wrong_programs_refused=refused, mutants=mutants,
                          accepted_mutants=survivors, slowest_seconds=round(slowest, 2), vm_runs={
                              "programs": len(runs), "placements": sum(x["placements"] for x in runs),
                              "that panic": sum(x["panics"] for x in runs),
                              "changed cells refused": sum(x["changes_refused"] for x in runs),
                              "changed cells with the same outcome": sum(x["changes_accepted"] for x in runs)},
                          failures=len(failures)), indent=1, sort_keys=True))
    if failures:
        raise SystemExit("\n".join(["source-to-Sierra check failed", *failures]))


if __name__ == "__main__":
    sys.exit(main())
