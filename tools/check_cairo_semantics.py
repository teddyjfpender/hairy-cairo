"""Compare the Lean semantics of Cairo source with the pinned 2.22.0 compiler.

`check_cairo_semantics.lean` evaluates each corelib operation at the edges of its types, six
corpus programs and the evaluation-order probes. This driver writes the Cairo text of the
operations and probes, compiles everything with the oracle, and runs the same calls. It also
resolves every corelib item that the operation table names. A compile error, a stuck run and an
unknown function are failures, never skips. Run after `make lean rs`:

  python3 -I tools/check_cairo_semantics.py --oracle rs/target/release/hc-oracle [--items]
"""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
CORELIB = Path.home() / ".cache/hairy-cairo/cairo-2.22.0/corelib/src"
VERSION = "2.22.0"
CORPUS = ("panic_path", "div_rem", "small_checks", "tuple_struct", "struct_option", "u128_math")
QUALIFIERS = re.compile(r"^(pub(\([a-z]+\))? )?(extern )?")

BINARY = {"add": "+", "sub": "-", "mul": "*", "div": "/", "rem": "%"}
COMPARE = {"lt": "<", "le": "<=", "gt": ">", "ge": ">=", "eq": "=="}
FIXED = {
    "add_felt252": "(a: felt252, b: felt252) -> felt252 { a + b }",
    "sub_felt252": "(a: felt252, b: felt252) -> felt252 { a - b }",
    "mul_felt252": "(a: felt252, b: felt252) -> felt252 { a * b }",
    "neg_felt252": "(a: felt252) -> felt252 { -a }",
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
    "panic_0": "() { panic(array![]) }",
    "panic_2": "(a: felt252, b: felt252) { panic(array![a, b]) }",
    "panic_append": "(a: felt252, b: felt252) { let mut d = array![a]; d.append(b); panic(d) }",
}
OPERATION_HEAD = """use core::num::traits::{OverflowingAdd, OverflowingSub, OverflowingMul};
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
    t = types[0]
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


def run(oracle, sierra, call):
    done = subprocess.run(
        [oracle, "run", sierra, "--no-gas", "--entry", f"::{call['name']}",
         *(f"--arg={x}" for x in call["args"])], capture_output=True, text=True, timeout=120)
    require(done.returncode == 0, f"{call['unit']}::{call['name']}: {done.stderr.strip()[:300]}")
    result = json.loads(done.stdout)
    return result["status"], result["values"]


def differs(call, observed):
    return (call["status"], call["values"]) != observed


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--oracle", type=Path, default=ROOT / "rs/target/release/hc-oracle")
    parser.add_argument("--items", action="store_true", help="print the corelib line of each item")
    args = parser.parse_args()
    oracle = args.oracle.resolve()
    version = subprocess.check_output([oracle, "version"], text=True)
    require(VERSION in version, f"the oracle is {version.strip()}, expected {VERSION}")

    rows = [json.loads(line) for line in subprocess.check_output(
        ["lake", "env", "lean", "-DwarningAsError=true", "--run",
         ROOT / "tools/check_cairo_semantics.lean"], cwd=ROOT / "spec", text=True).splitlines()]
    items = [row for row in rows if "item" in row]
    calls = [row for row in rows if "unit" in row]
    found = check_items(items)
    if args.items:
        for (file, text), line in sorted(found.items(), key=lambda x: (x[0][0], x[1])):
            print(f"{file}:{line}: {text}")

    names = {unit: list(dict.fromkeys(c["name"] for c in calls if c["unit"] == unit))
             for unit in ("operations", "order", *CORPUS)}
    require(set(names["order"]) == set(ORDER), "the probes differ between Lean and this tool")
    sources = {
        "operations": OPERATION_HEAD + "\n".join(map(operation, names["operations"])) + "\n",
        "order": ORDER_HEAD + "".join(
            f"fn {name}(mut x: felt252) -> {out} {{ {body} }}\n"
            for name, (out, body) in ORDER.items()),
        **{unit: (ROOT / "conformance/corpus" / unit / "program.cairo").read_text(encoding="utf-8")
           for unit in CORPUS},
    }
    jobs = int(os.environ.get("HC_CHECK_JOBS", "2"))
    with tempfile.TemporaryDirectory() as tmp:
        for unit, text in sources.items():
            (Path(tmp) / f"{unit}.cairo").write_text(text, encoding="utf-8")
            subprocess.run([oracle, "compile", "--no-gas", "-o", f"{unit}.json", f"{unit}.cairo"],
                           cwd=tmp, check=True, timeout=300)
        with ThreadPoolExecutor(jobs) as pool:
            observed = list(pool.map(
                lambda c: run(oracle, Path(tmp) / f"{c['unit']}.json", c), calls))
    bad = [(c, o) for c, o in zip(calls, observed) if differs(c, o)]
    for call, result in bad[:20]:
        print(f"[CAIRO-SEM] {call['unit']}::{call['name']}({', '.join(call['args'])}): "
              f"Lean {call['status']} {call['values']}, Cairo {result[0]} {result[1]}")
    # The comparison must notice an answer that reads tuples strictly from left to right.
    probe = next(k for k, c in enumerate(calls)
                 if c["name"] == "tuple_place" and c["args"] == ["1"])
    require(differs({**calls[probe], "values": ["1", "7"]}, observed[probe]),
            "the comparison accepts a strict tuple")
    panics = sum(status == "panic" for status, _ in observed)
    print(f"{len(calls)} calls of {len({(c['unit'], c['name']) for c in calls})} functions, "
          f"{panics} panics, {len(found)} corelib items, {len(bad)} mismatches")
    return 1 if bad else 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (ValueError, subprocess.SubprocessError, OSError) as error:
        sys.exit(f"[CAIRO-SEM] {error}")
