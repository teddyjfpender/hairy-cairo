"""Test the proof that two functions do the same (`hc-check sierra-same`).

Compile small programs and changed versions of them with the pinned Cairo 2.22.0 compiler. Harmless
changes have to be proved. A changed behaviour must never be: the answer is `not decided`. Then change
one place of a proved Sierra program at a time. Then run one program for each libfunc that the checker
computes, and compare what it returns with what the checker says. At last compare the class of each
libfunc with the signatures of the pinned compiler. Run after building hc-oracle, hc-check and the pinned
corpus.
"""

import argparse
from copy import deepcopy
import json
import os
from pathlib import Path
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_sierra_traces import CORPUS, identifier, read, require, run, save  # noqa: E402

BASE = """
#[derive(Drop, Copy)]
struct Order { price: u128, amount: u128, open: bool }
#[inline(never)]
fn fee(price: u128, rate: u128) -> u128 { price * rate / 1000 }
#[inline(never)]
fn total(n: u128) -> u128 { if n == 0 { 0 } else { n + total(n - 1) } }
fn settle(order: Order, rate: u128) -> Result<u128, felt252> {
    if !order.open { return Result::Err('closed'); }
    let cost = order.price * order.amount;
    assert(cost != 0, 'empty');
    let fee = fee(cost, rate);
    Result::Ok(cost - fee)
}
fn main(price: u128, amount: u128, rate: u128) -> felt252 {
    let mut log: Array<felt252> = array![];
    match settle(Order { price, amount, open: true }, rate) {
        Result::Ok(x) => { log.append(x.into()); log.append(1); },
        Result::Err(e) => { log.append(e); log.append(2); },
    }
    log.append(total(amount).into());
    core::poseidon::poseidon_hash_span(log.span())
}
"""
# Each change replaces some texts by others.
HARMLESS = {
    "the same source": [],
    "other names": [("cost", "gross"), ("Order", "Trade"), ("log", "journal")],
    "a helper inlined by attribute": [("#[inline(never)]\nfn fee", "#[inline(always)]\nfn fee")],
    "a helper inlined by hand": [("let fee = fee(cost, rate);", "let fee = cost * rate / 1000;")],
    "a new helper": [
        ("log.append(total(amount).into());", "record(ref log, amount);"),
        ("fn main(", "#[inline(never)]\nfn record(ref log: Array<felt252>, n: u128)"
                     " { log.append(total(n).into()); }\nfn main(")],
    "other order of parameters": [
        ("fn fee(price: u128, rate: u128)", "fn fee(rate: u128, price: u128)"),
        ("fee(cost, rate)", "fee(rate, cost)")],
    "other order of members": [("price: u128, amount: u128, open: bool", "open: bool, amount: u128, price: u128")],
    "a match for a condition": [
        ("if !order.open { return Result::Err('closed'); }",
         "match order.open { true => {}, false => { return Result::Err('closed'); } }")],
    "calculations in another order": [
        ("    let cost = order.price * order.amount;\n    assert(cost != 0, 'empty');\n    let fee = fee(cost, rate);\n",
         "    let cost = order.price * order.amount;\n    let fee = if cost == 0 { 0 } else { fee(cost, rate) };\n"
         "    assert(cost != 0, 'empty');\n")],
    "a comparison with one": [("assert(cost != 0, 'empty')", "assert(cost >= 1, 'empty')")],
    "a comparison turned round": [("assert(cost != 0, 'empty')", "assert(!(cost < 1), 'empty')")],
    "a constant written as a sum": [("log.append(1)", "log.append(half(2))"), ("fn main(", "#[inline(never)]\nfn half(n: felt252) -> felt252 { n - 1 }\nfn main(")],
    "a condition the other way round": [
        ("if n == 0 { 0 } else { n + total(n - 1) }", "if n != 0 { total(n - 1) + n } else { 0 }")],
    "an unused function": [("fn main(", "#[inline(never)]\nfn extra(n: u128) -> u128 { n / 7 }\nfn main(")],
}
CHANGED = {
    "another rate": [("/ 1000", "/ 10000")],
    "another code": [("log.append(1)", "log.append(3)")],
    "another message": [("'empty'", "'nothing'")],
    "a dropped check": [("assert(cost != 0, 'empty');", "")],
    "a swapped condition": [("open: true", "open: false")],
    "another order in the log": [("log.append(x.into()); log.append(1);", "log.append(1); log.append(x.into());")],
    "swapped arguments": [("fee(cost, rate)", "fee(rate, cost)")],
    "another sum": [("n + total(n - 1)", "n + n + total(n - 1)")],
    "a comparison with two": [("assert(cost != 0, 'empty')", "assert(cost >= 2, 'empty')")],
    "a check on another value": [("assert(cost != 0, 'empty')", "assert(order.price != 0, 'empty')")],
    "a rounding step": [("price * rate / 1000", "price / 1000 * rate")],
}
# A function that calls itself, and a caller that hands on its result. Another compiler version can take
# the result apart and put it together again. That needs the ways in which the function returns.
SEARCH = """
#[derive(Drop)]
struct Mark {}
type Found = Result<u128, (Mark, felt252)>;
#[inline(never)]
fn find(n: u128, key: felt252) -> Found {
    if n == 0 { return Result::Err((Mark {}, key)); }
    if n % 7 == 3 { return Result::Ok(n); }
    find(n - 1, key + 1)
}
#[inline(never)]
fn pass(key: felt252) -> felt252 { key }
fn main(n: u128, key: felt252) -> Found { find(n, key) }
"""
REBUILT = ("{ match find(n, key) { Result::Ok(x) => Result::Ok(x),"
           " Result::Err((_, e)) => Result::Err((Mark {}, pass(e))) } }")
REBUILDS = {
    "the same result, rebuilt": (True, REBUILT),
    "a rebuilt result with another number": (False, REBUILT.replace("Result::Ok(x),", "Result::Ok(x + 1),")),
    "a rebuilt result with another error": (False, REBUILT.replace("pass(e)", "pass(e + 1)")),
    "a rebuilt result of another search": (False, REBUILT.replace("find(n, key)", "find(n, key + 1)")),
}

# Values grow with each hash, and the checker gives large ones new names. It must do this for both programs
# at once, or it cannot see that the last hash is the same in both.
HASHES = """
use core::poseidon::hades_permutation;
#[inline(never)]
fn part(n: u256) -> u256 { n / 7 }
#[inline(never)]
fn parts(n: u256) -> u256 { part(part(n)) }
fn main(a: felt252, b: felt252) -> u256 {
    let (x, y, z) = hades_permutation(a, b, 2);
    HASH
    part(part((x + y + z).into()))
}
""".replace("HASH", "let (x, y, z) = hades_permutation(x + a, y + b, z);\n" * 9)
HASHED = {
    "a helper after many hashes": (True, "parts((x + y + z).into())"),
    "another sum after many hashes": (False, "parts((x + y + z).into()) + 1"),
    "another hash after many hashes": (False, "part(part((x + y + z + 1).into()))"),
}
# The compiler gives the function of a loop the variables in the order of their use. After the first round
# the sum is `x` in both versions, so equal values do not tell which variable is which.
LOOP = """
fn main(x: felt252, y: felt252, n: u32) -> felt252 {
    let mut s = 0;
    let mut t = 0;
    let mut i: u32 = 0;
    while i != n { s = s + x; t = t + s * y; i += 1; }
    s + t
}
"""
LOOPED = {
    "a loop that uses a variable earlier": (True, "s = x + s; t = t + s * y;"),
    "a loop that uses all variables in another order": (True, "s = x + s; t = y * s + t;"),
    "a loop with another sum": (False, "s = x - s; t = t + s * y;"),
    "a loop with two variables exchanged": (False, "s = y + s; t = t + s * x;"),
    "a loop with two sums exchanged": (True, "t = x + t; s = t * y + s;"),
}
FAMILIES = [(SEARCH, "{ find(n, key) }", REBUILDS), (HASHES, "part(part((x + y + z).into()))", HASHED),
            (LOOP, "s = s + x; t = t + s * y;", LOOPED)]


def compile_(args, work, edits, source=BASE):
    for old, new in edits:
        require(old in source, f"no text {old!r}")
        source = source.replace(old, new)
    (work / "case.cairo").write_text(source, encoding="utf-8")
    run([args.oracle, "compile", work / "case.cairo", "-o", work / "case.json"])
    return read(work / "case.json")


def position(doc, name):
    found = [i for i, f in enumerate(doc["funcs"]) if f["id"]["debug_name"].split("::")[-1] == name]
    require(len(found) == 1, f"functions with the name {name}: {found}")
    return found[0]


# The weaker claims: the word that asks for one, the name of its answer, and a part of its premise.
WEAKER = {"steady-reads": ("same apart from reads", "changes nothing"),
          "any-panic-data": ("same apart from panic data", "the data of the panic can differ"),
          "enough-gas": ("same apart from running out of gas", "a withdrawal of gas fails were left out")}


def judge(args, work, old, new, same, label, pairs=None, weaker=None):
    """One answer, whose exit code, words and evidence agree."""
    word = WEAKER[weaker][0] if weaker else "same"
    save(work / "old.json", old)
    save(work / "new.json", new)
    pairs = pairs or [(position(old, "main"), position(new, "main"))]
    out = json.loads(run([args.checker, "sierra-same", work / "old.json", work / "new.json",
                          *(f"{i}:{j}" for i, j in pairs), *filter(None, [weaker])], 0 if same else 2).stdout)
    told = {name for name, (_, premise) in WEAKER.items() if premise in out.get("premise", "")}
    require(told == set(filter(None, [weaker])), f"{label}: the premise: {out}")
    require(out["format"] == "hc-check/same/v1" and "runs out of gas" in out["exception"], f"{label}: {out}")
    for row, (i, j) in zip(out["functions"], pairs, strict=True):
        require((row["old"], row["new"]) == (i, j), f"{label}: {row}")
        if same:
            require(row["result"] == word and row["evidence"] == "proved", f"{label}: {row}")
        else:
            require(row["result"] == "not decided" and "evidence" not in row and row["obstacle"]["reason"]
                    and all(type(row["obstacle"][k]) is int for k in ("old_statement", "new_statement")),
                    f"{label}: {row}")


def renumbered(doc):
    """Other numbers for all types, libfuncs, functions and variables, and other places for the code."""
    doc = deepcopy(doc)
    size = len(doc["statements"])
    # A second copy of the code comes first, so every statement moves.
    def moved(row):
        row = deepcopy(row)
        for branch in row.get("Invocation", {}).get("branches", []):
            if branch["target"] != "Fallthrough":
                branch["target"]["Statement"] += size
        return row
    doc["statements"] += [moved(row) for row in doc["statements"]]
    for f in doc["funcs"]:
        f["entry_point"] += size
    doc["funcs"].reverse()

    def walk(x, table):
        if isinstance(x, list):
            for y in x:
                walk(y, table)
        elif isinstance(x, dict):
            for key, y in x.items():
                if key in table and isinstance(y, dict) and "id" in y:
                    y["id"] = table[key](y["id"])
                else:
                    walk(y, table)
    far = lambda n: 10**8 - 3 * n
    for row in doc["type_declarations"] + doc["libfunc_declarations"]:
        row["id"]["id"] = far(row["id"]["id"])
    table = {"Type": far, "UserFunc": lambda n: n + 77, "libfunc_id": far, "ty": far}
    walk(doc["type_declarations"], table)
    walk(doc["libfunc_declarations"], table)
    walk(doc["statements"], table)
    for f in doc["funcs"]:
        f["id"]["id"] += 77
        for key in ("param_types", "ret_types"):
            for t in f["signature"][key]:
                t["id"] = far(t["id"])
        for x in f["params"]:
            x["ty"]["id"] = far(x["ty"]["id"])
            x["id"]["id"] += 9
    for row in doc["statements"]:
        use = row.get("Invocation")
        for x in use["args"] + [r for b in use["branches"] for r in b["results"]] if use else row["Return"]:
            x["id"] += 9
    return doc


def forgeries(args, work, doc):
    """Change one place of `total`. It subtracts only from numbers above zero, so the message for a failed
    subtraction is code that never runs. The checker sees that."""
    libs = {d["id"]["id"]: d["long_id"] for d in doc["libfunc_declarations"]}
    at = position(doc, "total")
    start = doc["funcs"][at]["entry_point"]
    end = min([f["entry_point"] for f in doc["funcs"] if f["entry_point"] > start] + [len(doc["statements"])])
    judge(args, work, doc, doc, True, "one function", [(at, at)])
    signature = {f["id"]["id"]: (f["signature"]["param_types"], f["signature"]["ret_types"]) for f in doc["funcs"]}
    names = {f["id"]["id"]: f["id"]["debug_name"] for f in doc["funcs"]}
    callee = lambda lib: lib["generic_args"][0]["UserFunc"]["id"]
    seen = {}

    def forge(label, change, dead=False):
        new = deepcopy(doc)
        change(new)
        judge(args, work, doc, new, dead, label, [(at, at)])
        kind = label.split(": ")[1]
        seen[kind] = seen.get(kind, 0) + 1

    def swap(i, lib):
        return lambda new: new["statements"][i]["Invocation"].update(libfunc_id=identifier(lib))

    for i in range(start, end):
        use = doc["statements"][i].get("Invocation")
        if use is None:
            continue
        lib = libs[use["libfunc_id"]["id"]]
        name = lib["generic_id"]
        if name == "u128_overflowing_add":
            other = next(n for n, d in libs.items() if d["generic_id"] == "u128_overflowing_sub")
            forge(f"{i}: another operation", swap(i, other))
        if name == "const_as_immediate":
            def change(new, t=lib["generic_args"][0]["Type"]["id"]):
                row = next(d for d in new["type_declarations"] if d["id"]["id"] == t)
                row["long_id"]["generic_args"][1] = {"Value": [1, [77]]}
            forge(f"{i}: another constant", change)
        if name == "function_call":
            other = next((n for n, d in libs.items() if d["generic_id"] == name and callee(d) != callee(lib)
                          and signature[callee(d)] == signature[callee(lib)]), None)
            if other is not None:
                dead = str(int.from_bytes(b"u128_sub Overflow")) in names[callee(lib)]
                forge(f"{i}: {'a callee that never runs' if dead else 'another callee'}", swap(i, other), dead)
    require(set(seen) == {"another operation", "another constant", "another callee", "a callee that never runs"},
            f"forgeries: {seen}")
    return sum(seen.values())


# The number of operands of each function that the checker computes, after its cursors.
OPERANDS = {
    "keep": 1, "second": 2, "copy": 1, "const": 0, "split": 1, "init": 1, "pick": 1, "not": 1, "equal": 2,
    "is-zero": 1, "wide-zero": 1, "add": 2, "sub": 2, "mul": 2, "base": 1, "below": 1, "constrain": 1,
    "trim": 1, "trim-last": 1, "over-sub": 2, "over-add": 2, "divide": 2, "append": 2, "length": 1,
    "front": 1, "tag": 1, "halves": 1, "which": 1,
}
MOVERS = {"keep", "second", "copy", "nothing", "build", "split", "init", "pick"}
# Types that count what a program uses.
CURSORS = {"RangeCheck", "RangeCheck96", "Pedersen", "Poseidon", "Bitwise", "EcOp", "GasBuiltin", "System",
           "SegmentArena", "AddMod", "MulMod"}
# The system calls that only read, with the operands that the answer does not depend on.
READERS = {"storage_read_syscall": 1, "get_execution_info_syscall": 2, "get_execution_info_v2_syscall": 2,
           "get_execution_info_v3_syscall": 2}
READS = """
use starknet::SyscallResultTrait;
use starknet::syscalls::{
    get_execution_info_syscall, get_execution_info_v2_syscall, get_execution_info_v3_syscall, storage_read_syscall,
    storage_write_syscall,
};
fn load(key: felt252) -> felt252 { storage_read_syscall(0, key.try_into().unwrap()).unwrap_syscall() }
fn main(key: felt252) -> felt252 {
    let first = load(key);
    let one = get_execution_info_syscall().unwrap_syscall().unbox().caller_address;
    let two = get_execution_info_v2_syscall().unwrap_syscall().unbox().caller_address;
    let three = get_execution_info_v3_syscall().unwrap_syscall().unbox().caller_address;
    let second = load(key + 1);
    storage_write_syscall(0, key.try_into().unwrap(), first).unwrap_syscall();
    one.into() + two.into() + three.into() + first + second
}
"""
# Whether the weaker proof covers the change. The other one covers none of them.
READ_EDITS = {
    "reads in another order": (True, [("    let second = load(key + 1);\n", ""),
                                      ("    let first = load(key);\n", "    let second = load(key + 1);\n    let first = load(key);\n")]),
    "a read that is made twice": (True, [("    let second = load(key + 1);\n", "    load(key + 1);\n    let second = load(key + 1);\n")]),
    "a read of a slot that was written": (False, [("+ first + second", "+ load(key) + second")]),
    "a read of another slot": (False, [("load(key + 1)", "load(key + 2)")]),
    # Each version alone would do. The refusal is about the domain, not about a difference.
    "another address domain": (False, [("    let second = load(key + 1);\n",
        "    let second = storage_read_syscall(1, (key + 1).try_into().unwrap()).unwrap_or(0);\n")]),
    "an address domain that is not known": (False, [("    let second = load(key + 1);\n",
        "    let domain: u32 = key.try_into().unwrap();\n"
        "    let second = storage_read_syscall(domain, (key + 1).try_into().unwrap()).unwrap_syscall();\n")]),
    "a domain that a helper gets": (True, [
        ("fn main(", "#[inline(never)]\nfn at(domain: u32, key: felt252) -> felt252 {\n"
         "    storage_read_syscall(domain, key.try_into().unwrap()).unwrap_syscall()\n}\nfn main("),
        ("    let second = load(key + 1);\n", "    at(0, key + 1);\n    let second = at(0, key + 1);\n")]),
    "another field of the execution info": (False, [("get_execution_info_v2_syscall().unwrap_syscall().unbox().caller_address",
                                                     "get_execution_info_v2_syscall().unwrap_syscall().unbox().contract_address")]),
}
# A call that only reads comes between two reads of one slot.
AGAIN = """
use starknet::SyscallResultTrait;
use starknet::syscalls::{storage_read_syscall, storage_write_syscall};
#[inline(never)]
fn load(key: felt252) -> u128 {
    let word = storage_read_syscall(0, key.try_into().unwrap()).unwrap_syscall();
    word.try_into().expect('no u128')
}
fn main(a: u256) -> u256 {
    let total = load(1);
    if total == 0 { return load(2).into(); }
    let index = load(2);
    index.into() + a / load(1).into()
}
"""
AGAIN_EDITS = {
    "a value that is kept over a call": (True, [("a / load(1).into()", "a / total.into()")]),
    "a value that is kept over a write": (False, [("a / load(1).into()", "a / total.into()"), (
        "    index.into()", "    storage_write_syscall(0, 1.try_into().unwrap(), 9).unwrap_syscall();\n    index.into()")]),
    "the value of another slot": (False, [("a / load(1).into()", "a / load(3).into()")]),
}
PANICS = """
use starknet::SyscallResultTrait;
use starknet::syscalls::storage_write_syscall;
fn check(a: u128, b: u128) { assert(b < a, 'second'); }
fn main(a: u128, b: u128) -> u128 {
    assert(a < 100, 'first');
    storage_write_syscall(0, 5.try_into().unwrap(), a.into()).unwrap_syscall();
    check(a, b);
    a - b
}
"""
# Whether the weaker claim about panics covers the change.
PANIC_EDITS = {
    "another text": (True, [("'second'", "'other'")]),
    "two other texts": (True, [("'second'", "'other'"), ("'first'", "'one'")]),
    "more words in a panic": (True, [("assert(b < a, 'second');", "if b >= a { core::panics::panic(array!['second', b.into()]) }")]),
    "a check that moves over a system call": (False, [("    check(a, b);\n", ""),
                                                      ("'first');\n", "'first');\n    check(a, b);\n")]),
    "another text and another border": (False, [("'second'", "'other'"), ("a < 100", "a < 101")]),
    "another text and another result": (False, [("'second'", "'other'"), ("    a - b\n", "    b\n")]),
    "a return in place of a panic": (False, [("    check(a, b);\n", "    if b >= a { return 0; }\n")]),
}
# The second variant of an ordinary result is no panic.
ERRORS = """
fn main(a: felt252) -> Result<felt252, felt252> { if a == 0 { Result::Err(1) } else { Result::Ok(a) } }
"""
ERROR_EDITS = {"another error that is returned": (False, [("Result::Err(1)", "Result::Err(2)")])}
# Another version of the compiler can ask for gas at other places.
GAS = """
fn asked() { if core::gas::withdraw_gas().is_none() { core::panic_with_felt252('gas') } }
fn sum(n: u32) -> u32 { if n == 0 { 0 } else { n + sum(n - 1) } }
fn main(a: u32) -> u32 {
    asked();
    assert(a < 100, 'large');
    sum(a)
}
"""
GAS_EDITS = {
    "one more question for gas": (True, [("    sum(a)\n", "    asked();\n    sum(a)\n")]),
    "another text without gas": (True, [("'gas'", "'more gas'")]),
    "one more question and another result": (False, [("    sum(a)\n", "    asked();\n    sum(a + 1)\n")]),
    "one more question and another panic": (False, [("    sum(a)\n", "    asked();\n    sum(a)\n"), ("'large'", "'big'")]),
}
APART = [("enough-gas", GAS, GAS_EDITS), ("steady-reads", READS, READ_EDITS), ("steady-reads", AGAIN, AGAIN_EDITS),
         ("any-panic-data", PANICS, PANIC_EDITS), ("any-panic-data", ERRORS, ERROR_EDITS)]
# Libfuncs of 2.22.0 that the checker leaves out.
REFUSED = {"function_call", "coupon_call", "cheatcode"}


def declarations(args, path, seen):
    """The class of each libfunc has the form that Cairo gives it."""
    types = {d["id"]["id"]: d["long_id"]["generic_id"] for d in read(path)["type_declarations"]}
    ours = json.loads(run([args.checker, "sierra-declarations", path]).stdout)
    theirs = {s["id"]: s for s in json.loads(run([args.oracle, "signatures", path]).stdout)["signatures"]}
    for lib, name, kind, numbers in ours:
        if lib not in theirs:
            continue
        params = [p["type"] for p in theirs[lib]["params"]]
        results = [[r["type"] for r in b["results"]] for b in theirs[lib]["branches"]]
        shape = (len(params), [len(r) for r in results])
        good = True
        if kind in OPERANDS or kind in ("build", "nothing", "function"):
            k, *widths = numbers
            operands = len(params) - k
            good = shape[1] == [k + n for n in widths] and all(b[:k] == params[:k] for b in results)
            if kind == "nothing":
                good &= operands in (0, 1)
            elif kind != "function":
                good &= operands == OPERANDS.get(kind, operands)
            # Only libfuncs that move values of any type may have a cursor among the other operands.
            good &= kind in MOVERS or not any(types[p] in CURSORS for p in params[k:])
        elif kind == "refund":
            good = shape == (1, [1])
        elif kind == "syscall":
            good = shape[1] == numbers and params[:2] == results[0][:2] == results[1][:2]
        elif kind == "withdraw":
            good = len(results) == 2 and params[:2] == results[0] == results[1]
        elif kind == "refused":
            good = name in REFUSED or name.startswith(("get_", "gas_", "coupon_"))
        else:
            good = kind in ("other", "squash")
        require(good, f"{path}: {name} is taken as {kind} {numbers}, Cairo has {params} -> {results}")
        seen.setdefault(kind, set()).add(name)
    # The weaker claim reads only these system calls in another way, with results of the same form.
    steady = json.loads(run([args.checker, "sierra-declarations", path, "steady-reads"]).stdout)
    for (lib, name, kind, numbers), other in zip(ours, steady, strict=True):
        if name not in READERS:
            require(other == [lib, name, kind, numbers], f"{path}: {name} is taken as {other}")
            continue
        hidden, cursors, *widths = other[3]
        require(other[2] == "read" and hidden == READERS[name] and cursors == 2
                and kind == "syscall" and numbers == [cursors + n for n in widths], f"{path}: {name} is taken as {other}")
        seen.setdefault("read", set()).add(name)
    # With enough gas a withdrawal gives its two cursors back and takes the first branch.
    funded = json.loads(run([args.checker, "sierra-declarations", path, "enough-gas"]).stdout)
    for (lib, name, kind, numbers), other in zip(ours, funded, strict=True):
        wanted = ["read", [2, 2, 0, 0]] if kind == "withdraw" else [kind, numbers]
        require(other == [lib, name, *wanted], f"{path}: {name} is taken as {other}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("oracle", type=os.path.abspath)
    parser.add_argument("checker", type=os.path.abspath)
    parser.add_argument("--corpus", type=Path, default=CORPUS)
    args = parser.parse_args()
    seen = {}
    with tempfile.TemporaryDirectory(prefix="hc-same-") as scratch:
        work = Path(scratch)
        base = compile_(args, work, [])
        for label, edits in HARMLESS.items():
            new = compile_(args, work, edits)
            judge(args, work, base, new, True, label)
            judge(args, work, new, base, True, label + ", backwards")
        for label, edits in CHANGED.items():
            judge(args, work, base, compile_(args, work, edits), False, label)
        for source, place, edits in FAMILIES:
            old = compile_(args, work, [], source)
            for label, (same, body) in edits.items():
                new = compile_(args, work, [(place, body)], source)
                judge(args, work, old, new, same, label)
                judge(args, work, new, old, same, label + ", backwards")
        for weaker, source, edits in APART:
            first = compile_(args, work, [], source)
            for label, (covered, texts) in edits.items():
                new = compile_(args, work, texts, source)
                for old, new, label in ((first, new, label), (new, first, label + ", backwards")):
                    judge(args, work, old, new, False, label)
                    judge(args, work, old, new, covered, f"{label}, with {weaker}", weaker=weaker)
        save(work / "reads.json", compile_(args, work, [], READS))
        judge(args, work, base, renumbered(base), True, "other numbers")
        forged = forgeries(args, work, base)
        run([args.checker, "sierra-same", work / "old.json", work / "new.json", "0:9999"], 3, "no function 9999")
        run([args.checker, "sierra-same", work / "old.json", work / "none.json", "0:0"], 3)
        save(work / "base.json", base)
        programs = [work / "base.json", work / "reads.json", *sorted(args.corpus.rglob("*.sierra.json"))]
        for path in programs:
            declarations(args, path, seen)
    require(len(programs) > 2, f"no programs in {args.corpus}")
    require(seen.pop("read") == set(READERS), "a system call that only reads was not tested")
    libs = sum(map(len, seen.values()))
    answers = [same for _, _, edits in FAMILIES for same, _ in edits.values()]
    weaker = [covered for _, _, edits in APART for covered, _ in edits.values()]
    harmless = 2 * len(HARMLESS) + 1 + 2 * answers.count(True)
    changed = len(CHANGED) + 2 * answers.count(False)
    print(f"same behaviour: {harmless} harmless changes proved, {changed} changed programs and "
          f"{forged - 1} forgeries not decided, {2 * weaker.count(True)} changes of reads, panics and gas proved "
          f"with a weaker claim and {2 * weaker.count(False)} not decided, {libs} libfuncs of {len(programs)} programs have the form that "
          "Cairo gives them")


if __name__ == "__main__":
    main()
