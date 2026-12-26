"""Test the comparison of gas behind `hc optimize --contract`.

Compare the value-level meaning of Sierra (`hc-check sierra-values`) with runs of the pinned
Cairo 2.22.0 compiler on its VM. Replay an accepted improvement and refuse changed ones. Run after
building hc, hc-oracle, hc-check and the pinned corpus.

HC_CHECK_JOBS programs run at the same time (2 if it is not set). `--only` is for work on one part, and `--list` shows
the groups. The gate runs all of them.
"""

import argparse
from copy import deepcopy
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _groups import Pool, Selection  # noqa: E402
from check_sierra_traces import (  # noqa: E402
    CORPUS, edge, identifier, pinned, products, read, require, run, save, ty,
)

CLAIM = "never costs more in value-level Sierra up to where the old program runs out of gas ("
MAX = 2**128 - 1
WORDS = [0, 1, 5, 2**127, MAX]
WIDTHS = (8, 16, 32, 64)
BUILTINS = {"RangeCheck", "RangeCheck96", "Bitwise", "Pedersen", "Poseidon", "EcOp", "AddMod", "MulMod",
            "SegmentArena", "GasBuiltin", "System", "BuiltinCosts"}
# Libfuncs with the gas counter that `Improve/Read.lean` models. It has to refuse all others.
ROOT = Path(__file__).resolve().parents[1]
MODELLED = {"withdraw_gas", "withdraw_gas_all", "redeposit_gas", "felt252_dict_squash"}
# The cheap branch of `work` gets gas back, so without its refunds the program reaches `END` with less.
SOURCE = """
#[inline(never)]
fn heavy(n: felt252) -> felt252 {
    core::pedersen::pedersen(core::pedersen::pedersen(n, 1), core::pedersen::pedersen(n, 2))
}
#[inline(never)]
fn work(n: felt252) -> felt252 {
    core::gas::withdraw_gas().expect('OOG');
    if n == 0 { 5 } else { heavy(n) }
}
fn main(n: felt252) -> (felt252, felt252) {
    let x = work(n);
    (x, END)
}
"""
RESERVE = """match core::gas::gas_reserve_create(100000) {
        Some(r) => { core::gas::gas_reserve_utilize(r); 1 },
        None => 0,
    }"""
SQUASH = """{
        let mut d: core::dict::Felt252Dict<felt252> = Default::default();
        d.insert(1, x); d.insert(1, 3); d.insert(1, 4);
        let y = d.get(1);
        d.squash();
        y
    }"""


class Extension:
    """Append functions to a pinned program and reuse its declarations."""

    def __init__(self, doc):
        self.doc = deepcopy(doc)
        self.types = {t["id"]["debug_name"]: t["id"]["id"] for t in self.doc["type_declarations"]}
        self.cases = []

    def declare(self, table, generic, *args):
        rows = self.doc[table]
        shape = [{k: v["id"]} if isinstance(v, dict) else {k: v} for a in args for k, v in a.items()]
        for row in rows:
            old = [{k: v["id"]} if isinstance(v, dict) else {k: v}
                   for a in row["long_id"]["generic_args"] for k, v in a.items()]
            if row["long_id"]["generic_id"] == generic and old == shape:
                return row["id"]["id"]
        n = max(row["id"]["id"] for row in rows) + 1
        row = {"id": identifier(n), "long_id": {"generic_id": generic, "generic_args": list(args)}}
        if table == "type_declarations":
            plain = generic in ("NonZero", *(f"u{n}" for n in WIDTHS))
            row["declared_type_info"] = {"storable": plain or generic in ("Bitwise", "Pedersen"),
                                         "droppable": plain or generic == "Uninitialized",
                                         "duplicatable": plain, "zero_sized": False}
        rows.append(row)
        return n

    def emit(self, name, args, *branches, param=None):
        """One statement. A second branch goes to a later `land`."""
        lib = self.declare("libfunc_declarations", name, *([] if param is None else param))
        labels = [{} for _ in branches[1:]]
        self.doc["statements"].append({"Invocation": {
            "libfunc_id": identifier(lib), "args": list(map(identifier, args)),
            "branches": [edge(branches[0])] + [edge(r, t) for r, t in zip(branches[1:], labels)]}})
        if labels:
            self.emit("branch_align", [], [])
        return labels[0] if labels else None

    def land(self, label):
        label["Statement"] = len(self.doc["statements"])
        self.emit("branch_align", [], [])

    def tag(self, n, var):
        self.emit("const_as_immediate", [], [var], param=[ty(self.literal(n))])

    def literal(self, n):
        digits = [n >> i & 0xffffffff for i in range(0, n.bit_length(), 32)]
        return self.declare("type_declarations", "Const", ty(self.types["u128"]),
                            {"Value": [int(n > 0), digits]})

    def ret(self, *values, builtin="RangeCheck", out="u128"):
        """The builtin pointer comes first if there are two results."""
        for value, name in zip(values, [builtin, out][-len(values):]):
            self.emit("store_temp", [value], [value], param=[ty(self.types[name])])
        self.doc["statements"].append({"Return": list(map(identifier, values))})

    def function(self, name, params, body, cases, rc="RangeCheck", out="u128", word="u128"):
        """Explicit parameters are words. Parameter 0 is the builtin when asked for."""
        kinds = [self.types[rc]] * params[0] + [self.types[word]] * params[1]
        result = [self.types[rc]] * params[0] + [self.types[out]]
        n = max(f["id"]["id"] for f in self.doc["funcs"]) + 1
        self.doc["funcs"].append({
            "id": {"id": n, "debug_name": f"probe::{name}"}, "entry_point": len(self.doc["statements"]),
            "signature": {"param_types": list(map(identifier, kinds)),
                          "ret_types": list(map(identifier, result))},
            "params": [{"id": identifier(i), "ty": identifier(t)} for i, t in enumerate(kinds)]})
        body(self)
        self.cases.append((name, len(self.doc["funcs"]) - 1, cases))


def probes(doc):
    """One function for each observed word."""
    p = Extension(doc)
    wide, word = p.types["core::integer::u256"], p.types["u128"]
    pairs = [(a, b) for a in WORDS for b in WORDS]
    quads = [(a, b, c, d) for a, b in [(0, 0), (7, 0), (MAX, 3), (0, 1), (MAX, MAX)]
             for c, d in [(1, 0), (2, 0), (5, 1), (MAX, 0), (MAX, MAX)]]

    def sums(generic, flag, word=word, out="u128"):
        def body(p):
            other = p.emit(generic, [0, 1, 2], [3, 4], [5, 6])
            for n, (rc, value) in enumerate([(3, 4), (5, 6)]):
                if n:
                    p.land(other)
                if flag:
                    p.emit("drop", [value], [], param=[ty(word)])
                    p.tag(n, 7 + n)
                    value = 7 + n
                p.ret(rc, value, out="u128" if flag else out)
        return body

    def zero(p):
        other = p.emit("u128_is_zero", [0], [], [1])
        p.tag(0, 2)
        p.ret(2)
        p.land(other)
        p.emit("unwrap_non_zero", [1], [3], param=[ty(word)])
        p.ret(3)

    def product(high):
        def body(p):
            p.emit("u128_guarantee_mul", [1, 2], [3, 4, 5])
            p.emit("u128_mul_guarantee_verify", [0, 5], [6])
            p.emit("drop", [4 if high else 3], [], param=[ty(word)])
            p.ret(6, 3 if high else 4)
        return body

    def divide(pair, high):
        def body(p):
            p.emit("struct_construct", [1, 2], [5], param=[ty(wide)])
            p.emit("struct_construct", [3, 4], [6], param=[ty(wide)])
            other = p.emit("u256_is_zero", [6], [], [7])
            p.emit("drop", [5], [], param=[ty(wide)])
            p.tag(9, 8)
            p.ret(0, 8)
            p.land(other)
            p.emit("u256_safe_divmod", [0, 5, 7], [9, 10, 11, 12])
            p.emit("u128_mul_guarantee_verify", [9, 12], [13])
            p.emit("drop", [11 if pair == 10 else 10], [], param=[ty(wide)])
            p.emit("struct_deconstruct", [pair], [14, 15], param=[ty(wide)])
            p.emit("drop", [14 if high else 15], [], param=[ty(word)])
            p.ret(13, 15 if high else 14)
        return body

    def short(rest):
        def body(p):
            other = p.emit("u128_is_zero", [2], [], [3])
            p.emit("drop", [1], [], param=[ty(word)])
            p.tag(9, 4)
            p.ret(0, 4)
            p.land(other)
            p.emit("u128_safe_divmod", [0, 1, 3], [5, 6, 7])
            p.emit("drop", [6 if rest else 7], [], param=[ty(word)])
            p.ret(5, 7 if rest else 6)
        return body

    def bits(k):
        def body(p):
            p.emit("bitwise", [0, 1, 2], [3, 4, 5, 6])
            for n in {4, 5, 6} - {4 + k}:
                p.emit("drop", [n], [], param=[ty(word)])
            p.ret(3, 4 + k, builtin="Bitwise")
        return body

    def field(high):
        """The sum of a square and a product, reduced modulo the prime and split."""
        def body(p):
            felt = [ty(p.types["felt252"])]
            p.emit("u128_to_felt252", [1], [3])
            p.emit("u128_to_felt252", [2], [4])
            for var in (3, 4):
                p.emit("store_temp", [var], [var], param=felt)
            p.emit("dup", [3], [3, 5], param=felt)
            p.emit("dup", [3], [3, 6], param=felt)
            p.emit("felt252_mul", [3, 4], [7])
            p.emit("store_temp", [7], [7], param=felt)
            p.emit("felt252_mul", [5, 6], [8])
            p.emit("store_temp", [8], [8], param=felt)
            p.emit("felt252_add", [7, 8], [9])
            p.emit("store_temp", [9], [9], param=felt)
            other = p.emit("u128s_from_felt252", [0, 9], [10, 11], [12, 13, 14])
            if high:
                p.emit("drop", [11], [], param=[ty(word)])
                p.tag(0, 11)
            p.ret(10, 11)
            p.land(other)
            p.emit("drop", [14 if high else 13], [], param=[ty(word)])
            p.ret(12, 13 if high else 14)
        return body

    for name, generic in [("add", "u128_overflowing_add"), ("sub", "u128_overflowing_sub")]:
        p.function(name, (1, 2), sums(generic, False), pairs)
        p.function(name + "_flag", (1, 2), sums(generic, True), pairs)
    for n in WIDTHS:
        kind = f"u{n}"
        p.types.setdefault(kind, p.declare("type_declarations", kind))
        edges = [0, 1, 5, 2**(n - 1), 2**n - 1]
        cases = [(a, b) for a in edges for b in edges]
        for op in ("add", "sub"):
            for flag in (False, True):
                p.function(f"{kind}_{op}_{flag}", (1, 2),
                           sums(f"{kind}_overflowing_{op}", flag, p.types[kind], kind), cases,
                           out="u128" if flag else kind, word=kind)
    for high in (False, True):
        p.function(f"field_{high}", (1, 2), field(high), pairs)
    p.function("zero", (0, 1), zero, [(a,) for a in WORDS])
    p.types["Bitwise"] = p.declare("type_declarations", "Bitwise")
    for k, name in enumerate(["and", "xor", "or"]):
        p.function(name, (1, 2), bits(k), [*pairs, (0b1100, 0b1010)], "Bitwise")
    for high in (False, True):
        p.function(f"short_{high}", (1, 2), short(high), [*pairs, (17, 5)])
        p.function(f"mul_{high}", (1, 2), product(high), pairs)
        for pair in (10, 11):
            p.function(f"div_{pair}_{high}", (1, 4), divide(pair, high), quads + [(1, 2, 0, 0)])
    return p


def priced(doc):
    """The two product wrappers with their entries."""
    p = Extension(products(doc))
    return p.doc, {"0": 60000, **enter(p, p.doc["funcs"][-2:])}


def enter(p, funcs):
    """Call each function from an entry that returns its unused gas."""
    prices = {}
    for fn in funcs:
        rc, *words = [t["id"] for t in fn["signature"]["param_types"]]
        out = fn["signature"]["ret_types"][1]["id"]
        kinds = [rc, p.types["GasBuiltin"], *words]
        start, gas = len(p.doc["statements"]), len(kinds)
        p.emit("redeposit_gas", [1], [gas])
        p.emit("store_temp", [gas], [gas], param=[ty(kinds[1])])
        for var in [0, *range(2, gas)]:
            p.emit("store_temp", [var], [var], param=[ty(kinds[var])])
        p.emit("function_call", [0, *range(2, gas)], [gas + 1, gas + 2],
               param=[{"UserFunc": fn["id"]}])
        for var, kind in [(gas + 1, rc), (gas, kinds[1]), (gas + 2, out)]:
            p.emit("store_temp", [var], [var], param=[ty(kind)])
        p.doc["statements"].append({"Return": list(map(identifier, [gas + 1, gas, gas + 2]))})
        p.doc["funcs"].append({
            "id": identifier(max(f["id"]["id"] for f in p.doc["funcs"]) + 1), "entry_point": start,
            "signature": {"param_types": list(map(identifier, kinds)),
                          "ret_types": list(map(identifier, [rc, kinds[1], out]))},
            "params": [{"id": identifier(i), "ty": identifier(t)} for i, t in enumerate(kinds)]})
        prices[str(start)] = 60000
    return prices


def compare(args, work, pool):
    """The two interpreters agree on each word and branch."""
    p = probes(read(pinned(args.corpus, "amm_swap")))
    path = work / "probes.json"
    save(path, p.doc)

    def check(row):
        name, index, case = row
        words = list(map(str, case))
        ours = json.loads(run([args.checker, "sierra-values", path, str(index), *words]).stdout)
        flags = [x for w in words for x in ("--arg", w)]
        theirs = json.loads(run([args.oracle, "run", path, "--no-gas", "--entry", f"probe::{name}",
                                 *flags]).stdout)
        values = list(map(int, theirs["values"]))
        require(ours == values, f"{name}{case}: {ours} here, {values} in Cairo 2.22.0")

    pool.count(same=len(pool.map(check, [(name, index, case) for name, index, cases in p.cases for case in cases])))


def charges(args, sierra, entries):
    out = sierra.with_suffix(".charges.json")
    run([args.oracle, "gas-costs", sierra, "--entry-costs", entries, "-o", out])
    return out


def functions(args, work, pool):
    """The operations that the checker takes for functions have as many cursors as it says, first
    among the operands and first on every branch, and no other builtin. This looks at every
    declaration of the corpus."""
    listed = Path(ROOT / "checker/HairyCairoChecker/Improve/Read.lean").read_text()
    listed = listed[listed.index("def functions"):]
    listed = dict(re.findall(r'\("(\w+)", (\d+)\)', listed[:listed.index("/--")]))

    def look(path):
        seen, doc = set(), read(path)
        names = {d["id"]["id"]: d["long_id"]["generic_id"] for d in doc["libfunc_declarations"]}
        if not listed.keys() & set(names.values()):
            return seen
        types = {t["id"]["id"]: t["long_id"]["generic_id"] for t in doc["type_declarations"]}
        shapes = {s["id"]: s for s in json.loads(run([args.oracle, "signatures", path]).stdout)["signatures"]}
        for line in run([args.checker, "sierra-meanings", path]).stdout.splitlines():
            lib, kind, *cursors = line.split()
            name, shape = names[int(lib)], shapes.get(int(lib))
            if kind != "function" or shape is None:
                continue
            k = int(cursors[0])
            require(listed[name] == cursors[0], f"{name}: unexpected number of cursors")
            for list_ in [shape["params"], *(b["results"] for b in shape["branches"])]:
                builtin = [types[v["type"]] in BUILTINS for v in list_]
                require(builtin == [True] * k + [False] * (len(list_) - k),
                        f"{name} in {path.parent.name}: the checker counts {k} cursors")
            seen.add(name)
        return seen

    seen = set().union(*pool.map(look, sorted(args.corpus.glob("*/program.sierra.json"))))
    require(seen == set(listed), f"no declaration of {sorted(set(listed) - seen)} in the corpus")
    pool.count(plain=len(seen))


def forgeries(args, work, pool):
    """Change an accepted pair one place at a time."""
    doc = read(pinned(args.corpus, "amm_swap"))
    old = work / "old.json"
    source, prices = priced(doc)
    save(old, source)
    entries = work / "entries.json"
    save(entries, prices)
    bundle = work / "bundle"
    flags = ["--contract", "--rules", "narrow", "--entry-costs", entries]
    report = json.loads(run([args.hc, "optimize", "--json", old, "-o", bundle, "--require-rewrite", *flags]).stdout)
    require(report["rewrites"] == {"narrow": 4}, f"unexpected selection: {report}")
    claim = report["never_dearer"]
    require(claim == {"claim": "never costs more", "semantics": "value-level Sierra",
                      "until": "the old program runs out of gas", "entries": claim["entries"],
                      "theorem": "HairyCairoChecker.Improve.improves_sound"}, f"unexpected claim: {claim}")
    ids = {f["entry_point"]: f["id"]["id"] for f in source["funcs"]}
    require(sorted(claim["entries"]) == sorted(ids[int(e)] for e in prices), "wrong entry points")
    require([(s["rule"], s["theorem"]) for s in report["steps"]] == [("narrow", None), ("traces", None)],
            "unexpected basis of the steps")
    run([args.hc, "verify", "--json", bundle, "--against", old, *flags])
    new = read(bundle / "program.sierra.json")
    sites = {s["kind"]: s for s in read(bundle / "narrow.cert.json")["sites"]}
    table = charges(args, old, entries)
    accepted = charges(args, bundle / "program.sierra.json", entries)
    count = 0

    def judge(label, edit, reason, *, change=None):
        nonlocal count
        path, after = work / "new.json", deepcopy(new)
        edit(after)
        save(path, after)
        # The oracle refuses some of these programs before the checker can.
        costs = charges(args, path, entries) if change else accepted
        if change:
            forged = read(costs)
            change(forged)
        else:
            forged = read(costs)
            forged["sierra_sha256"] = sha256(path.read_bytes()).hexdigest()
        costs = work / "forged.charges.json"
        save(costs, forged)
        cmd = [args.checker, "sierra-improves", old, path, table, costs]
        if reason is None:
            require(CLAIM in run(cmd).stdout, f"{label}: no verdict")
        else:
            out = run(cmd, 1, "rejected: OBL-")
            require(reason in out.stderr, f"{label}: {out.stderr}")
            count += 1

    rows = lambda d: d["statements"]
    helper = {k: next(f["entry_point"] for f in new["funcs"] if f["id"]["id"] == s["helper"])
              for k, s in sites.items()}
    call = {k: rows(new)[s["call"]]["Invocation"]["libfunc_id"] for k, s in sites.items()}

    def use(kind, other):
        def edit(doc):
            rows(doc)[sites[kind]["call"]]["Invocation"]["libfunc_id"] = call[other]
        return edit

    def swap(row, field):
        def edit(doc):
            a = rows(doc)[row]["Invocation"][field]
            a[0], a[1] = a[1], a[0]
        return edit

    libs = {d["id"]["id"]: d["long_id"] for d in new["libfunc_declarations"]}
    body = range(helper["both"], len(rows(new)))
    name = lambda pc: libs.get(rows(new)[pc].get("Invocation", {}).get("libfunc_id", {}).get("id"), {})

    def replace(generic, choose):
        """Use another declaration in the helper for two short operands."""
        pc = next(i for i in body if name(i).get("generic_id") == generic)
        found = next(n for n, d in libs.items() if choose(name(pc), d))
        return lambda doc: rows(doc)[pc]["Invocation"].update(libfunc_id=identifier(found))

    def unchecked(doc):
        """Keep the range-check pointer and forget the claim."""
        pc = next(i for i in body if name(i).get("generic_id") == "u128_mul_guarantee_verify")
        range_check = next(t["id"]["id"] for t in doc["type_declarations"]
                           if t["long_id"]["generic_id"] == "RangeCheck")
        keep = next(n for n, d in libs.items() if d["generic_id"] == "store_temp"
                    and d["generic_args"][0]["Type"]["id"] == range_check)
        rows(doc)[pc]["Invocation"].update(libfunc_id=identifier(keep))
        rows(doc)[pc]["Invocation"]["args"].pop()

    def observe(generic):
        row = {"id": identifier(max(libs) + 1), "long_id": {"generic_id": generic, "generic_args": []}}
        return lambda doc: doc["libfunc_declarations"].append(row)

    flag = replace("enum_init", lambda old, d: d["generic_id"] == "enum_init"
                   and d["generic_args"][0] == old["generic_args"][0] and d != old)
    limbs = next(i for i in body if name(i).get("generic_id") == "struct_construct"
                 and len(rows(new)[i]["Invocation"]["args"]) == 2)
    law = "no law allows the call"
    judge("accepted pair", lambda d: None, None)
    judge("no width fact", use("right", "both"), law)
    judge("fact about the other operand", use("right", "left"), law)
    judge("swapped limbs", swap(limbs, "args"), law)
    judge("wrong overflow flag", flag, law)
    judge("unchecked product", unchecked, law)
    judge("changed results", lambda d: rows(d)[sites["both"]["call"] + 1]["Return"].reverse(),
          "different results")
    takes = json.loads(run([args.oracle, "libfuncs", "--gas"]).stdout)
    require(MODELLED < set(takes), f"unexpected libfuncs with the counter: {takes}")
    for generic in takes:
        if generic not in MODELLED and not generic.endswith("_syscall"):
            judge(generic, observe(generic), f"{generic} can observe the remaining gas")
    judge("changed declaration", lambda d: d["libfunc_declarations"][0]["long_id"].update(generic_id="x"),
          "a libfunc declaration changed")
    judge("changed entry price", lambda d: None, "prices changed",
          change=lambda t: t["entry_costs"][0].update(cost=60001))

    # Without its price a function is outside the comparison, so it must not change.
    fewer = []
    for path, after in ((old, prices), (bundle / "program.sierra.json", read(bundle / "program.entries.json"))):
        rest = dict(list(sorted(after.items(), key=lambda kv: int(kv[0])))[:-1])
        part = work / f"part-{len(fewer)}.entries.json"
        save(part, rest)
        table = work / f"part-{len(fewer)}.charges.json"
        run([args.oracle, "gas-costs", path, "--entry-costs", part, "-o", table])
        fewer.append(table)
    out = run([args.checker, "sierra-improves", old, bundle / "program.sierra.json", *fewer], 1, "rejected: OBL-")
    require("code that no entry point in the price file" in out.stderr, f"hidden change: {out.stderr}")
    pool.count(refused=count + 1)


def burned(args, work, name, end):
    """A compiled program without its refunds, the program itself, and their costs."""
    source, path = work / f"{name}.cairo", work / f"{name}.json"
    source.write_text(SOURCE.replace("END", end), encoding="utf-8")
    run([args.oracle, "compile", source, "-o", path])
    new = read(path)
    libs = {d["id"]["id"]: d["long_id"]["generic_id"] for d in new["libfunc_declarations"]}
    gas = next(t["id"]["id"] for t in new["type_declarations"] if t["long_id"]["generic_id"] == "GasBuiltin")
    keep = identifier(max(libs) + 1)
    new["libfunc_declarations"].append(
        {"id": keep, "long_id": {"generic_id": "rename", "generic_args": [ty(gas)]}})
    old = deepcopy(new)
    for row in old["statements"]:
        use = row.get("Invocation", {})
        if libs.get(use.get("libfunc_id", {}).get("id")) == "redeposit_gas":
            use["libfunc_id"] = keep
    require(old != new, f"{name}: no refund")
    main = next(f for f in new["funcs"] if f["id"]["debug_name"].endswith("::main"))
    entries, before = work / f"{name}.entries.json", work / f"{name}-burned.json"
    save(entries, {str(main["entry_point"]): 1000000})
    save(before, old)
    save(path, new)
    return before, path, charges(args, before, entries), charges(args, path, entries)


def counters(args, work, pool):
    """Refuse a program whose answer depends on its gas, and accept a squash, which returns gas."""
    def answers(pair, budget):
        runs = [json.loads(run([args.oracle, "run", p, "--arg", "0", "--available-gas", str(budget)]).stdout)
                for p in pair]
        require(all(r["status"] == "success" for r in runs), f"unexpected runs {runs}")
        require(int(runs[0]["gas"]) < int(runs[1]["gas"]), f"no gas saved: {runs}")
        return [r["values"] for r in runs]

    pair = burned(args, work, "reserve", RESERVE)
    require(answers(pair[:2], 110000) == [["5", "0"], ["5", "1"]], "the reserve does not see the refund")
    out = run([args.checker, "sierra-improves", *pair], 1, "rejected: OBL-")
    require("gas_reserve_create can observe" in out.stderr, out.stderr)
    pair = burned(args, work, "squash", SQUASH)
    require(CLAIM in run([args.checker, "sierra-improves", *pair]).stdout, "squash: no verdict")
    old, new = answers(pair[:2], 1000000)
    require(old == new == ["5", "4"], f"squash: {old}, {new}")
    # Without its refunds it is dearer.
    run([args.checker, "sierra-improves", pair[1], pair[0], pair[3], pair[2]], 1, "OBL-IMPROVE")
    pool.count(same=1, refused=2)


def constant_products(doc, operands, literals):
    """An entry for each pair of wide constants that returns the product and its unused gas."""
    p = Extension(products(doc))
    for n in literals:
        p.declare("libfunc_declarations", "const_as_immediate", ty(p.literal(n)))
    product = p.doc["statements"][-2]["Invocation"]["libfunc_id"]["id"]
    out = p.doc["funcs"][-1]["signature"]["ret_types"][1]["id"]
    wide, prices = [ty(p.types["core::integer::u256"])], {}
    kinds = [p.types["RangeCheck"], p.types["GasBuiltin"]]
    for limbs in operands:
        start = len(p.doc["statements"])
        p.emit("redeposit_gas", [1], [1])
        p.emit("store_temp", [1], [1], param=[ty(kinds[1])])
        for var, limb in enumerate(limbs, 2):
            p.tag(limb, var)
        p.emit("struct_construct", [2, 3], [6], param=wide)
        p.emit("struct_construct", [4, 5], [7], param=wide)
        p.emit("store_temp", [0], [0], param=[ty(kinds[0])])
        for var in (6, 7):
            p.emit("store_temp", [var], [var], param=wide)
        p.doc["statements"].append({"Invocation": {"libfunc_id": identifier(product),
            "args": list(map(identifier, [0, 6, 7])), "branches": [edge([8, 9])]}})
        for var, kind in [(8, kinds[0]), (1, kinds[1]), (9, out)]:
            p.emit("store_temp", [var], [var], param=[ty(kind)])
        p.doc["statements"].append({"Return": list(map(identifier, [8, 1, 9]))})
        p.doc["funcs"].append({
            "id": identifier(max(f["id"]["id"] for f in p.doc["funcs"]) + 1), "entry_point": start,
            "signature": {"param_types": list(map(identifier, kinds)),
                          "ret_types": list(map(identifier, [*kinds, out]))},
            "params": [{"id": identifier(i), "ty": identifier(t)} for i, t in enumerate(kinds)]})
        prices[str(start)] = 60000
    return p.doc, prices


def field_products(args, work, pool):
    """Use each field law at the limits of its ranges, and refuse it one step beyond."""
    doc = read(pinned(args.corpus, "amm_swap"))
    top, half = 2**122, 2**123 - 1
    inside = [((MAX, 0, MAX, top), (False, True, False)), ((MAX, top, MAX, 0), (True, False, False)),
              ((MAX, top, MAX, top), (True, True, False)), ((half, 0, MAX, 0), (False, False, True)),
              ((half, 0, MAX, top), (False, True, True)), ((MAX, top, half, 0), (True, False, True)),
              ((half, top, MAX, top), (True, True, True))]
    outside = [(MAX, 0, MAX, top + 1), (MAX, top + 1, MAX, 0), (MAX, top, MAX, top + 1),
               (half + 1, 0, MAX, 0), (half + 1, 0, MAX, top), (MAX, top, half + 1, 0),
               (half + 1, top, MAX, top)]

    literals = sorted({n for x in [x for x, _ in inside] + outside for n in x})

    def improve(name, operands):
        source, prices = constant_products(doc, operands, literals)
        old, entries, out = [work / f"{name}{end}" for end in (".json", ".entries.json", "")]
        save(old, source)
        save(entries, prices)
        flags = ["--contract", "--rules", "products", "--entry-costs", entries]
        run([args.hc, "optimize", "--json", old, "-o", out, *flags])
        run([args.hc, "verify", "--json", out, "--against", old, *flags])
        starts = list(map(int, prices))
        sites = {s["call"]: (s["first"], s["second"], s["field"])
                 for s in read(out / "products.cert.json")["sites"]}
        # The product is the only row with three arguments.
        calls = [next(i for i in range(n, n + 20)
                      if len(source["statements"][i].get("Invocation", {}).get("args", [])) == 3)
                 for n in starts]
        return old, entries, out / "program.sierra.json", sites, calls

    _, _, new, sites, calls = improve("inside", [x for x, _ in inside])
    require([sites.get(c) for c in calls] == [k for _, k in inside], f"selected {sites}")
    good = read(new)
    old, entries, new, sites, far = improve("outside", outside)
    # Two operands beyond a limit can still fit a weaker law with a claim.
    require(all(sites.get(c) != k for c, (_, k) in zip(far, inside)), f"selected {sites}")
    # Call the accepted helpers with constants beyond their ranges.
    base = read(old)
    rows = len(base["statements"])
    require(rows == min(f["entry_point"] for f in good["funcs"][len(base["funcs"]):]), "the helpers moved")
    path = work / "beyond.json"
    for call in calls:
        forged = deepcopy(good)
        forged["statements"][:rows] = deepcopy(base["statements"])
        forged["statements"][call] = deepcopy(good["statements"][call])
        save(path, forged)
        out = run([args.checker, "sierra-improves", old, path, charges(args, old, entries),
                   charges(args, path, entries)], 1, "rejected: OBL-")
        require("no law allows the call" in out.stderr, f"{call}: {out.stderr}")
    pool.count(refused=len(calls))


def divided(doc, divisors):
    """For each divisor, functions that return one limb of the quotient or the rest of a `u256`, and
    one that divides the word twice, for a mask and a shift."""
    p = Extension(doc)
    wide = [ty(p.types["core::integer::u256"])]
    some = [ty(p.types["NonZero<core::integer::u256>"])]

    def divide(n, rc, word, start, rest):
        """The pointer and the kept word. Uses variables from `start` on."""
        limbs = [ty(p.literal(x)) for x in (n % 2**128, n >> 128)]
        word_ = p.declare("type_declarations", "Const", *wide, *limbs)
        constant = p.declare("type_declarations", "Const", *some, ty(word_))
        d, before, *pair, claim, after = range(start, start + 6)
        p.emit("const_as_immediate", [], [d], param=[ty(constant)])
        p.emit("store_temp", [d], [d], param=some)
        p.emit("u256_safe_divmod", [rc, word, d], [before, *pair, claim])
        p.emit("drop", [pair[not rest]], [], param=wide)
        p.emit("u128_mul_guarantee_verify", [before, claim], [after])
        return after, pair[rest]

    def body(n, rest, high, twice):
        def emit(_):
            p.emit("struct_construct", [1, 2], [3], param=wide)
            p.emit("store_temp", [3], [3], param=wide)
            rc = 0
            if twice:
                p.emit("dup", [3], [3, 4], param=wide)
                rc, other = divide(n, 0, 4, 20, not rest)
                p.emit("drop", [other], [], param=wide)
            rc, word = divide(n, rc, 3, 10, rest)
            p.emit("struct_deconstruct", [word], [40, 41], param=wide)
            p.emit("drop", [40 if high else 41], [], param=[ty(p.types["u128"])])
            p.ret(rc, 41 if high else 40)
        return emit

    for n in divisors:
        for rest, high, twice in [(r, h, False) for r in (0, 1) for h in (0, 1)] + [(1, 0, True)]:
            cases = [(a, b, divmod(a + (b << 128), n)[rest] >> 128 * high & MAX)
                     for a in WORDS for b in WORDS]
            p.function(f"divide{len(p.cases)}", (1, 2), body(n, rest, high, twice), cases)
    return p


def divisions(args, work, pool):
    """Divide by constants limb by limb, and refuse programs that divide in another way."""
    divisors = [2, 3, 2**62, 2**122 - 1, 2**128, 10 << 128]
    p = divided(read(pinned(args.corpus, "amm_swap")), divisors)
    old, entries, out = work / "divide.json", work / "divide.entries.json", work / "divide"
    prices = enter(p, [p.doc["funcs"][i] for _, i, _ in p.cases])
    save(old, p.doc)
    save(entries, prices)
    flags = ["--contract", "--rules", "divisions", "--entry-costs", entries]
    run([args.hc, "optimize", "--json", old, "-o", out, *flags])
    run([args.hc, "verify", "--json", out, "--against", old, *flags])
    sites = read(out / "divisions.cert.json")["sites"]
    require(len(sites) == 6 * len(divisors), f"selected {len(sites)} divisions")
    path, out_entries = out / "program.sierra.json", out / "program.entries.json"
    good = read(path)
    names = {d["id"]["id"]: d["long_id"]["generic_id"] for d in good["libfunc_declarations"]}
    uses = [names.get(r.get("Invocation", {}).get("libfunc_id", {}).get("id")) for r in good["statements"]]
    # One division for a multiple of 2^128 and none for 2^128 itself. A mask and a shift share theirs.
    require(uses.count("bounded_int_div_rem") == 5 * (2 * 4 + 1), "divided too often")
    table = charges(args, old, entries)

    def agree(path, name, index, cases):
        for a, b, expected in cases:
            words = [str(a), str(b)]
            ours = json.loads(run([args.checker, "sierra-values", path, str(index), *words]).stdout)
            theirs = json.loads(run([args.oracle, "run", path, "--no-gas", "--entry", f"probe::{name}",
                                     "--arg", words[0], "--arg", words[1]]).stdout)["values"]
            require(ours == list(map(int, theirs)) == [expected], f"{name}{words}: {ours}, {theirs}")
        return len(cases)

    def forge(row):
        """Exchange limbs of one function. The number of equal runs and of refused programs."""
        name, index, cases = row
        count, refused, forged = agree(path, name, index, cases[index % 3::3]), 0, work / f"{name}-forged.json"
        start = good["funcs"][index]["entry_point"]
        for row in range(start, start + next(i for i, use in enumerate(uses[start:]) if use is None)):
            use = deepcopy(good["statements"][row]["Invocation"])
            if uses[row] == "struct_deconstruct":
                use["branches"][0]["results"].reverse()
            elif uses[row] == "struct_construct":
                use["args"].reverse()
            else:
                continue
            doc = deepcopy(good)
            doc["statements"][row]["Invocation"] = use
            save(forged, doc)
            out = subprocess.run([args.checker, "sierra-improves", old, forged, table,
                                  charges(args, forged, out_entries)], capture_output=True, text=True)
            require(out.returncode in (0, 1), out.stderr)
            if out.returncode:
                require("OBL-IMPROVE" in out.stderr, out.stderr)
                refused += 1
            else:
                # The exchanged limb is not used, or both are equal.
                count += agree(forged, name, index, cases[::3])
        return count, refused

    count, refused = map(sum, zip(*pool.map(forge, p.cases)))
    require(refused > 3 * len(p.cases) / 2, f"refused only {refused} exchanged limbs")
    pool.count(same=count, refused=refused)


def shortened(p, kind, version):
    """A function that divides a word by 7 twice, or matches on a variant that it just built. Version 0
    is the original, 1 leaves the repeated work out, and the others also change a result."""
    word, some = [ty(p.types["u128"])], p.declare("type_declarations", "NonZero", ty(p.types["u128"]))
    result = [ty(p.types["core::panics::PanicResult::<(core::integer::u128,)>"])]

    def divide(rc, x, start, n=7):
        constant = p.declare("type_declarations", "Const", ty(some), ty(p.literal(n)))
        p.emit("const_as_immediate", [], [start], param=[ty(constant)])
        p.emit("store_temp", [start], [start], param=[ty(some)])
        p.emit("u128_safe_divmod", [rc, x, start], [start + 1, start + 2, start + 3])
        return start + 1, start + 2, start + 3

    def twice(_):
        p.emit("dup", [1], [1, 2], param=word)
        rc, quotient, rest = divide(0, 2, 10, 8 if version == 3 else 7)
        if version:
            p.emit("drop", [1], [], param=word)
        else:
            p.emit("drop", [rest], [], param=word)
            rc, other, rest = divide(rc, 1, 20)
            p.emit("drop", [other], [], param=word)
        gone, kept = (rest, quotient) if version == 2 else (quotient, rest)
        p.emit("drop", [gone], [], param=word)
        p.ret(rc, kept)

    def built(_):
        if version:
            if version == 2:
                p.emit("drop", [1], [], param=word)
                p.tag(5, 1)
            p.ret(0, 1)
            return
        pair = [ty(p.types["Tuple<u128>"])]
        failure = [ty(p.types["Tuple<core::panics::Panic, Array<felt252>>"])]
        p.emit("struct_construct", [1], [2], param=pair)
        p.emit("enum_init", [2], [3], param=[*result, {"Value": [0, []]}])
        p.emit("store_temp", [3], [3], param=result)
        other = p.emit("enum_match_v2", [3], [4], [5], param=result)
        p.emit("struct_deconstruct", [4], [6], param=pair)
        p.ret(0, 6)
        p.land(other)
        p.emit("drop", [5], [], param=failure)
        p.tag(5, 7)
        p.ret(0, 7)

    return {"twice": twice, "built": built}[kind]


def repeats(args, work, pool):
    """One program may leave out a division that it has done, and a match whose way is known."""
    source = work / "curve.json"
    run([args.oracle, "compile", ROOT / "bench/front/curve.cairo", "-o", source])
    doc = read(source)
    count = refused = 0
    for kind, versions, value in (("twice", 4, lambda x: x % 7), ("built", 3, lambda x: x)):
        # All versions need the same declarations.
        base = Extension(doc)
        for v in range(versions):
            base.function(f"{kind}{v}", (1, 1), shortened(base, kind, v), [])
        enter(base, base.doc["funcs"][-versions:])
        tables = []
        for v in range(versions):
            p = Extension(doc)
            for table in ("type_declarations", "libfunc_declarations"):
                p.doc[table] = [d for d in base.doc[table]
                                if d["long_id"]["generic_id"] != "function_call" or d in doc[table]]
            p.function(kind, (1, 1), shortened(p, kind, v), [])
            prices = enter(p, p.doc["funcs"][-1:])
            path, entries = work / f"{kind}{v}.json", work / f"{kind}{v}.entries.json"
            save(path, p.doc)
            save(entries, prices)
            tables.append((path, charges(args, path, entries)))
            for x in (0, 6, 7, 2**127 + 3) if v < 2 else ():
                out = run([args.oracle, "run", path, "--no-gas", "--entry", f"probe::{kind}", "--arg", str(x)])
                require(json.loads(out.stdout)["values"] == [str(value(x))], f"{kind}{v}: {out.stdout}")
                count += 1
        (old, costs), *others = tables
        for v, (new, table) in enumerate(others, 1):
            out = run([args.checker, "sierra-improves", old, new, costs, table], int(v > 1),
                      "rejected: OBL-IMPROVE" if v > 1 else "")
            require(v > 1 or CLAIM in out.stdout, f"{kind}{v}: no verdict")
            refused += out.returncode
    pool.count(same=count, refused=refused)


def hashed(doc):
    """Functions that hash the same pair twice, and one that hashes two pairs."""
    p = Extension(doc)
    p.types["Pedersen"] = p.declare("type_declarations", "Pedersen")
    word, felt = [ty(p.types["u128"])], [ty(p.types["felt252"])]
    for kind in (word, felt):
        p.declare("type_declarations", "Uninitialized", *kind)
    p.function("same", (0, 1), lambda p: p.ret(0), [])
    helper = p.doc["funcs"][-1]["id"]

    def body(between, turned):
        def digest(rc, a, b, start):
            for var, out in ((a, start), (b, start + 1)):
                p.emit("dup", [var], [var, out + 2], param=word)
                p.emit("u128_to_felt252", [out + 2], [out])
                p.emit("store_temp", [out], [out], param=felt)
            p.emit("pedersen", [rc, start, start + 1], [start + 4, start + 5])
            p.emit("store_temp", [start + 5], [start + 5], param=felt)
            return start + 4, start + 5

        def finish(rc, first):
            rc, second = digest(rc, *((2, 1) if turned else (1, 2)), 20)
            for var in (1, 2):
                p.emit("drop", [var], [], param=word)
            p.emit("pedersen", [rc, first, second], [30, 31])
            p.ret(30, 31, builtin="Pedersen", out="felt252")

        def emit(_):
            if between == "call":
                p.emit("alloc_local", [], [40], param=felt)
                for var in (1, 2):
                    p.emit("alloc_local", [], [40 + var], param=word)
                p.emit("finalize_locals", [], [])
                for var in (1, 2):
                    p.emit("store_local", [40 + var, var], [var], param=word)
            rc, first = digest(0, 1, 2, 10)
            if between == "call":
                p.emit("store_local", [40, first], [first], param=felt)
                p.emit("dup", [1], [1, 50], param=word)
                p.emit("store_temp", [rc], [rc], param=[ty(p.types["Pedersen"])])
                p.emit("store_temp", [50], [50], param=word)
                p.emit("function_call", [50], [51], param=[{"UserFunc": helper}])
                p.emit("drop", [51], [], param=word)
            other = None
            if between == "branch":
                p.emit("dup", [1], [1, 50], param=word)
                other = p.emit("u128_is_zero", [50], [], [51])
                p.emit("drop", [first], [], param=felt)
                p.tag(5, 52)
                p.emit("u128_to_felt252", [52], [first])
                p.emit("store_temp", [first], [first], param=felt)
            finish(rc, first)
            if other is not None:
                p.land(other)
                p.emit("drop", [51], [], param=[ty(p.declare("type_declarations", "NonZero", *word))])
                finish(rc, first)
        return emit

    for name, between, turned in [("near", None, False), ("branch", "branch", False),
                                  ("call", "call", False), ("turned", None, True)]:
        p.function(name, (1, 2), body(between, turned), [(0, 7), (3, 4), (5, 5), (MAX, 0)],
                   rc="Pedersen", out="felt252")
    return p


def hashes(args, work, pool):
    """Hash the same pair once, and refuse programs that carry another value."""
    p = hashed(read(pinned(args.corpus, "amm_swap")))
    p.cases = [c for c in p.cases if c[2]]
    old, entries, out = work / "hash.json", work / "hash.entries.json", work / "hash"
    prices = enter(p, [p.doc["funcs"][i] for _, i, _ in p.cases])
    save(old, p.doc)
    save(entries, prices)
    flags = ["--contract", "--rules", "reuse", "--entry-costs", entries]
    run([args.hc, "optimize", "--json", old, "-o", out, "--allow-dearer", *flags], 2, "no checker of its own")
    run([args.hc, "optimize", "--json", old, "-o", out, *flags])
    run([args.hc, "verify", "--json", out, "--against", old, *flags])
    sites = read(out / "reuse.cert.json")["sites"]
    require(len(sites) == 4, f"reused {len(sites)} hashes")
    path, prices = out / "program.sierra.json", out / "program.entries.json"
    new, table, forged = read(path), charges(args, old, entries), work / "hash-forged.json"
    names = {d["id"]["id"]: d["long_id"]["generic_id"] for d in new["libfunc_declarations"]}

    def answers(program, name, cases):
        return [json.loads(run([args.oracle, "run", program, "--no-gas", "--entry", f"probe::{name}",
                                "--arg", str(a), "--arg", str(b)]).stdout)["values"] for a, b in cases]

    count = refused = 0
    for name, index, cases in p.cases:
        require(answers(old, name, cases) == answers(path, name, cases), f"{name}: other results")
        count += len(cases)
        for row in range(new["funcs"][index]["entry_point"], len(new["statements"])):
            use = new["statements"][row].get("Invocation")
            if use is None:
                break
            if names[use["libfunc_id"]["id"]] != "pedersen":
                continue
            doc = deepcopy(new)
            doc["statements"][row]["Invocation"]["args"][1:] = use["args"][:0:-1]
            save(forged, doc)
            verdict = subprocess.run([args.checker, "sierra-improves", old, forged, table,
                                      charges(args, forged, prices)], capture_output=True, text=True)
            require(verdict.returncode in (0, 1), verdict.stderr)
            if verdict.returncode:
                require("OBL-IMPROVE" in verdict.stderr, verdict.stderr)
                refused += 1
            else:
                # Both operands are the same value.
                require(answers(old, name, cases) == answers(forged, name, cases), f"{name}: accepted")
                count += len(cases)
    require(refused >= 6, f"refused only {refused} changed hashes")
    pool.count(same=count, refused=refused)


def selections(args, work, pool):
    """Keep a branch site that never costs more, and refuse the others with their reason."""
    count = 0
    for name, kept in [("amm_swap", 1), ("panic_message", 0), ("erc20_supply_u256", 0)]:
        source = pinned(args.corpus, name)
        main = next(f for f in read(source)["funcs"] if f["id"]["debug_name"].endswith("::main"))
        prices, out, loose = [work / f"{name}{end}" for end in (".json", "", "-loose")]
        save(prices, {str(main["entry_point"]): 1000000})
        flags = ["--contract", "--rules", "branches", "--entry-costs", prices]
        first = run([args.hc, "optimize", "--json", source, "-o", out, *flags])
        rewrites = json.loads(first.stdout)["rewrites"]
        require(rewrites == ({"branches": kept} if kept else {}), f"{name}: selected {rewrites}")
        run([args.hc, "verify", "--json", out, "--against", source, *flags])
        if not kept:
            refused = first.stderr.count("refused the call at row")
            require(refused, f"{name}: no reason for the refused sites")
            require(read(out / "program.sierra.json") == read(source), f"{name}: program changed")
            run([args.hc, "optimize", "--json", source, "-o", loose, "--require-rewrite", "--allow-dearer", *flags])
            run([args.hc, "verify", "--json", loose, "--against", source, "--allow-dearer", *flags])
            run([args.hc, "verify", "--json", loose, "--against", source, *flags], 1, "OBL-IMPROVE")
            count += refused
        flags[2] = "tail"
        run([args.hc, "optimize", "--json", source, "-o", work / "conflict", *flags], 2, "needs --allow-dearer")
    pool.count(dearer=count)


def refunds(args, work, pool):
    """Pass the gas counter to helpers, give back unused gas, and refuse sites that can cost more."""
    count = 0
    others = "narrow,inline,branches,refund"
    for name, rules, small, threaded, dearer in [("amm_swap", others, 1, [0, 2, 1], []),
                                                 ("merkle_claim", "refund", 2, [0, 0], [0])]:
        source = pinned(args.corpus, name)
        main = next(f for f in read(source)["funcs"] if f["id"]["debug_name"].endswith("::main"))
        prices, out = work / f"{name}-refund.json", work / f"{name}-refund"
        save(prices, {str(main["entry_point"]): 1000000})
        flags = ["--contract", "--rules", rules, "--entry-costs", prices]
        cmd = [args.hc, "optimize", "--json", source, "-o", out, *flags]
        run([*cmd, "--allow-dearer"], 2, "no checker of its own")
        # The default leaves out sites that save little.
        run(cmd)
        proof = out / "refund.cert.json"
        light = read(proof)["sites"] if proof.exists() else []
        require(len(light) == small, f"{name}: kept {light}")
        shutil.rmtree(out)
        cmd += ["--refund-yield", "0"]
        first = run(cmd)
        refused = [int(line.split()[6].rstrip(":")) for line in first.stderr.splitlines()
                   if line.startswith("refund: refused the call at row")]
        require(refused == dearer, f"{name}: refused {refused}")
        run([args.hc, "verify", "--json", out, "--against", source, *flags])
        cert = read(proof)
        require([len(s["threaded"]) for s in cert["sites"]] == threaded, f"{name}: {cert['sites']}")
        # A function may only grow by the counter.
        old, new = read(source), read(out / "program.sierra.json")
        gas = next(t["id"]["id"] for t in old["type_declarations"]
                   if t["long_id"]["generic_id"] == "GasBuiltin")
        for f, g in zip(old["funcs"], new["funcs"]):
            added = [p["ty"]["id"] for p in g["params"][len(f["params"]):]]
            require(added in ([], [gas]), f"{name}: unexpected parameters {added}")
        # Without its refunds the program costs more.
        libs = {d["long_id"]["generic_id"]: d["id"]["id"] for d in new["libfunc_declarations"]
                if [a.get("Type", {}).get("id") for a in d["long_id"]["generic_args"]] in ([], [gas])}
        burning, path = deepcopy(new), out / "burning.sierra.json"
        for row in burning["statements"]:
            use = row.get("Invocation", {})
            if use.get("libfunc_id", {}).get("id") == libs["redeposit_gas"]:
                use["libfunc_id"] = identifier(libs["store_temp"])
        save(path, burning)
        entries = out / "program.entries.json"
        costs = [charges(args, p, entries) for p in (out / "program.sierra.json", path)]
        run([args.checker, "sierra-improves", out / "program.sierra.json", path, *costs], 1, "OBL-IMPROVE")
        count += 1 + len(dearer)
        if dearer:
            save(proof, {**cert, "sites": [*cert["sites"], *({"call": n} for n in dearer)]})
            run([args.hc, "verify", "--json", out, "--against", source, *flags], 1,
                "missing or different optimization.cert.json")
    pool.count(dearer=count)


GROUPS = {"meaning": compare, "forgeries": forgeries, "products": field_products, "divisions": divisions,
          "repeats": repeats, "hashes": hashes, "counters": counters, "selections": selections, "refunds": refunds,
          "functions": functions}


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    selection = Selection(parser, list(GROUPS))
    parser.add_argument("hc", type=Path)
    parser.add_argument("oracle", type=Path)
    parser.add_argument("checker", type=Path)
    parser.add_argument("--corpus", type=Path, default=CORPUS)
    args = parser.parse_args()
    selection.read(args.only)
    for name in ("hc", "oracle", "checker"):
        setattr(args, name, getattr(args, name).resolve(strict=True))
    os.environ.update(HC_CHECK=str(args.checker), HC_ORACLE=str(args.oracle))
    with tempfile.TemporaryDirectory(prefix="hc-improvement-") as temp:
        pool = Pool()
        for group in selection.chosen:
            # The groups run at the same time and use the same names of files.
            work = Path(temp) / group
            work.mkdir()
            pool.submit(group, GROUPS[group], args, work, pool)
        pool.finish()
    n = pool.counts
    selection.summary(f"Improvement checker: {n['same']} runs agree with Cairo 2.22.0, "
                      f"{n['refused']} changed programs and {n['dearer']} dearer call sites refused. "
                      f"{n['plain']} operations are functions with the cursors of the pinned compiler.")


if __name__ == "__main__":
    main()
