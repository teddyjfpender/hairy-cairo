"""Test the checker behind `optimize-sierra --never-dearer`.

First compare the value-level meaning of Sierra (`hc-check sierra-values`) with runs of the pinned
Cairo 2.22.0 compiler on its VM. Then replay an accepted improvement and refuse changed ones. Run after
building hc, hc-oracle, hc-check and the pinned corpus.
"""

import argparse
from copy import deepcopy
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import tempfile

from check_sierra_traces import CORPUS, edge, identifier, pinned, products, read, require, run, save, ty

MAX = 2**128 - 1
WORDS = [0, 1, 5, 2**127, MAX]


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
            row["declared_type_info"] = {"storable": False, "droppable": False,
                                         "duplicatable": False, "zero_sized": False}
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
        const = self.declare("type_declarations", "Const", ty(self.types["u128"]), {"Value": [1, [n]] if n else [0, []]})
        self.emit("const_as_immediate", [], [var], param=[ty(const)])

    def ret(self, *values):
        """The range-check pointer comes first if there are two results."""
        for value, name in zip(values, ["RangeCheck", "u128"][-len(values):]):
            self.emit("store_temp", [value], [value], param=[ty(self.types[name])])
        self.doc["statements"].append({"Return": list(map(identifier, values))})

    def function(self, name, params, body, cases):
        """Explicit parameters are u128. Parameter 0 is the range check when asked for."""
        rc = "RangeCheck"
        kinds = [self.types[rc]] * params[0] + [self.types["u128"]] * params[1]
        result = [self.types[rc]] * params[0] + [self.types["u128"]]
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

    def sums(generic, flag):
        def body(p):
            other = p.emit(generic, [0, 1, 2], [3, 4], [5, 6])
            for n, (rc, value) in enumerate([(3, 4), (5, 6)]):
                if n:
                    p.land(other)
                if flag:
                    p.emit("drop", [value], [], param=[ty(word)])
                    p.tag(n, 7 + n)
                    value = 7 + n
                p.ret(rc, value)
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

    for name, generic in [("add", "u128_overflowing_add"), ("sub", "u128_overflowing_sub")]:
        p.function(name, (1, 2), sums(generic, False), pairs)
        p.function(name + "_flag", (1, 2), sums(generic, True), pairs)
    p.function("zero", (0, 1), zero, [(a,) for a in WORDS])
    for high in (False, True):
        p.function(f"mul_{high}", (1, 2), product(high), pairs)
        for pair in (10, 11):
            p.function(f"div_{pair}_{high}", (1, 4), divide(pair, high), quads + [(1, 2, 0, 0)])
    return p


def priced(doc):
    """Call the two product wrappers from entries that return their unused gas."""
    p = Extension(products(doc))
    prices = {"0": 60000}
    for fn in p.doc["funcs"][-2:]:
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
    return p.doc, prices


def compare(args, work, doc):
    """The two interpreters agree on each word and branch."""
    p = probes(doc)
    path = work / "probes.json"
    save(path, p.doc)
    count = 0
    for name, index, cases in p.cases:
        for case in cases:
            words = list(map(str, case))
            ours = json.loads(run([args.checker, "sierra-values", path, str(index), *words]).stdout)
            flags = [x for w in words for x in ("--arg", w)]
            theirs = json.loads(run([args.oracle, "run", path, "--no-gas", "--entry", f"probe::{name}",
                                     *flags]).stdout)
            values = list(map(int, theirs["values"]))
            require(ours == values, f"{name}{case}: {ours} here, {values} in Cairo 2.22.0")
            count += 1
    return count


def charges(args, sierra, entries):
    out = sierra.with_suffix(".charges.json")
    run([args.oracle, "gas-costs", sierra, "--entry-costs", entries, "-o", out])
    return out


def forgeries(args, work, doc):
    """Change an accepted pair one place at a time."""
    old = work / "old.json"
    source, prices = priced(doc)
    save(old, source)
    entries = work / "entries.json"
    save(entries, prices)
    bundle = work / "bundle"
    cmd = [args.hc, "optimize-sierra", old, "-o", bundle, "--reprice-gas", "--never-dearer",
           "--specialize-products", "--entry-costs", entries]
    report = json.loads(run(cmd + ["--require-rewrite"]).stdout)
    require(report["never_dearer"] == "value-level Sierra" and report["rewrites"] == {"narrow": 4},
            f"unexpected selection: {report}")
    run(cmd + ["--verify"])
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
            require("never costs more in value-level Sierra" in run(cmd).stdout, f"{label}: no verdict")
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

    def observe(doc):
        n = max(libs) + 1
        doc["libfunc_declarations"].append(
            {"id": identifier(n), "long_id": {"generic_id": "get_unspent_gas", "generic_args": []}})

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
    judge("reads the wallet", observe, "can observe the remaining gas")
    judge("changed declaration", lambda d: d["libfunc_declarations"][0]["long_id"].update(generic_id="x"),
          "a libfunc declaration changed")
    judge("changed entry price", lambda d: None, "prices changed",
          change=lambda t: t["entry_costs"][0].update(cost=60001))
    return count


def selections(args, work):
    """Keep a branch site that never costs more, and refuse the others with their reason."""
    count = 0
    for name, kept in [("amm_swap", 1), ("panic_message", 0), ("erc20_supply_u256", 0)]:
        source = pinned(args.corpus, name)
        main = next(f for f in read(source)["funcs"] if f["id"]["debug_name"].endswith("::main"))
        prices, out, loose = [work / f"{name}{end}" for end in (".json", "", "-loose")]
        save(prices, {str(main["entry_point"]): 1000000})
        flags = ["--reprice-gas", "--inline-branches", "--entry-costs", prices]
        cmd = [args.hc, "optimize-sierra", source, "--never-dearer", *flags]
        first = run([*cmd, "-o", out])
        rewrites = json.loads(first.stdout)["rewrites"]
        require(rewrites == ({"branches": kept} if kept else {}), f"{name}: selected {rewrites}")
        run([*cmd, "-o", out, "--verify"])
        if not kept:
            refused = first.stderr.count("refused the call at row")
            require(refused, f"{name}: no reason for the refused sites")
            require(read(out / "program.sierra.json") == read(source), f"{name}: program changed")
            run([args.hc, "optimize-sierra", source, "-o", loose, "--require-rewrite", *flags])
            run([*cmd, "-o", loose, "--verify"], 1, "OBL-IMPROVE")
            count += refused
        for flag in ("--reuse-addresses", "--share-stores", "--tail-loops"):
            run([*cmd, "-o", work / "conflict", flag], 2, "cannot be used with")
    return count


def refunds(args, work):
    """Pass the gas counter to helpers, give back unused gas, and refuse sites that can cost more."""
    count = 0
    others = ["--specialize-products", "--inline", "--inline-branches"]
    for name, flags, threaded, dearer in [("amm_swap", others, [0, 2, 1], []),
                                          ("merkle_claim", [], [0, 0], [0])]:
        source = pinned(args.corpus, name)
        main = next(f for f in read(source)["funcs"] if f["id"]["debug_name"].endswith("::main"))
        prices, out = work / f"{name}-refund.json", work / f"{name}-refund"
        save(prices, {str(main["entry_point"]): 1000000})
        cmd = [args.hc, "optimize-sierra", source, "-o", out, "--reprice-gas", "--refund-branches",
               "--entry-costs", prices, *flags]
        run(cmd, 2, "--never-dearer")
        cmd.append("--never-dearer")
        first = run(cmd)
        refused = [int(line.split()[6].rstrip(":")) for line in first.stderr.splitlines()
                   if line.startswith("refund: refused the call at row")]
        require(refused == dearer, f"{name}: refused {refused}")
        run([*cmd, "--verify"])
        proof = out / "refund.cert.json"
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
            run([*cmd, "--verify"], 1, "missing or different refund.sierra.json")
    return count


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("hc", type=Path)
    parser.add_argument("oracle", type=Path)
    parser.add_argument("checker", type=Path)
    parser.add_argument("--corpus", type=Path, default=CORPUS)
    args = parser.parse_args()
    for name in ("hc", "oracle", "checker"):
        setattr(args, name, getattr(args, name).resolve(strict=True))
    os.environ.update(HC_CHECK=str(args.checker), HC_ORACLE=str(args.oracle))
    with tempfile.TemporaryDirectory(prefix="hc-improvement-") as temp:
        work = Path(temp)
        doc = read(pinned(args.corpus, "amm_swap"))
        same = compare(args, work, doc)
        refused = forgeries(args, work, doc)
        dearer = selections(args, work) + refunds(args, work)
    print(f"Improvement checker: {same} runs agree with Cairo 2.22.0, "
          f"{refused} changed programs and {dearer} dearer call sites refused.")


if __name__ == "__main__":
    main()
