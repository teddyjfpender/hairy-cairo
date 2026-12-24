"""Check the repriced Sierra pipeline and independently exercise its Lean replayers.

Run after building hc, hc-check and the pinned 2.22.0 corpus. No contract
downloads, oracle, source compiler or VM are needed. Each forgery starts from
a witness accepted by the same checker over the same three JSON paths.
"""

import argparse
from copy import deepcopy
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import manifest  # noqa: E402

CORPUS = Path(__file__).resolve().parents[1] / "build/targets/2.22.0/corpus"
STAGES = ("tail", "share", "hash", "inline", "branches")


def require(condition, message):
    if not condition:
        raise ValueError(message)


def save(path, value):
    path.write_text(json.dumps(value, separators=(",", ":")) + "\n", encoding="utf-8")


def read(path):
    return json.loads(path.read_bytes())


def identifier(n):
    return {"id": n, "debug_name": None}


def declaration(n, name, *args):
    return {"id": identifier(n), "long_id": {"generic_id": name, "generic_args": list(args)}}


def ty(n):
    return {"Type": identifier(n)}


def edge(results, target="Fallthrough"):
    return {"results": list(map(identifier, results)), "target": target}


class Program:
    """Small typed, metered test cases with stable statement and variable IDs."""

    def __init__(self):
        self.types, self.ops, self.rows, self.funcs = [], [], [], []
        self.felt = self.declare("felt252")
        self.nz = self.declare("NonZero", ty(self.felt))

    def declare(self, name, *args):
        i = len(self.types)
        decl = declaration(i, name, *args)
        copy = name not in ("Const", "Pedersen", "RangeCheck")
        decl["declared_type_info"] = dict(storable=name != "Const", duplicatable=copy,
                                          droppable=copy, zero_sized=False)
        self.types.append(decl)
        return i

    def op(self, name, param=None):
        args = [] if param is None else [ty(param)]
        if name == "function_call":
            args = [{"UserFunc": identifier(param)}]
        decl = declaration(len(self.ops), name, *args)
        for existing in self.ops:
            if existing["long_id"] == decl["long_id"]:
                return existing["id"]
        self.ops.append(decl)
        return decl["id"]

    def start(self, params, results):
        self.funcs.append({
            "entry_point": len(self.rows), "id": identifier(len(self.funcs)),
            "signature": {"param_types": list(map(identifier, params)),
                          "ret_types": list(map(identifier, results))},
            "params": [{"id": identifier(i), "ty": identifier(t)} for i, t in enumerate(params)],
        })

    def emit(self, name, args=(), outputs=(), param=None):
        call = {"libfunc_id": self.op(name, param), "args": list(map(identifier, args)),
                "branches": [edge(outputs)]}
        self.rows.append({"Invocation": call})
        return call

    def split(self, value, nonzero):
        target = {}
        self.emit("felt252_is_zero", [value])["branches"].append(edge([nonzero], target))
        self.emit("branch_align")
        return target

    def otherwise(self, target):
        target["Statement"] = len(self.rows)
        self.emit("branch_align")

    def ret(self, *values):
        self.rows.append({"Return": list(map(identifier, values))})

    def finish(self):
        # A separate entry costing one store (100 const gas). Its PC must move
        # when any preceding body grows or shrinks, preserving this fixed price.
        self.start([self.felt], [self.felt])
        self.emit("store_temp", [0], [1], self.felt)
        self.ret(1)
        return {"version": 1, "type_declarations": self.types, "libfunc_declarations": self.ops,
                "statements": self.rows, "funcs": self.funcs}


def helper(branching):
    p = Program()
    f = p.felt
    p.start([f], [f])
    p.emit("rename", [0], [1], f)
    p.emit("store_temp", [1], [1], f)
    p.emit("function_call", [1], [2], 1)
    p.ret(2)
    p.start([f], [f])
    p.emit("dup", [0], [0, 1], f)
    if branching:
        p.op("jump")
        alternate = p.split(1, 2)
        p.emit("store_temp", [0], [3], f)
        p.ret(3)
        p.otherwise(alternate)
        p.emit("drop", [2], (), p.nz)
        p.emit("store_temp", [0], [4], f)
        p.ret(4)
    else:
        p.emit("felt252_add", [0, 1], [2])
        p.emit("store_temp", [2], [3], f)
        p.ret(3)
    return p.finish()


def paid_loop():
    """Forward one immutable three-cell tuple until gas withdrawal fails."""
    p = Program()
    rc, gas = p.declare("RangeCheck"), p.declare("GasBuiltin")
    p.types[gas]["declared_type_info"].update(duplicatable=False, droppable=False)
    data = p.declare("Struct", {"UserType": identifier([42])}, *[ty(p.felt)] * 3)
    p.op("jump")
    p.start([rc, gas, data], [rc, gas])
    p.emit("disable_ap_tracking")
    withdraw = p.emit("withdraw_gas", [0, 1], [3, 4])
    other = {}
    withdraw["branches"].append(edge([5, 6], other))
    p.emit("branch_align")
    for arg, t in zip([3, 4, 2], [rc, gas, data], strict=True):
        p.emit("store_temp", [arg], [arg], t)
    p.emit("function_call", [3, 4, 2], [7, 8], 0)
    p.ret(7, 8)
    p.otherwise(other)
    p.emit("drop", [2], (), data)
    for arg, t in zip([5, 6], [rc, gas], strict=True):
        p.emit("store_temp", [arg], [arg], t)
    p.ret(5, 6)
    return p.finish()


def divisors():
    """Three divisions with the same nonzero divisor. No fixed literal is needed."""
    p = Program()
    rc, word = p.declare("RangeCheck"), p.declare("u128")
    nz = p.declare("NonZero", ty(word))
    p.start([rc, word, nz], [rc, word])
    p.emit("dup", [2], [2, 3], nz)
    p.emit("store_temp", [1], [1], word)
    p.emit("store_temp", [3], [3], nz)
    p.emit("u128_safe_divmod", [0, 1, 3], [4, 5, 6])
    p.emit("drop", [6], (), word)
    p.emit("dup", [2], [2, 7], nz)
    p.emit("store_temp", [7], [7], nz)
    p.emit("u128_safe_divmod", [4, 5, 7], [8, 9, 10])
    p.emit("drop", [10], (), word)
    p.emit("store_temp", [2], [2], nz)
    p.emit("u128_safe_divmod", [8, 9, 2], [11, 12, 13])
    p.emit("drop", [13], (), word)
    p.emit("store_temp", [11], [11], rc)
    p.emit("store_temp", [12], [12], word)
    p.ret(11, 12)
    return p.finish()


def address_pair():
    """The two keys agree. One path exits after the first hash and drops the prefix."""
    p = Program()
    f = p.felt
    ped, rc = p.declare("Pedersen"), p.declare("RangeCheck")
    key, addr = p.declare("ContractAddress"), p.declare("StorageBaseAddress")
    wrapper = p.declare("Struct", {"UserType": identifier([42])}, ty(f))
    prefix = p.declare("Const", ty(f), {"Value": [1, [17]]})
    wrapped = p.declare("Const", ty(wrapper), ty(prefix))
    p.op("dup", addr)
    p.op("rename", addr)

    def finish_arm(cursor, counter, address):
        p.emit("store_temp", [cursor], [24], ped)
        p.emit("store_temp", [counter], [25], rc)
        p.emit("store_temp", [address], [26], addr)
        p.ret(24, 25, 26)

    p.start([ped, rc, key, f], [ped, rc, addr])
    p.emit("dup", [2], [2, 4], key)
    p.emit("contract_address_to_felt252", [4], [5])
    p.emit("const_as_immediate", (), [6], wrapped)
    p.emit("snapshot_take", [6], [7, 8], wrapper)
    p.emit("drop", [7], (), wrapper)
    p.emit("struct_deconstruct", [8], [9], wrapper)
    p.emit("rename", [9], [10], f)
    p.emit("dup", [10], [10, 11], f)
    p.emit("store_temp", [11], [11], f)
    p.emit("pedersen", [0, 11, 5], [12, 13])
    p.emit("store_temp", [13], [13], f)
    p.emit("storage_base_address_from_felt252", [1, 13], [14, 15])
    p.emit("store_temp", [14], [16], rc)
    alternate = p.split(3, 17)
    p.emit("drop", [15], (), addr)
    p.emit("dup", [2], [2, 18], key)
    p.emit("contract_address_to_felt252", [18], [19])
    p.emit("store_temp", [10], [10], f)
    p.emit("pedersen", [12, 10, 19], [20, 21])
    p.emit("store_temp", [21], [21], f)
    p.emit("storage_base_address_from_felt252", [16, 21], [22, 23])
    p.emit("drop", [2], (), key)
    finish_arm(20, 22, 23)
    p.otherwise(alternate)
    p.emit("drop", [17], (), p.nz)
    p.emit("drop", [2], (), key)
    p.emit("drop", [10], (), f)
    finish_arm(12, 16, 15)
    return p.finish()


def products(original):
    """Add small wrappers to the pinned 2.22 AMM program.

    The original AMM multiplies an arbitrary value by 997 twice. Also
    exercise the other direction and the case where both high words
    are known to vanish. Reuse its declarations and original operator.
    """
    doc = deepcopy(original)
    funcs, rows = doc["funcs"], doc["statements"]
    for both in (False, True):
        fn = deepcopy(funcs[3])
        fn["id"] = identifier(max(f["id"]["id"] for f in funcs) + 1)
        fn["entry_point"] = len(rows)
        fn["params"] = fn["params"][:1 if both else 2]
        fn["signature"]["param_types"] = [p["ty"] for p in fn["params"]]
        funcs.append(fn)
        literal, rc, first, second, call = deepcopy(rows[:5])
        if both:
            other = deepcopy(literal)
            other["Invocation"]["branches"][0]["results"] = [identifier(1)]
            rows.append(other)
        rows.extend([literal, rc, second, first, call])
        first["Invocation"]["args"] = [identifier(1)]
        first["Invocation"]["branches"][0]["results"] = [identifier(1)]
        call["Invocation"]["args"] = list(map(identifier, [0, 3, 1]))
        rows.append({"Return": list(map(identifier, [4, 5]))})
    return doc


def split_return(original):
    """Put an early return at its function's tail, reached by a new plain jump.

    Recovery of the entire original pinned program is an independent oracle
    for the permutation, all explicit edges, and later function entries.
    """
    doc = deepcopy(original)
    rows = doc["statements"]
    stop = doc["funcs"][1]["entry_point"]
    site = next(i for i in range(stop-1) if "Return" in rows[i])
    jump = next(d["id"] for d in doc["libfunc_declarations"]
                if d["long_id"] == {"generic_id": "jump", "generic_args": []})
    for fn in doc["funcs"][1:]:
        fn["entry_point"] += 1
    for row in rows:
        for branch in row.get("Invocation", {}).get("branches", []):
            dest = branch["target"]
            if dest != "Fallthrough" and dest["Statement"] >= stop:
                dest["Statement"] += 1
    rows.insert(stop, rows[site])
    rows[site] = {"Invocation": {"libfunc_id": jump, "args": [],
                                 "branches": [edge([], {"Statement": stop})]}}
    return doc, site


def run(cmd, status=0, reason="", **kwargs):
    proc = subprocess.run(cmd, text=True, capture_output=True, timeout=120, **kwargs)
    # With --json, a command of hc prints the reason on the standard output.
    require(proc.returncode == status and reason in proc.stderr + proc.stdout and "panicked at" not in proc.stderr,
            f"{cmd}: expected exit {status} and {reason!r}, got {proc.returncode}\n"
            f"{proc.stdout[:500]}\n{proc.stderr[:1000]}")
    return proc


def replay(checker, work, stage, source, output, cert, *, split=None):
    """Exercise the actual Lean entry point outside the CLI's byte comparisons."""
    paths = [work / f"replay-{name}.json" for name in ("source", "output", "cert")]
    command = [checker, "sierra-" + stage, *paths]
    baseline = {"source": source, "output": output, "cert": cert}
    for path, doc in zip(paths, baseline.values()):
        save(path, doc)
    result = run(command)
    require(result.stdout.startswith(f"{paths[-1]}: accepted: sierra-{stage}, "),
            f"{stage}: missing positive checker verdict: {result.stdout[:300]}")
    count = 0

    def reject(label, *edits, reason=""):
        # Each edit is a sequence of dict keys / list indices, then the new value.
        # Start with a fresh copy and rewrite all files, including the unchanged ones.
        nonlocal count
        forged = deepcopy(baseline)
        for *path, key, value in edits:
            target = forged
            for part in path:
                target = target[part]
            require(target[key] != value, f"{stage}/{label}: ineffective mutation")
            target[key] = value
        for path, doc in zip(paths, forged.values()):
            save(path, doc)
        try:
            result = run(command, 1, f"{paths[-1]}: rejected: ")
            require(reason in result.stderr and "accepted:" not in result.stdout,
                    f"unexpected verdict: {result.stderr.strip()}")
        except ValueError as error:
            raise ValueError(f"{stage}/{label}: {error}") from error
        count += 1

    # The optional stages also produce a final trace witness, often an identity.
    # Exercise those positives but concentrate mutations on a real deletion.
    if stage == "traces" and split is None:
        return count
    reject("unknown format", ("cert", "format", "unrecognized"))
    reject("changed output entry", ("output", "funcs", 1, "entry_point", 0))
    reject("changed source", ("source", "funcs", 0, "id", "debug_name", "forged"))
    reject("changed return", ("output", "statements", -1, "Return", 0, "id", 99999))
    # Alter both sides identically. Mere declaration equality must not be enough.
    decls = source["libfunc_declarations"]
    unused_id = max(d["id"]["id"] for d in decls) + 1
    for name, extra, reason in [
        ("gas observation", declaration(unused_id, "get_available_gas"), "gas observation"),
        ("repeated libfunc id", decls[0], "duplicate libfunc"),
    ]:
        reject(name, *((side, "libfunc_declarations", decls + [extra])
                       for side in ("source", "output")), reason=reason)

    if stage == "traces":
        order = cert["order"]
        require(split not in order and sorted(order) != order, "expected a moved block and a cut")
        reject("duplicate index", ("cert", "order", 1, order[0]))
        reject("index past end", ("cert", "order", 1, len(source["statements"])))
        reject("short order", ("cert", "order", order[:-1]))
        reject("unjustified omission", ("cert", "order", 1, split))
        jump = ("source", "statements", split, "Invocation")
        reject("jump with input", (*jump, "args", [identifier(0)]), reason="not a plain jump")
        reject("wrong bypass", (*jump, "branches", 0, "target", "Statement", 0))
        reject("cross-function bypass",
               (*jump, "branches", 0, "target", "Statement", source["funcs"][1]["entry_point"]))
        # Target the removed row from an otherwise retained conditional edge.
        pc, arm = next((pc, i) for pc, row in enumerate(output["statements"][:split])
                       for i, b in enumerate(row.get("Invocation", {}).get("branches", []))
                       if b["target"] != "Fallthrough")
        dest = ("statements", pc, "Invocation", "branches", arm, "target", "Statement")
        reject("labelled cut", ("source", *dest, split), reason="removed explicit target")
        reject("wrong relocated target", ("output", *dest, 0))
        return count

    sites = cert["sites"]
    if stage == "narrow":
        square = len(sites) == 1
        kinds = ["square"] if square else ["right", "right", "left", "both"]
        require([site["kind"] for site in sites] == kinds, f"unexpected specializations {sites}")
        site = ("cert", "sites", 0)
        reject("missing site", ("cert", "sites", sites[1:]))
        reject("repeated site", ("cert", "sites", sites + sites))
        reject("invent equality or width", (*site, "kind", "right" if square else "square"))
        reject("wrong product", (*site, "callee", 1))
        reject("wrong helper", (*site, "helper", 1))
        reject("wrong row", (*site, "call", 3))
        reject("rewired operand", ("output", "statements", 4, "Invocation", "args", 2, "id", 0))
        reject("changed helper signature", ("output", "funcs", -1, "signature", "ret_types", 1, "id", 0))
        reject("wrong low limb", ("output", "statements", -5, "Invocation", "args", 0, "id", 99))
        reject("wrong helper call", ("output", "libfunc_declarations", -1, "long_id", "generic_args",
                                     0, "UserFunc", "id", 1))
        start = next(f["entry_point"] for f in source["funcs"] if f["id"]["id"] == sites[0]["callee"])
        branch = next(pc for pc in range(start, start + 111)
                      if len(source["statements"][pc].get("Invocation", {}).get("branches", [])) == 2)
        reject("changed original branch", *((side, "statements", branch, "Invocation", "branches",
                                              1, "target", "Statement", 0) for side in ("source", "output")))
        if square:
            reject("lose equality", *((side, "statements", 2, "Invocation", "args", 0, "id", 1)
                                      for side in ("source", "output")))
        else:
            require(sites[0]["helper"] == sites[1]["helper"], "identical helpers must be shared")
            reject("wrong width side", (*site, "kind", "left"))
            zero = next(i for i, d in enumerate(source["type_declarations"])
                        if d["id"]["debug_name"] == "Const<u128, 0>")
            reject("nonzero high limb", *((side, "type_declarations", zero, "long_id", "generic_args",
                                            1, "Value", [1, [1]]) for side in ("source", "output")))
        return count
    require(len(sites) == 1, f"{stage}: expected one actual rewrite")
    reject("repeated site", ("cert", "sites", sites + sites))
    reject("missing site", ("cert", "sites", []))
    site = ("cert", "sites", 0)
    if stage == "tail":
        require(sites[0] == {"entry": 0, "call": 6, "fixed": [2]}, f"unexpected backedge {sites}")
        reject("fake constant", (*site, "fixed", [1, 2]))
        reject("wrong self-call", (*site, "call", 4))
        reject("incorrect entry", (*site, "entry", 1))
        reject("fake jump", ("cert", "jump", 1))
        reject("withdraw bypass", ("output", "statements", 7, "Invocation", "branches", 0,
                                    "target", "Statement", 4))
        reject("changed initial value", ("output", "statements", 1, "Invocation", "args", 0, "id", 2))
        reject("lost gas binder", ("output", "statements", 6, "Invocation", "branches", 0,
                                   "results", 0, "id", 4))
        reject("other target", ("source", "statements", 6, "Invocation", "libfunc_id", "id", 0))
        reject("wrong returned value", ("source", "statements", 7, "Return", 0, "id", 9))
        reject("labelled store", ("source", "statements", 1, "Invocation", "branches", 1,
                                   "target", "Statement", 5))
        reject("wrong stack order", ("source", "statements", 5, "Invocation", "args", 0, "id", 4))
    elif stage == "share":
        require(sites[0] == {"first": 0, "pivot": 2, "cuts": [6, 9]}, f"unexpected sharing {sites}")
        reject("missing root", (*site, "first", 1))
        reject("wrong first store", (*site, "pivot", 1))
        reject("unordered cuts", (*site, "cuts", [9, 6]))
        reject("repeated cut", (*site, "cuts", [6, 6, 9]))
        reject("skip division", (*site, "cuts", [6, 7, 9]))
        reject("unrelated divisor", ("source", "statements", 7, "Invocation", "args", 2, "id", 3))
        reject("lost alias", ("source", "statements", 5, "Invocation", "args", 0, "id", 3))
        reject("label inside chain", ("source", "statements", 4, "Invocation", "branches", 0,
                                      "target", {"Statement": 5}))
        reject("forged store", ("output", "statements", 0, "Invocation", "args", 0, "id", 1))
        reject("changed result", ("output", "statements", 2, "Invocation", "branches", 0,
                                   "results", 1, "id", 9))
    elif stage == "hash":
        require(sites[0] == {"first": 9, "second": 19, "drops": [30]},
                f"expected two hashes and one early exit, got {sites}")
        reject("wrong first hash", (*site, "first", 8))
        reject("wrong second hash", (*site, "second", 20))
        reject("missing exit", (*site, "drops", []), reason="carrier drop list")
        reject("duplicate exit", (*site, "drops", [30, 30]))
        reject("different second key", ("source", "statements", 16, "Invocation", "args", 0, "id", 3))
        reject("different hash input", ("source", "statements", 19, "Invocation", "args", 2, "id", 5))
        reject("enter midway", ("source", "statements", 13, "Invocation", "branches", 1,
                                  "target", "Statement", 17), reason="template interior")
        reject("wrong Pedersen cursor", ("output", "statements", 16, "Invocation", "args", 0, "id", 0))
        reject("wrong RC cursor", ("output", "statements", 17, "Invocation", "args", 0, "id", 14))
        reject("wrong saved address", ("output", "statements", 18, "Invocation", "args", 0, "id", 15))
        reject("unconverted exit drop", ("output", "statements", 27, "Invocation", "libfunc_id",
                                         source["statements"][30]["Invocation"]["libfunc_id"]))
    else:
        require(sites[0]["call"] == 2 and sites[0]["callee"] == 1 and
                sites[0]["removed_stores"] == [1], f"{stage}: omitted argument store expected")
        reject("different call", (*site, "call", 0))
        reject("different callee", (*site, "callee", 2))
        reject("remove entry", (*site, "removed_stores", [0, 1]))
        reject("duplicate store", (*site, "removed_stores", [1, 1]))
        reject("aliased call", ("source", "statements", 2, "Invocation", "branches", 0,
                                 "results", 0, "id", 1), reason="aliased call")
        reject("captured temporary", ("output", "statements", 1, "Invocation", "branches",
                                      0, "results", 1, "id", 1))
        reject("labelled argument store", ("source", "statements", 0, "Invocation", "branches",
                                          0, "target", {"Statement": 1}))
        if stage == "branches":
            reject("invent tracking", (*site, "track", True))
            reject("wrong cloned conditional", ("output", "statements", 2, "Invocation", "branches",
                                                 1, "target", "Statement", 0))
            reject("skip continuation", ("output", "statements", 5, "Invocation", "branches",
                                         0, "target", "Statement", 0))
            reject("wrong exit binder", ("output", "statements", 4, "Invocation", "branches",
                                         0, "results", 0, "id", 1))
    return count


def check_bundle(args, work, name, source, *, stage=None, split=None, expected=None):
    """Build and replay from the original source before attempting any mutations."""
    out = work / name
    old = read(source)
    flags = ["--contract", "--allow-dearer", "--rules", stage or "none"]
    fixed = {}
    if stage and stage != "narrow":
        prices = work / f"{stage}-prices.json"
        fixed = {str(old["funcs"][-1]["entry_point"]): 100}
        save(prices, fixed)
        flags += ["--entry-costs", prices]
    if split is not None or stage:
        flags += ["--require-rewrite"]
    verify = [args.hc, "verify", "--json", out, "--against", source, *flags]
    report = json.loads(run([args.hc, "optimize", "--json", source, "-o", out, *flags]).stdout)
    require(manifest(report) == read(out / "manifest.json") == manifest(json.loads(run(verify).stdout)),
            f"{name}: replay did not reproduce the manifest")
    require(report["format"] == "hc-optimization/contract/v1" and report["gas"] == "repriced",
            f"{name}: missing explicit gas repricing")
    digests = {p.name: sha256(p.read_bytes()).hexdigest() for p in out.iterdir()
               if p.name != "manifest.json"}
    require(report["sha256"] == digests, f"{name}: file inventory or digest mismatch")
    require((out / "base.sierra.json").read_bytes() == source.read_bytes()
            and read(out / "base.entries.json") == fixed, f"{name}: source or price changed")
    output = read(out / "program.sierra.json")
    require(report["statements"] == [len(old["statements"]), len(output["statements"])],
            f"{name}: statement counts do not match artifacts")
    if expected is not None:
        require(output == expected, f"{name}: did not recover the exact pinned Sierra")
    rejected = 0
    if stage:
        count = 4 if name == "widths" else 1
        require(report["rewrites"].get(stage) == count, f"{name}: optional pass did not fire")
        if stage == "narrow":
            require(not read(out / "program.entries.json"),
                    f"{name}: internal helper received an entry price")
        else:
            moved = {str(output["funcs"][-1]["entry_point"]): 100}
            require((stage == "tail" or fixed != moved) and read(out / "program.entries.json") == moved,
                    f"{name}: price did not follow the moved function")
        after = read(out / f"{stage}.sierra.json")
        rejected += replay(args.checker, work, stage, old, after, read(out / f"{stage}.cert.json"))
        old = after
    removed = len(old["statements"]) - len(output["statements"])
    require(report["removed_jumps"] == removed and report["rewrites"].get("traces", 0) == removed,
            f"{name}: reported the wrong number of cuts")
    rejected += replay(args.checker, work, "traces", old, output, read(out / "traces.cert.json"),
                       split=split)
    if name == "pinned":
        require(not report["rewrites"], "pinned identity case unexpectedly changed")
        refuse(args, work, source, "no supported Sierra rewrite", "--require-rewrite", code=1)
        refuse(args, work, source, "the comparison of gas needs --entry-costs", dearer=False)
    elif name == "inline":
        # These are CLI binding checks, separate from structural Lean replay.
        # Even a rehashed manifest must not redirect or change a trusted price.
        prices_file = out / "program.entries.json"
        save(prices_file, fixed)
        report["sha256"][prices_file.name] = sha256(prices_file.read_bytes()).hexdigest()
        save(out / "manifest.json", manifest(report))
        run(verify, 1, "program.entries.json")
        prices.write_text('{"0":100,"0":100}\n', encoding="utf-8")
        refuse(args, work, source, "duplicate entry statement", "--entry-costs", prices)
        save(prices, {"1": 100})
        refuse(args, work, source, "invalid entry cost or statement", "--entry-costs", prices)
    return rejected


def refuse(args, work, source, reason, *flags, dearer=True, code=2):
    """The exit code is 1 for the answer no, and 2 for a wrong option or file."""
    out = work / "refused"
    cmd = [args.hc, "optimize", "--json", source, "-o", out, "--contract", "--rules", "none", *flags]
    if dearer:
        cmd.append("--allow-dearer")
    run(cmd, code, reason)
    require(not out.exists(), "failed optimization published a bundle")


def pinned(corpus, case):
    relative = f"{case}/program.sierra.json"
    profile = Path(__file__).resolve().parents[1] / "conformance/profiles/2.22.0/MANIFEST.sha256"
    record = f"{sha256((corpus / relative).read_bytes()).hexdigest()}  {relative}"
    require(record in profile.read_text(encoding="utf-8").splitlines(), f"wrong 2.22.0 pin for {case}")
    return corpus / relative


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("hc", type=Path)
    parser.add_argument("oracle", type=Path)
    parser.add_argument("checker", type=Path)
    parser.add_argument("--corpus", type=Path, default=CORPUS)
    args = parser.parse_args()
    args.hc, args.checker = args.hc.resolve(strict=True), args.checker.resolve(strict=True)
    os.environ.update(HC_CHECK=str(args.checker), HC_ORACLE=str(args.oracle.resolve(strict=True)))
    with tempfile.TemporaryDirectory(prefix="hc-sierra-traces-") as temp:
        work = Path(temp)
        original = pinned(args.corpus, "option_result")
        expected = read(original)
        check_bundle(args, work, "pinned", original, expected=expected)
        refuse(args, work, pinned(args.corpus, "boxes_spans"),
               "explicit gas observation or unsupported gas operation get_unspent_gas")
        modified, site = split_return(expected)
        path = work / "split.json"
        save(path, modified)
        rejected = check_bundle(args, work, "split", path, split=site, expected=expected)
        for stage in STAGES:
            path = work / f"{stage}.json"
            generators = {"hash": address_pair, "share": divisors, "tail": paid_loop}
            save(path, generators[stage]() if stage in generators else helper(stage == "branches"))
            rejected += check_bundle(args, work, stage, path, stage=stage)
        rejected += check_bundle(args, work, "square", pinned(args.corpus, "u256_math"), stage="narrow")
        path = work / "widths.json"
        save(path, products(read(pinned(args.corpus, "amm_swap"))))
        rejected += check_bundle(args, work, "widths", path, stage="narrow")
    print(f"Repriced Sierra: 9 bundles replayed, 16 valid Lean witnesses, "
          f"{rejected} witness forgeries rejected, 6 CLI refusals.")


if __name__ == "__main__":
    main()
