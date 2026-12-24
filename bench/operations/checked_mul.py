"""Measures `u256_checked_mul`, an operation that is NOT part of Cairo, on recorded contract calls.

The core library multiplies u256 values in one function, `u256_overflowing_mul`, which returns the
low half of the product and a flag. Most callers panic on overflow and drop the product. This adds
a second function that uses the operation, and redirects exactly the calls whose code drops the
product when the flag is set. All other calls keep the original function. So the results of the
program stay the same for every input, if the operation computes what its Lean proof says.

Both programs run the recorded calls from the same state. Status, return data, system calls, their
order, their data and their own charges must be equal. Gas, steps and builtins are reported.

Usage: python3 -I bench/operations/checked_mul.py --ekubo DIR --decoded DIR --ecosystem DIR
       [--optimized SAVED] --out FILE
"""
from __future__ import annotations

import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT / "bench" / "contracts")]
from reprice import encoded, pair  # noqa: E402
from run import call, read, replay, require, resolve, select, sha256_file  # noqa: E402

OPERATION = "u256_checked_mul"
DESCRIPTION = ROOT / "conformance" / "operations" / f"{OPERATION}.sierra-ops"
# The body of `u256_overflowing_mul` in Cairo 2.22.0, by the generic names of its operations.
BODY = "f93696c6e96994e94223f80b0b337fc9c1aae54199fba9ee8e02b61a489d318e"


class Program:
    """A Sierra program with numeric names."""

    def __init__(self, path: Path) -> None:
        self.json = read(path)
        self.libfuncs = {d["id"]["id"]: d["long_id"] for d in self.json["libfunc_declarations"]}
        self.types = {d["id"]["id"]: d["long_id"] for d in self.json["type_declarations"]}
        starts = sorted(f["entry_point"] for f in self.json["funcs"])
        self.ends = dict(zip(starts, [*starts[1:], len(self.json["statements"])], strict=True))

    def body(self, function: dict) -> str:
        """A digest of the operations of a function."""
        start = function["entry_point"]
        names = []
        for statement in self.json["statements"][start:self.ends[start]]:
            call = statement.get("Invocation")
            names.append(self.libfuncs[call["libfunc_id"]["id"]]["generic_id"] if call else "return")
        return sha256(" ".join(names).encode()).hexdigest()

    def libfunc(self, generic: str, args: list) -> dict:
        """The id of an operation, declared if it is new."""
        long = {"generic_id": generic, "generic_args": args}
        for key, found in self.libfuncs.items():
            if found == long:
                return {"id": key, "debug_name": None}
        key = max(self.libfuncs) + 1
        self.libfuncs[key] = long
        name = {"id": key, "debug_name": None}
        self.json["libfunc_declarations"].append({"id": name, "long_id": long})
        return name

    def type(self, generic: str, args: list) -> int:
        """The id of a type without values, declared if it is new."""
        long = {"generic_id": generic, "generic_args": args}
        for key, found in self.types.items():
            if found == long:
                return key
        key = max(self.types) + 1
        self.types[key] = long
        info = {"storable": False, "droppable": False, "duplicatable": False, "zero_sized": False}
        self.json["type_declarations"].append(
            {"id": {"id": key, "debug_name": None}, "long_id": long, "declared_type_info": info})
        return key


def replacement(p: Program, function: dict) -> list[dict]:
    """The body of the new function, as if it were at the start of the code. After an overflow it
    returns zeros, which no redirected call reads."""
    rc, u256, _ = (t["id"] for t in function["signature"]["param_types"])
    pair_type = function["signature"]["ret_types"][1]["id"]
    kind = p.types[pair_type]["generic_args"]
    require([a.get("Type", {}).get("id") for a in kind[1:2]] == [u256], "another result type")
    boolean = kind[2]["Type"]["id"]
    unit = p.types[boolean]["generic_args"][1]["Type"]["id"]
    word = p.types[u256]["generic_args"][1]["Type"]["id"]
    zero = p.type("Const", [{"Type": {"id": word, "debug_name": None}}, {"Value": [0, []]}])
    out: list[dict] = []

    def ty(n):
        return {"Type": {"id": n, "debug_name": None}}

    def var(n):
        return {"id": n, "debug_name": None}

    def step(name, args, inputs, branches):
        out.append({"Invocation": {
            "libfunc_id": p.libfunc(name, args), "args": [var(v) for v in inputs],
            "branches": [{"target": t, "results": [var(v) for v in vs]} for t, vs in branches]}})

    def one(name, args, inputs, results):
        step(name, args, inputs, [("Fallthrough", results)])

    def finish(product, overflow):
        one("struct_construct", [ty(unit)], [], [20])
        one("enum_init", [ty(boolean), {"Value": [overflow, [1] * overflow]}], [20], [21])
        one("struct_construct", [ty(pair_type)], [product, 21], [22])
        one("store_temp", [ty(rc)], [3], [3])
        one("store_temp", [ty(pair_type)], [22], [22])
        out.append({"Return": [var(3), var(22)]})

    step(OPERATION, [], [0, 1, 2], [("Fallthrough", [3, 4]), ({"Statement": 7 + 1}, [3])])
    one("branch_align", [], [], [])
    finish(4, 0)
    require(len(out) == 8, "wrong target")
    one("branch_align", [], [], [])
    one("const_as_immediate", [ty(zero)], [], [5])
    one("const_as_immediate", [ty(zero)], [], [6])
    one("struct_construct", [ty(u256)], [5, 6], [4])
    finish(4, 1)
    return out


def drops_on_overflow(p: Program, at: int) -> bool:
    """The call at a statement is followed by a test of the flag, whose second branch drops the
    product before anything else uses it."""
    code = p.json["statements"]

    def step(n):
        call = code[n].get("Invocation")
        if call is None:
            return "return", [v["id"] for v in code[n]["Return"]], []
        return (p.libfuncs[call["libfunc_id"]["id"]]["generic_id"], [v["id"] for v in call["args"]],
                [(b["target"], [v["id"] for v in b["results"]]) for b in call["branches"]])

    _, _, [(_, [_, both])] = step(at)
    name, inputs, branches = step(at + 1)
    if name != "struct_deconstruct" or inputs != [both]:
        return False
    product, flag = branches[0][1]
    name, inputs, branches = step(at + 2)
    if name != "enum_match_v2" or inputs != [flag]:
        return False
    here = branches[1][0]["Statement"]
    while True:
        name, inputs, branches = step(here)
        if product in inputs:
            return name == "drop"
        if len(branches) != 1 or branches[0][0] != "Fallthrough":
            return False
        here += 1


def rewrite(source: Path, out: Path) -> tuple[Path, list[int]] | None:
    """Redirects the calls. Gives the new program and the number of redirected and other calls."""
    p = Program(source)
    found = [f for f in p.json["funcs"] if p.body(f) == BODY]
    if not found:
        return None
    require(len(found) == 1, "the function appears twice")
    old = found[0]

    def calls(function):
        return p.libfunc("function_call", [{"UserFunc": function}])["id"]

    # Nothing moves: the new function is the last one.
    code = p.json["statements"]
    start = len(code)
    sites = [i for i, s in enumerate(code)
             if s.get("Invocation", {}).get("libfunc_id", {}).get("id") == calls(old["id"])]
    ours = [i for i in sites if drops_on_overflow(p, i)]
    name = {"id": max(f["id"]["id"] for f in p.json["funcs"]) + 1, "debug_name": None}
    p.json["funcs"].append(old | {"id": name, "entry_point": start})
    for i in ours:
        code[i]["Invocation"]["libfunc_id"] = {"id": calls(name), "debug_name": None}
    for statement in replacement(p, old):
        for branch in statement.get("Invocation", {}).get("branches", []):
            if branch["target"] != "Fallthrough":
                branch["target"] = {"Statement": branch["target"]["Statement"] + start}
        code.append(statement)
    sierra = out / "changed.sierra.json"
    sierra.write_bytes(encoded(p.json))
    return sierra, [len(ours), len(sites) - len(ours)]


def measure(args, scenario: list, src: Path, entries: Path, stock: Path, path: Path, work: Path):
    """One class with and without the operation."""
    changed = rewrite(src, work)
    if changed is None:
        return None
    sierra, sites = changed
    ir = work / "changed.ir.json"
    call(args.rust, "compile", sierra, "-o", work / "changed.casm.json", "--o2-ir", ir,
         "--entry-costs", entries, "--operations", DESCRIPTION)
    fixture = work / "scenario.json"
    fixture.write_bytes(encoded({"calls": scenario, "include_effects": True}))
    result = json.loads(call(args.runner, "contract", src, "--class", path, "--stock", stock,
                             "--entry-costs", entries, "--scenario", fixture, "--casm", ir, "--separate"))
    calls = [pair(*row) for row in zip(scenario, result["calls"], result["candidate_calls"], strict=True)]
    return {"calls": calls, "words": [result["stock_words"], result["candidate_words"]],
            "sites": sites, "sierra_sha256": sha256_file(src)}


def totals(row) -> dict:
    out = {key: [sum(c[key][i] for c in row["calls"]) for i in (0, 1)]
           for key in ("gas_consumed", "steps", "memory_holes")}
    out["range_checks"] = [sum(c["builtins"][i].get("range_check_builtin", 0) for c in row["calls"])
                           for i in (0, 1)]
    out["cheaper"] = sum(c["gas_consumed"][0] > c["gas_consumed"][1] for c in row["calls"])
    out["dearer"] = sum(c["gas_consumed"][0] < c["gas_consumed"][1] for c in row["calls"])
    return out | {"calls": len(row["calls"]), "words": row["words"],
                  "sites": dict(zip(("redirected", "kept"), row["sites"], strict=True))}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ekubo", type=Path, required=True)
    parser.add_argument("--decoded", type=Path, required=True)
    parser.add_argument("--ecosystem", type=Path, required=True)
    parser.add_argument("--optimized", type=Path,
                        help="what `reprice.py --save` wrote: measure on the optimized classes")
    parser.add_argument("--runner", type=Path, default=ROOT / "build/runners/release/o2-run")
    parser.add_argument("--rust", type=Path, default=ROOT / "rs/target/release/hc")
    parser.add_argument("--only", action="append")
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    index = replay.load()
    rows = {}
    for suite in ("contracts", "clob"):
        args.suite, args.details = suite, {}
        only, args.only = args.only, None
        fixtures = select(args, parser)
        args.only = only
        for name, (module, calls) in fixtures.items():
            if only and name not in only:
                continue
            src, entries, stock, path = resolve(args, module, index)
            if args.optimized:
                saved = args.optimized / name
                src, entries = (saved / "bundle" / f for f in ("program.sierra.json", "program.entries.json"))
                stock, path = (saved / f"new.{f}.json" for f in ("compiled_contract_class", "contract_class"))
            with tempfile.TemporaryDirectory(prefix="hc-operation-") as work:
                row = measure(args, calls, src, entries, stock, path, Path(work))
            if row is None:
                print(f"{name}: does not have the function", flush=True)
                continue
            rows[name] = totals(row) | {"sierra_sha256": row["sierra_sha256"]}
            print(name, json.dumps(rows[name]), flush=True)
    report = {"format": "hc-operation-measurement/v1", "operation": OPERATION, "part_of_cairo": False,
              "cairo": replay.TARGET, "description_sha256": sha256_file(DESCRIPTION),
              "optimized": args.optimized is not None, "contracts": rows}
    args.out.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")


if __name__ == "__main__":
    main()
