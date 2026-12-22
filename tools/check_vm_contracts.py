#!/usr/bin/env python3
"""Test the three memory contracts on every run of the Cairo 2.22.0 corpus.

`alloc.segments`, `alloc.provenance` and `alloc.entry` (docs/spec/02-trust-base.md)
are premises about runs of the Cairo VM, the last also about the caller. This test runs each corpus program on the
VM on both routes: the pinned reference CASM, and the CASM of the native
compiler. `hc-oracle vm-run` records the run before relocation, and
`check_vm_contracts.lean` relocates it and applies the decision procedures of
`checker/HairyCairoChecker/SierraCasm/OwnershipTrace.lean`. Every run must
satisfy all three contracts, and every forged run or witness must be refused.

A pass is evidence for the runs listed, with this runner, and for nothing else.
In particular it says nothing about a prover that does not use the VM's
allocator. The entry function of every corpus program receives builtin pointers
and gas, never an array, so these runs do not test what a caller promises about
arrays. `HairyCairoChecker.V1.Calls.demo_entry` decides that for one small run. `conformance/vm-contracts.json` pins the result of every program.

Usage: python3 -I tools/check_vm_contracts.py --oracle <hc-oracle> --hc <hc> --hs <hc-hs>
           [--corpus DIR] [--report FILE] [--write-pin FILE] [--only NAME ...]
"""

from __future__ import annotations

import argparse
from collections import Counter
import json
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
RELEASE = "2.22.0"
PIN = ROOT / "conformance" / "vm-contracts.json"
PROGRAMS = 100
ROUTES = ("reference", "native")
CLAUSES = {"image", "trace", "relocation", "registers", "bounded", "complete", "allocations",
           "disjoint", "placed", "provenance", "entry"}
# Forgeries that apply to every run, and forgeries that some run of the corpus must admit.
ALWAYS = {"changed register", "short execution segment"}
SOMEWHERE = ALWAYS | {
    "late allocation", "short segment", "allocation listed twice", "floor above an allocation",
    "empty pointer map", "overlapping segments", "overlapping segments, moved one declared empty",
    "overlapping segments, refused by provenance alone", "segment on the stack",
    "segment on the stack, moved one declared empty",
    "argument without a color", "one argument as two arrays"}


def run(*command, cwd=ROOT, env=None):
    result = subprocess.run([str(part) for part in command], cwd=cwd, env=env, capture_output=True, text=True)
    if result.returncode:
        raise SystemExit(f"{' '.join(map(str, command))}\n{result.stdout}{result.stderr}")
    return result.stdout


def record(options, name, route, work):
    """Run one program on the VM, and compare the public outcome with the pinned one."""
    source = options.corpus / name
    sierra, casm = source / "program.sierra.json", source / "program.casm.json"
    if route == "native":
        sierra, casm = work / f"{name}.sierra.json", work / f"{name}.casm.json"
        # The native compiler must not reach the reference compiler or its library.
        env = {k: v for k, v in os.environ.items() if k not in {"HC_CORELIB", "HC_SCARB_METADATA"}}
        env.update(HC_HS=str(options.hs), HC_ORACLE=str(work / "absent"))
        run(options.hc, "compile-cairo", source / "program.cairo", "--frontend", "native",
            "--target-cairo", RELEASE, "-o", sierra, "--casm", casm, env=env)
    output = work / f"{name}.{route}.json"
    run(options.oracle, "vm-run", sierra, "--casm", casm, "-o", output)
    report = json.loads(output.read_bytes())
    pinned = json.loads((source / "run.json").read_bytes())
    outcome = report["outcome"]
    if (report["producer"] != f"cairo-lang {RELEASE}" or outcome["outcome"] != "returned"
            or outcome["status"] != pinned["status"] or outcome["values"] != pinned["values"]
            or route == "reference" and outcome["steps"] != pinned["resources"]["steps"]):
        raise SystemExit(f"{name} ({route}): the recorded run is not the pinned one: {outcome}")
    functions = [f["id"]["id"] for f in json.loads(sierra.read_bytes())["funcs"]
                 if f["id"].get("debug_name") == pinned["entry"]]
    if len(functions) != 1:
        raise SystemExit(f"{name} ({route}): expected one entry function, found {functions}")
    return [f"{name}/{route}", str(output), str(casm), str(sierra), str(functions[0])]


def judge(name, result):
    """The problems of one result."""
    if "skip" in result:
        return [f"{name}: skipped, {result['skip']}"]
    if set(result["clauses"]) != CLAUSES:
        return [f"{name}: unexpected clauses"]
    if result["holds"] is not True or not all(result["clauses"].values()):
        failed = [key for key, ok in result["clauses"].items() if not ok]
        return [f"{name}: the run does not satisfy {', '.join(failed)}"]
    refused = result["refused"]
    problems = [f"{name}: accepted a forgery: {key}" for key, ok in refused.items() if ok is not True]
    if not ALWAYS <= set(refused) <= SOMEWHERE:
        problems.append(f"{name}: unexpected forgeries {sorted(refused)}")
    if result["compared"] is False:
        problems.append(f"{name}: Alloc.contractB or Prov.provB disagrees")
    if result["arguments"][0]:
        problems.append(f"{name}: the entry function receives an array: review the module documentation")
    return problems


def pin(results):
    """One short row for each run: verdict, steps, allocations by kind and forgeries refused."""
    rows = {route: {name: [
        "skip" if "skip" in r else "pass" if r["holds"] else "fail", r.get("steps", 0),
        *(r.get("allocations", {}).get(kind, 0) for kind in ("segment", "constant", "maker")),
        sum(ok is True for ok in r.get("refused", {}).values())] for name, r in sorted(rows.items())}
        for route, rows in results.items()}
    head = {"format": "hc-test/vm-contracts-pin/v1", "upstream": RELEASE,
            "columns": ["verdict", "steps", "segment", "constant", "maker", "forgeries_refused"]}
    body = ",\n".join(f' "{route}": {{\n' + ",\n".join(f'  "{name}": {json.dumps(row)}' for name, row in table.items())
                      + "\n }" for route, table in rows.items())
    text = json.dumps(head, indent=1)[:-2] + ",\n" + body + "\n}\n"
    json.loads(text)
    return text


def summary(results):
    """Counts for one route."""
    forged = Counter(key for r in results.values() for key in r.get("refused", ()))
    made = {kind: {"allocations": sum(r["allocations"][kind] for r in results.values() if "allocations" in r),
                   "runs": sum(r["allocations"][kind] > 0 for r in results.values() if "allocations" in r)}
            for kind in ("segment", "constant", "maker")}
    return {
        "pass": sum(r.get("holds") is True for r in results.values()),
        "fail": sum(r.get("holds") is False for r in results.values()),
        "skip": sum("skip" in r for r in results.values()),
        "steps": sum(r.get("steps", 0) for r in results.values()),
        "without_allocation": sum(not any(r["allocations"].values()) for r in results.values() if "allocations" in r),
        "made": made, "compared": sum(r.get("compared") is True for r in results.values()),
        "pointer_arguments": sum(r.get("arguments", [0, 0])[1] for r in results.values()),
        "refused": dict(sorted(forged.items())),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for tool in ("oracle", "hc", "hs"):
        parser.add_argument(f"--{tool}", type=Path, required=True)
    parser.add_argument("--corpus", type=Path, default=ROOT / "build/targets" / RELEASE / "corpus")
    parser.add_argument("--report", type=Path, help="write every result as JSON")
    parser.add_argument("--write-pin", type=Path, help="write a proposal for conformance/vm-contracts.json")
    parser.add_argument("--only", action="append", default=[], help="test this program only (repeatable)")
    options = parser.parse_args()
    for tool in ("oracle", "hc", "hs", "corpus"):
        setattr(options, tool, getattr(options, tool).resolve())
    if RELEASE not in run(options.oracle, "version"):
        raise SystemExit(f"the reference compiler is not {RELEASE}")
    names = sorted(path.parent.name for path in options.corpus.glob("*/program.cairo"))
    if len(names) != PROGRAMS:
        raise SystemExit(f"expected {PROGRAMS} corpus programs, found {len(names)}")
    if unknown := set(options.only) - set(names):
        raise SystemExit(f"unknown programs {sorted(unknown)}")
    names = options.only or names
    results = {route: {} for route in ROUTES}
    with tempfile.TemporaryDirectory() as scratch:
        work = Path(scratch)
        manifest = work / "manifest.json"
        manifest.write_text(json.dumps([record(options, name, route, work) for route in ROUTES for name in names]))
        out = run(os.getenv("LAKE", "lake"), "env", "lean", "-DwarningAsError=true", "--run",
                  "../tools/check_vm_contracts.lean", manifest, cwd=ROOT / "checker")
    for line in out.splitlines():
        entry = json.loads(line)
        name, route = entry["name"].rsplit("/", 1)
        results[route][name] = entry["result"]
    problems = []
    for route, rows in results.items():
        if sorted(rows) != sorted(names):
            raise SystemExit(f"{route}: missing results")
        problems += [why for name, row in rows.items() for why in judge(f"{name} ({route})", row)]
        counts = summary(rows)
        print(f"{route}: {json.dumps(counts)}")
        if not options.only and (missing := SOMEWHERE - set(counts["refused"])):
            problems.append(f"{route}: no run admits the forgeries {sorted(missing)}")
    if options.report:
        options.report.write_text(json.dumps({"format": "hc-test/vm-contracts/v1", "upstream": RELEASE,
                                              "results": results}, indent=1, sort_keys=True) + "\n")
    if not options.only and not problems:
        text = pin(results)
        if options.write_pin:
            options.write_pin.write_text(text)
        elif text != PIN.read_text():
            problems.append("the results differ from conformance/vm-contracts.json: review a --write-pin proposal")
    if problems:
        raise SystemExit("\n".join(problems))
    print(f"The three memory contracts hold on {len(names)} runs per route, and every forgery was refused.")


if __name__ == "__main__":
    main()
