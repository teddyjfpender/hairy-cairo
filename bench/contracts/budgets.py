"""Probe repriced contracts near observed consumption on isolated snapshots.

Compare the first successful call per entry with a changed high-budget
charge. The anchors are observations, never assumed minimum safe budgets.
Every normal call must still match the original high-budget measurements.
"""
from __future__ import annotations

import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from reprice import ROOT, encoded, normalized, pair, read, replay, require, resolve, run, select, sha256_file  # noqa: E402


def plan(calls, rows):
    names, steps, probes = set(), [], []
    for idx, (step, row) in enumerate(zip(calls, rows, strict=True)):
        name = step["name"]
        a, b = row["gas_consumed"]
        if row["status"] == "success" and a != b and name not in names:
            names.add(name)
            for gas in sorted({a, b, a - 1, b - 1, (a + b) // 2}):
                trial = dict(step, gas=gas, probe_status=True, probe_only=True)
                trial.pop("expect", None)
                probes.append((idx, True))
                steps.append(trial)
        probes.append((idx, False))
        steps.append(step)
    return steps, probes


def outcome(step, observed, row):
    require(observed["name"] == step["name"], "changed probe order")
    require(observed["gas_consumed"] + observed["gas_counter"] == step["gas"], "gas accounting")
    effects = sha256(encoded(normalized(observed["effects"]))).hexdigest()
    if observed["status"] == "success":
        require(observed["values"] == row["values"] and observed["syscalls"] == row["syscalls"]
                and effects == row["effects_sha256"], "low-budget success differs")
    return {"status": observed["status"], "values": observed["values"], "effects_sha256": effects,
            "gas_consumed": observed["gas_consumed"]}


def measure(args, index, name, row):
    module, calls = args.fixtures[name]
    src, entries, stock, path = resolve(args, module, index)
    work = args.saved / name
    program = work / "bundle/program.sierra.json"
    moved = work / "bundle/program.entries.json"
    new_class, new_stock = work / "new.contract_class.json", work / "new.compiled_contract_class.json"
    require(row == read(work / "result.json") and row["receipt"]["scope"] == "complete", "need a verified replay")
    require(row["fixture_sha256"] == sha256(encoded({"calls": calls})).hexdigest()
            and row["module"] == module and row["class_id"] == [replay.identity(read(f)) for f in (path, new_class)]
            and row["sierra_sha256"] == sha256_file(src) and row["entries_sha256"] == sha256_file(entries),
            "different programs or fixtures")
    for f in (program, moved):
        require(row["report"]["sha256"][f.name] == sha256_file(f), "changed artifact")
    steps, schedule = plan(calls, row["calls"])
    if len(steps) == len(calls):
        return []
    with tempfile.TemporaryDirectory(prefix="hc-contract-budgets-") as directory:
        scenario = Path(directory) / "isolated.json"
        scenario.write_bytes(encoded({"calls": steps, "include_effects": True}))
        old = run(args, scenario, src, entries, stock, path)
        new = run(args, scenario, program, moved, new_stock, new_class)
    result = []
    for step, (i, trial), a, b in zip(steps, schedule, old["calls"], new["calls"], strict=True):
        expected = row["calls"][i]
        if not trial:
            require(pair(step, a, b) == expected, "a probe changed the high-budget comparison")
            continue
        result.append({"index": i, "name": step["name"], "budget": step["gas"],
                       "outcomes": [outcome(step, obs, expected) for obs in (a, b)]})
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ekubo", type=Path)
    parser.add_argument("--decoded", type=Path)
    parser.add_argument("--ecosystem", type=Path, required=True)
    parser.add_argument("--runner", type=Path, default=ROOT / "build/runners/release/o2-run")
    parser.add_argument("--saved", type=Path, required=True)
    parser.add_argument("--report", type=Path, required=True)
    parser.add_argument("--suite", choices=["contracts", "clob", "falcon", "falcon-vectors"], default="contracts")
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    source = read(args.report)
    require(source["format"] == "hc-contract-repriced/v1" and source["cairo"] == replay.TARGET, "wrong report")
    args.only = list(source["contracts"])
    args.fixtures = select(args, parser)
    index = replay.load()
    results = {}
    for name, row in source["contracts"].items():
        probes = measure(args, index, name, row)
        diffs = [t for t in probes if t["outcomes"][0]["status"] != t["outcomes"][1]["status"]]
        improved = sum(t["outcomes"][1]["status"] == "success" for t in diffs)
        print(name, len(probes), "isolated probes,", improved, "new successes,",
              len(diffs) - improved, "new panics", flush=True)
        results[name] = probes
    doc = {"format": "hc-contract-budget-probes/v1", "cairo": replay.TARGET,
           "report_sha256": sha256_file(args.report), "contracts": results}
    with args.out.open("x", encoding="utf-8") as stream:
        stream.write(json.dumps(doc, indent=2, sort_keys=True) + "\n")


if __name__ == "__main__":
    main()
