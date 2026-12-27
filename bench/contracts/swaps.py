"""One command for the gas of recorded Ekubo swaps before and after `hc optimize --contract`.

It optimizes the public Ekubo Core class, asks for the claim `optimized-to-original` with `hc certify NEW --original
OLD`, runs all recorded calls on both classes, and prints a row for each successful swap. Results, requests and effects
have to be equal. It then runs the class after each rewrite alone, to show which rewrites changed code that the swaps
run, and what each one saved.

The claim says that the new class never costs more, up to where the original runs out of gas. How much a call saves is
measured, with the prices of the pinned testing VM.

    make swaps EKUBO_CLASSES=DIR EKUBO_DATA=DIR
    python3 -I bench/contracts/swaps.py --table
"""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from original import CLAIM, digest, rewritten  # noqa: E402
from reprice import ROOT, call, encoded, execute, read, replay, require  # noqa: E402
from run import resolve, select  # noqa: E402

RECORD = Path(__file__).with_name("swaps.json")
FORMAT = "hc-bench/swaps/v1"
# What accepts each rewrite inside `hc optimize`. The claim itself comes from one more check of the final class, which
# does not know the rewrites.
CHECKERS = {"comparison": "hc-check sierra-improves", "sierra-narrow": "hc-check sierra-narrow",
            "sierra-share": "hc-check sierra-share", "sierra-traces": "hc-check sierra-traces"}


def stages(args, work, old_class, calls):
    """The recorded calls on the program after each rewrite, with the functions that each one changed."""
    bundle = work / "bundle"
    before, rows = read(bundle / "base.sierra.json"), []
    steps = [(s["rule"], s["checker"], bundle / f"{s['rule']}.sierra.json") for s in read(bundle / "manifest.json")["steps"]]
    scenario = work / "profile.json"
    scenario.write_bytes(encoded({"calls": [dict(c, profile=True) for c in calls]}))
    for rule, checker, path in steps:
        if not path.exists():
            path = bundle / "program.sierra.json"
        stage = work / "stages" / rule
        stage.mkdir(parents=True)
        new, stock, data = stage / "class.json", stage / "casm.json", stage / "data"
        call(args.oracle, "class-repack", old_class, path, "-o", new, "--pass-gas", "--compute")
        call(args.oracle, "class-casm", new, "-o", stock)
        call(args.oracle, "class-inputs", new, "-o", data)
        ran = json.loads(call(args.runner, "contract", data / "input.sierra.json", "--class", new, "--stock", stock,
                              "--entry-costs", data / "input.entries.json", "--scenario", scenario))["calls"]
        after = read(path)
        starts = sorted(f["entry_point"] for f in after["funcs"]) + [len(after["statements"])]
        end = dict(zip(starts, starts[1:]))
        changed = rewritten(before, after)
        swaps = [r for r in ran if r["name"] == "swap" and r["status"] == "success"]
        visited = {int(i) for r in swaps for i in r["statement_visits"]}
        rows.append({"rule": rule, "checker": CHECKERS[checker], "changed": len(changed),
                     "run_by_swaps": sum(any(i in visited for i in range(e, end[e])) for e in changed),
                     "gas": sum(r["gas_consumed"] for r in swaps)})
        before = after
    return rows


def measure(args):
    args.fixtures = select(args, argparse.ArgumentParser())
    index = replay.load()
    module, calls = args.fixtures["ekubo"]
    *_, old = resolve(args, module, index)
    work, kept = args.work, args.work / "kept"
    work.mkdir(parents=True)
    row = execute(args, "ekubo", index, work)
    new = work / "new.contract_class.json"
    env = dict(os.environ, HC_CHECK=str(args.checker.resolve()), HC_ORACLE=str(args.oracle.resolve()))
    report = json.loads(call(args.rust, "certify", new, "--original", old, "--json", "--timeout", "3600",
                             "--require", CLAIM, "-o", kept, env=env))
    require(CLAIM in report["claims"], "the claim was not reached")
    unit, = report["units"]
    proved, = [p for p in unit["proved"] if p["claim"] == CLAIM]
    names = [c.get("case") or "ekubo-in0" for c in row["calls"]]
    swaps = [{"case": name, "gas": c["gas_consumed"], "steps": c["steps"], "effects_sha256": c["effects_sha256"]}
             for name, c in zip(names, row["calls"]) if c["name"] == "swap" and c["status"] == "success"]
    gas = [c["gas_consumed"] for c in row["calls"]]
    return {"format": FORMAT, "cairo": replay.TARGET, "class_sha256": [digest(old), digest(new)],
            "class_id": row["class_id"], "claim": CLAIM, "strength": proved["strength"], "premises": proved["premises"],
            "rewrites": row["report"]["rewrites"], "swaps": swaps,
            "calls": {"number": len(gas), "gas": [sum(x) for x in zip(*gas)], "dearer": sum(b > a for a, b in gas)},
            "stages": stages(args, work, old, calls)}


def percent(old, new):
    return f"{100 * (old - new) / old:.1f}%"


def table(record):
    out = ["| Swap | Gas before | Gas after | Saved | Steps before | Steps after |", "| --- |" + " ---: |" * 5]
    rows = [(s["case"], s["gas"], s["steps"]) for s in record["swaps"]]
    total = [[sum(x) for x in zip(*(r[k] for r in rows))] for k in (1, 2)]
    for name, gas, steps in [*rows, ("**all**", *total)]:
        out.append(f"| {name} | {gas[0]:,} | {gas[1]:,} | {percent(*gas)} | {steps[0]:,} | {steps[1]:,} |")
    out += ["", "| Rewrite | Accepted by | Functions changed | Of these run by the swaps | Gas of the swaps after it |",
            "| --- | --- |" + " ---: |" * 3, f"| none | | | | {total[0][0]:,} |"]
    out += [f"| `{s['rule']}` | `{s['checker']}` | {s['changed']} | {s['run_by_swaps']} | {s['gas']:,} |"
            for s in record["stages"]]
    return "\n".join(out)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--ekubo", type=Path, help="folder with ekubo_Core.contract_class.json")
    parser.add_argument("--decoded", type=Path, help="folder with its Sierra, prices and CASM")
    parser.add_argument("--ecosystem", type=Path, default=ROOT)
    parser.add_argument("--runner", type=Path, default=ROOT / "build/runners/release/o2-run")
    parser.add_argument("--oracle", type=Path, default=ROOT / "rs/target/release/hc-oracle")
    parser.add_argument("--rust", type=Path, default=ROOT / "rs/target/release/hc")
    parser.add_argument("--checker", type=Path, default=ROOT / "checker/.lake/build/bin/hc-check")
    parser.add_argument("--hs", type=Path, default=os.environ.get("HC_HS", "hc-hs"))
    parser.add_argument("--work", type=Path, help="a fresh folder")
    parser.add_argument("--write", action="store_true", help=f"write {RECORD.name}")
    parser.add_argument("--table", action="store_true", help="print the tables of the record")
    args = parser.parse_args()
    if args.table:
        print(table(json.loads(RECORD.read_text())))
        return
    if not args.work or args.work.exists():
        parser.error("--work needs a fresh folder")
    args.suite, args.only = "contracts", ["ekubo"]
    args.known_calls = args.explore = args.allow_dearer = args.compact_arithmetic = False
    args.rules = args.pattern = None
    record = measure(args)
    print(table(record))
    print("classes (SHA-256)", *record["class_sha256"])
    print(f"{record['claim']}: {record['strength']}, under", ", ".join(record["premises"]))
    if args.write:
        RECORD.write_text(json.dumps(record, indent=2, sort_keys=True) + "\n")


if __name__ == "__main__":
    main()
