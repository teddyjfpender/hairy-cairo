"""Unfold the entry points of the measured classes, and run their recorded calls with both classes.

    python3 -I bench/contracts/unfolded.py --ekubo .. --decoded .. --ecosystem .. --opt HC_OPT --save DIR --out FILE

`tools/unfold_class.py` makes each new class and keeps the entry points that the checker accepts. Here `hc optimize` does not run.
Each call has to give the same results, requests and effects, and none may cost more. `--save` keeps the new
classes in the form that `spending.py --saved` reads.
"""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import shutil
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from reprice import ROOT, encoded, pair, read, replay, require, resolve, run, select  # noqa: E402
from unfold_class import unfold  # noqa: E402

FORMAT = "hc-bench/unfolded/v1"
KEPT = ("name", "status", "gas_consumed", "steps", "effects_sha256")


def measure(args, calls, files, work):
    src, entries, stock, path = files
    report = unfold(args.oracle, args.checker, args.opt, path, work)
    scenario, new = work / "scenario.json", work / "new"
    scenario.write_bytes(encoded({"calls": calls, "include_effects": True}))
    old_run = run(args, scenario, src, entries, stock, path)
    new_run = run(args, scenario, new / "input.sierra.json", new / "input.entries.json",
                  work / "new.compiled_contract_class.json", work / "new.contract_class.json")
    rows = [pair(*r) for r in zip(calls, old_run["calls"], new_run["calls"], strict=True)]
    for r in rows:
        require(r["gas_consumed"][1] <= r["gas_consumed"][0], f"{r['name']} costs more")
    classes = [read(p) for p in (path, work / "new.contract_class.json")]
    return {"class_id": [replay.identity(c) for c in classes], "words": [old_run["stock_words"], report["words"]],
            "sierra_felts": [len(c["sierra_program"]) for c in classes], "unfolded": report["unfolded"],
            "kept": report["kept"], "calls": [{k: r[k] for k in KEPT} for r in rows]}


def table(record):
    out = ["| Class | Entry points unfolded | Calls | Gas before | Gas after | Saved | Sierra felts | CASM words |",
           "| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |"]
    for name, row in sorted(record["contracts"].items()):
        old, new = (sum(c["gas_consumed"][i] for c in row["calls"]) for i in (0, 1))
        done, left = len(row["unfolded"]), len(row["kept"])
        out.append(f"| {name} | {done} of {done + left} | {len(row['calls'])} | {old:,} | {new:,} | "
                   f"{100 * (old - new) / old:.2f}% | {row['sierra_felts'][0]:,} to {row['sierra_felts'][1]:,} | "
                   f"{row['words'][0]:,} to {row['words'][1]:,} |")
    return "\n".join(out)


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--ekubo", type=Path)
    parser.add_argument("--decoded", type=Path)
    parser.add_argument("--ecosystem", type=Path, required=True)
    parser.add_argument("--runner", type=Path, default=ROOT / "build/runners/release/o2-run")
    parser.add_argument("--oracle", type=Path, default=ROOT / "rs/target/release/hc-oracle")
    parser.add_argument("--checker", type=Path, default=ROOT / "checker/.lake/build/bin/hc-check")
    parser.add_argument("--opt", type=Path, default=os.environ.get("HC_OPT"))
    parser.add_argument("--suite", choices=["contracts", "clob"], default="contracts")
    parser.add_argument("--only", action="append")
    parser.add_argument("--save", type=Path, help="keep the new classes here")
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    if not args.opt:
        parser.error("give --opt or HC_OPT")
    index, rows = replay.load(), {}
    for name, (module, calls) in select(args, parser).items():
        with tempfile.TemporaryDirectory(prefix="hc-unfolded-") as tmp:
            work = Path(tmp)
            rows[name] = measure(args, calls, resolve(args, module, index), work)
            if args.save:
                to = args.save / name
                to.mkdir(parents=True)
                shutil.copyfile(work / "new.contract_class.json", to / "new.contract_class.json")
                for part in ("sierra", "entries"):
                    shutil.copyfile(work / f"new/input.{part}.json", to / f"program.{part}.json")
        record = {"format": FORMAT, "cairo": replay.TARGET, "contracts": rows}
        args.out.write_text(json.dumps(record, indent=1, sort_keys=True) + "\n")
        print(table({"contracts": {name: rows[name]}}).splitlines()[-1], flush=True)


if __name__ == "__main__":
    main()
