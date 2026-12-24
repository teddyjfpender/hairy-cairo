"""Write a folder for `hc rule` with the programs of the recorded calls.

Each program gets its Sierra, the prices of its entry points and `visits.json`: how often the
recorded calls run each statement, by the trace of the pinned compiler's code.
"""
from __future__ import annotations

import argparse
from collections import Counter
import json
from pathlib import Path
import shutil
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from run import ROOT, call, replay, require, resolve, select  # noqa: E402


def visits(args, scenario, calls, src, entries, stock, path):
    scenario.write_text(json.dumps({"calls": [dict(c, profile=True) for c in calls]}) + "\n")
    out = json.loads(call(args.runner, "contract", src, "--class", path, "--stock", stock,
                          "--entry-costs", entries, "--scenario", scenario))
    total = Counter()
    for step, row in zip(calls, out["calls"], strict=True):
        require(row["status"] == step.get("status", "success"), f"{step['name']}: different outcome")
        total.update({int(i): n for i, n in row["statement_visits"].items()})
    return {"calls": len(calls), "visits": {str(i): total[i] for i in sorted(total)}}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ekubo", type=Path)
    parser.add_argument("--decoded", type=Path)
    parser.add_argument("--ecosystem", type=Path, required=True)
    parser.add_argument("--runner", type=Path, default=ROOT / "build/runners/release/o2-run")
    parser.add_argument("--suite", choices=["contracts", "clob"], action="append")
    parser.add_argument("--only", action="append")
    parser.add_argument("--out", type=Path, required=True, help="a fresh folder")
    args = parser.parse_args()
    args.out.mkdir(parents=True)
    index = replay.load()
    for suite in args.suite or ["contracts", "clob"]:
        args.suite = suite
        for name, (module, calls) in select(args, parser).items():
            src, entries, stock, path = resolve(args, module, index)
            folder = args.out / name
            folder.mkdir()
            shutil.copyfile(src, folder / "input.sierra.json")
            shutil.copyfile(entries, folder / "input.entries.json")
            with tempfile.TemporaryDirectory(prefix="hc-visits-") as tmp:
                rows = visits(args, Path(tmp) / "scenario.json", calls, src, entries, stock, path)
            (folder / "visits.json").write_text(json.dumps(rows, separators=(",", ":")) + "\n")
            print(name, rows["calls"], "calls,", sum(rows["visits"].values()), "statements", flush=True)


if __name__ == "__main__":
    main()
