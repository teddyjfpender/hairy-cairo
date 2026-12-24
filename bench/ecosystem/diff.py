"""Run `hc diff` on all pairs of builds in this set, and count its answers.

Usage: python3 -I bench/ecosystem/diff.py HC ARTIFACTS [-o FILE] [--jobs N] [--prove]

ARTIFACTS has ID/input.contract_class.json for the ids in outputs.jsonl (see README.md). A pair is one
module of one project in two builds: with the older compiler and with Cairo 2.22.0, or with the dev and
the release profile of Cairo 2.22.0. Each pair runs in both directions, and both have to give the same
answer. The size of the machine code is left out, so the command runs without the official compiler.

With --prove, `hc same` tries to prove the entry points that are equal, or equal after renaming, in classes
that are not the same. HC_ORACLE and HC_CHECK name its programs. This takes longer.
"""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
TARGET = "2.22.0"
WORDS = {"equal": 0, "renamed": 0, "changed": 1, "unknown": 3}
OPPOSITE = {"added": "removed", "removed": "added"}


def pairs():
    """The kind, the module and the two ids of each pair, in a fixed order."""
    builds = defaultdict(list)
    for line in (HERE / "outputs.jsonl").read_text().splitlines():
        row = json.loads(line)
        builds[row["project"], row["module"]].append(row)
    out = []
    for (project, module), rows in sorted(builds.items()):
        def ids(new, profile):
            return sorted({(row["compiler"], row["id"]) for row in rows
                           if (row["compiler"] == TARGET) == new and row["profile"] == profile})
        old, dev, release = ids(False, "dev"), ids(True, "dev"), ids(True, "release")
        if len(old) == 1 and dev:
            out.append((f"{old[0][0]} to {TARGET}", f"{project} {module}", old[0][1], dev[0][1]))
        if dev and release:
            out.append(("dev to release", f"{project} {module}", dev[0][1], release[0][1]))
    return out


def answer(hc, old, new):
    env = {**os.environ, "HC_ORACLE": "/nowhere/hc-oracle"}
    done = subprocess.run([hc, "diff", old, new, "--json"], capture_output=True, text=True, env=env, check=False)
    if done.returncode not in (0, 1, 3):
        raise ValueError(f"exit code {done.returncode} for {old} and {new}: {done.stdout[-500:]}{done.stderr[-500:]}")
    report = json.loads(done.stdout)
    if done.returncode != WORDS[report["result"]]:
        raise ValueError(f"exit code {done.returncode} for the result {report['result']}")
    return report


def prove(hc, old, new, rows):
    """What `hc same` says about entry points that `hc diff` calls equal or renamed. It runs no search."""
    count = Counter()
    wanted = {row["selector"]: row["result"] for row in rows if row["result"] in ("equal", "renamed")}
    if not wanted:
        return count
    options = [part for selector in wanted for part in ("--entry", selector)]
    done = subprocess.run([hc, "same", old, new, "--json", "--no-search", "--jobs", "1", *options],
                          capture_output=True, text=True, check=False)
    if done.returncode not in (0, 1, 3):
        raise ValueError(f"exit code {done.returncode} of hc same for {old} and {new}: {done.stdout[-500:]}{done.stderr[-500:]}")
    for row in json.loads(done.stdout)["classes"][0]["entry_points"]:
        count[f"{wanted[row['selector']]}, and hc same says {row['result']}"] += 1
    return count


def compare(hc, artifacts, pair, proofs):
    kind, name, *ids = pair
    old, new = (str(artifacts / i / "input.contract_class.json") for i in ids)
    report, back = answer(hc, old, new), answer(hc, new, old)
    rows, others = (
        {(row["kind"], row["selector"]): row["result"] for row in r["classes"][0]["entry_points"]} for r in (report, back))
    if {key: OPPOSITE.get(word, word) for key, word in others.items()} != rows:
        raise ValueError(f"{name}: the answer depends on the direction")
    whole = report["classes"][0]
    count = Counter({f"entry points {word}": n for word, n in report["counts"].items()})
    count["classes"] = 1
    count[f"classes {report['result']}"] = 1
    count[f"ABI {whole['abi']['result']}"] = 1
    count.update(f"cause {row['cause']}" for row in whole["causes"])
    count.update(f"ABI change {row['effect']}" for row in whole["abi"].get("changes", []))
    if proofs and not whole["identical"]:
        count.update(prove(hc, old, new, whole["entry_points"]))
    return kind, count


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("hc", type=Path)
    parser.add_argument("artifacts", type=Path)
    parser.add_argument("-o", "--output", type=Path)
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--prove", action="store_true")
    args = parser.parse_args()
    hc = str(args.hc.resolve())
    todo = pairs()
    here = [pair for pair in todo if all((args.artifacts / i / "input.contract_class.json").is_file() for i in pair[2:])]
    total = defaultdict(Counter)
    with ThreadPoolExecutor(args.jobs) as pool:
        for kind, count in pool.map(lambda pair: compare(hc, args.artifacts, pair, args.prove), here):
            total[kind].update(count)
    result = {"format": "hc-ecosystem-diff/v1", "pairs": len(here), "without_files": len(todo) - len(here),
              "groups": {kind: {key: n for key, n in sorted(count.items()) if n} for kind, count in sorted(total.items())}}
    text = json.dumps(result, indent=1) + "\n"
    if args.output:
        args.output.write_text(text)
    sys.stdout.write(text)


if __name__ == "__main__":
    main()
