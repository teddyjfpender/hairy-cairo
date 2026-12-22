#!/usr/bin/env python3
"""Which corpus programs have the sound half of exact contents?

Every corpus program is compiled by the Rust and by the Haskell backend, with
prices from the pinned compiler. `check_exact_contents.lean` then runs
`soundContents` (checker/HairyCairoChecker/Target/ContentsCheck.lean) on the
entry. An acceptance is a proof about every accepted run of that CASM, for the
declared inputs within the stated limits. The computed result must also equal
the one that the pinned runner reported, and five changes must be refused.

This is information only. It is the sound half alone, no gate reads it, and it
does not change any count. The expected table is
tools/exact_contents.json, and `--write` replaces it.

Usage: python3 -I tools/check_exact_contents.py --oracle <hc-oracle> --hc <hc> --hs <hc-hs>
         --corpus <directory> [--only NAME ...] [--write] [--verbose]
"""

from __future__ import annotations

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
TABLE = ROOT / "tools" / "exact_contents.json"
RELEASE = "2.22.0"
BUDGET = 1 << 40
ROUTES = ("rust", "haskell")


def run(*command, cwd=ROOT):
    result = subprocess.run([str(part) for part in command], cwd=cwd, capture_output=True, text=True)
    if result.returncode:
        raise SystemExit(f"{' '.join(map(str, command))[:400]}\n{result.stdout[-2000:]}{result.stderr[-2000:]}")
    return result.stdout


def artifacts(options, name, work):
    """The arguments of check_exact_contents.lean for one program on both routes."""
    source = options.corpus / name
    sierra, costs = source / "program.sierra.json", work / f"{name}.costs.json"
    run(options.oracle, "gas-costs", sierra, "-o", costs)
    recorded = json.loads((source / "run.json").read_bytes())
    program = json.loads(sierra.read_bytes())
    gas = {t["id"]["id"] for t in program["type_declarations"] if t["long_id"]["generic_id"] == "GasBuiltin"}
    entry = next(f for f in program["funcs"] if f["id"]["debug_name"] == recorded["entry"])
    if gas & {t["id"] for t in entry["signature"]["param_types"]}:
        # The same run, with the gas counter that the entry received after its charge.
        metered = json.loads(run(options.oracle, "run", sierra, "--entry", recorded["entry"], "--available-gas", BUDGET))
        if any(metered[key] != recorded[key] for key in ("entry", "status", "values")):
            raise SystemExit(f"{name}: the metered run differs from the recorded one")
        recorded = metered
    observed = work / f"{name}.run.json"
    observed.write_text(json.dumps(recorded))
    files = []
    for route, tool in (("rust", [options.hc, "compile"]), ("haskell", [options.hs, "compile-sierra"])):
        casm, cert, meta = (work / f"{name}.{route}.{part}.json" for part in ("casm", "cert", "meta"))
        run(*tool, sierra, "-o", casm, "--cert-v1", cert, "--claims", "registry", "--gas-meta", meta,
            "--target-cairo", RELEASE)
        files += [f"{name}/{route}", sierra, casm, cert, costs, observed]
    return files


def report(rows):
    """Print the counts, and what blocks the other programs, most common first."""
    for route in ROUTES:
        mine = {name.split("/")[0]: row for name, row in rows.items() if name.endswith("/" + route)}
        sound = [name for name, row in mine.items() if row["sound"]]
        typed = [name for name, row in mine.items() if not row["rules"]]
        print(f"{route}: exact-contents/sound-only on {len(sound)} of {len(mine)} programs "
              f"(a rule for every operation: {len(typed)}, in the class: {sum(r['class'] is None for r in mine.values())})")
        used = {x for row in mine.values() if row["sound"] for x in row["uses"]}
        every = {x for row in mine.values() for x in row["uses"]}
        print(f"  their entries use {len(used)} of the {len(every)} libfuncs that corpus entries reach")
        for kind, reasons in (("outside the class", [r["class"] for r in mine.values() if r["class"]]),
                              ("first operation without a rule on some path", [x for r in mine.values() for x in r["rules"]])):
            print(f"  {kind}: " + ", ".join(f"{x} {n}" for x, n in Counter(reasons).most_common()))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("oracle", "hc", "hs", "corpus"):
        parser.add_argument("--" + name, type=lambda text: Path(text).resolve(), required=True)
    parser.add_argument("--only", nargs="+", default=[])
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--verbose", action="store_true")
    options = parser.parse_args()
    if RELEASE not in run(options.oracle, "version"):
        raise SystemExit(f"the reference compiler is not {RELEASE}")
    names = options.only or sorted(path.parent.name for path in options.corpus.glob("*/run.json"))
    with tempfile.TemporaryDirectory() as scratch, ThreadPoolExecutor(2) as pool:
        inputs = list(pool.map(lambda name: artifacts(options, name, Path(scratch)), names))
        halves = [[x for part in inputs[k::2] for x in part] for k in range(2)]
        out = pool.map(lambda files: run("lake", "env", "lean", "-DwarningAsError=true", "--run",
                                         "../tools/check_exact_contents.lean", *files, cwd=ROOT / "checker"),
                       [half for half in halves if half])
        rows = {row.pop("name"): row for text in out for row in map(json.loads, text.splitlines())}
    broken = {name: row for name, row in rows.items() if "error" in row or row["controls"]
              or row["sound"] and row["values"] != "agree"}
    if broken or len(rows) != 2 * len(names):
        raise SystemExit(f"failed, accepted a control, or computed another result than the runner: {json.dumps(broken, indent=1)}")
    report(rows)
    if options.verbose:
        print(json.dumps(sorted({x for row in rows.values() if row["sound"] for x in row["uses"]})))
    found = {name: {key: row[key] for key in ("class", "rules", "sound")} for name, row in sorted(rows.items())}
    if options.write:
        body = ",\n".join(f" {json.dumps(name)}: {json.dumps(row)}" for name, row in found.items())
        TABLE.write_text("{\n" + body + "\n}\n")
        return
    wanted = json.loads(TABLE.read_text())
    differ = {name: (wanted.get(name), row) for name, row in found.items() if wanted.get(name) != row}
    if differ or not options.only and found.keys() != wanted.keys():
        raise SystemExit(f"the table changed (expected, found): {json.dumps(differ, indent=1)}")


if __name__ == "__main__":
    main()
