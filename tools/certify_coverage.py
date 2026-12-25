"""Run `hc certify` on the pinned programs and record how far each one gets.

Usage: python3 -I tools/certify_coverage.py HC_ORACLE HC HC_HS HC_CHECK [--write]

The inputs are the programs of the corpus, with and without a gas counter, and the pinned Starknet
example classes. `--write` replaces conformance/certify-coverage.json. Without it, any
difference from that file is an error, so the coverage table in the README, which
tools/test_docs.py makes from the file, cannot be out of date.
"""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import REPO, UPSTREAM_VERSION, sha256_file  # noqa: E402

RECORD = REPO / "conformance/certify-coverage.json"
CORPUS = REPO / "conformance/corpus"
FORMAT = "hc-certify-coverage/v4"
CODES = {"certified": 0, "not-certified": 1}


def certify(hc: str, env: dict[str, str], path: Path, *flags: str) -> dict:
    """One row: the result, the claims, and each refusal in the words of the report."""
    done = subprocess.run([hc, "certify", str(path), "--json", *flags], env=env, capture_output=True, text=True)
    report = json.loads(done.stdout)
    if CODES.get(report["result"]) != done.returncode or len(report["units"]) != 1:
        raise ValueError(f"{path} {' '.join(flags)}: exit code {done.returncode}: {report['reasons']}")
    unit = report["units"][0]
    row = {"claims": report["claims"], "result": report["result"],
           "refused": {c["id"]: c["reason"] for c in unit["checks"] if c["status"] == "refused"}}
    # The strength says if the checker read the source or only knows this one file, and what it compares.
    source = {p["strength"] for p in unit["proved"] if p["claim"].startswith("source-to-casm")}
    if source:
        row["source"] = sorted(source)
    if unit["refusal"]:
        row["compiler"] = unit["refusal"]["reason"]
    if unit["entry_points"]:
        # Which entry points are covered in whole calls, and why the others are not.
        row["entry_points"] = {f"{e['kind']} {e['name']}": "accepted" if e["accepted"] else e["reason"]
                               for e in unit["entry_points"]}
        if len(row["entry_points"]) != len(unit["entry_points"]) or any(v is None for v in row["entry_points"].values()):
            raise ValueError(f"{path}: an entry point without a name or a verdict of its own")
    return row


def measure(args) -> dict:
    from check_class_binding import fixture_root

    env = {k: v for k, v in os.environ.items() if not k.startswith("HC_") or k == "HC_CORELIB"}
    env |= {"HC_HS": args.hs, "HC_CHECK": args.checker, "HC_ORACLE": args.oracle}
    pins = json.loads((REPO / "docs/spec/class-binding-fixtures.json").read_text())[UPSTREAM_VERSION]
    root = fixture_root(UPSTREAM_VERSION)
    jobs = {}
    for path in sorted(CORPUS.glob("*/program.cairo")):
        jobs["with-gas", path.parent.name] = (path,)
        jobs["without-gas", path.parent.name] = (path, "--no-gas")
    for name, pin in sorted(pins.items()):
        path = root / f"{name}.contract_class.json"
        if sha256_file(path) != pin["original_sha256"]:
            raise ValueError(f"{path} is not the pinned class")
        jobs["classes", name] = (path,)
    with ThreadPoolExecutor(max_workers=max(1, int(os.environ.get("HC_CHECK_JOBS", "2")))) as pool:
        rows = dict(zip(jobs, pool.map(lambda job: certify(args.hc, env, *job), jobs.values())))
    record = {"cairo": UPSTREAM_VERSION, "format": FORMAT}
    for (group, name), row in rows.items():
        record.setdefault(group, {})[name] = row
    return record


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    for name in ("oracle", "hc", "hs", "checker"):
        parser.add_argument(name, type=lambda text: str(Path(text).resolve()))
    parser.add_argument("--write", action="store_true", help="replace the committed record")
    args = parser.parse_args()
    record = measure(args)
    if args.write:
        RECORD.write_text(json.dumps(record, indent=1, sort_keys=True) + "\n")
    known = json.loads(RECORD.read_text())
    changed = [f"{group}/{name}" for group in ("with-gas", "without-gas", "classes")
               for name in sorted(set(record[group]) | set(known[group]))
               if record[group].get(name) != known[group].get(name)]
    if changed or record.keys() != known.keys():
        print(f"error: {RECORD.relative_to(REPO)} is out of date for {len(changed)} rows: {', '.join(changed[:8])}\n"
              "Run this tool with --write, then tools/test_docs.py --write, and review both changes.", file=sys.stderr)
        return 1
    print(f"hc certify: {sum(len(record[g]) for g in ('with-gas', 'without-gas', 'classes'))} runs match the record")
    return 0


if __name__ == "__main__":
    sys.exit(main())
