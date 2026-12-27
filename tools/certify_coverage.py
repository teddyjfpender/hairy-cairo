"""Run `hc certify` on the pinned programs and record how far each one gets.

Usage: python3 -I tools/certify_coverage.py HC_ORACLE HC HC_HS HC_CHECK [--write]

The inputs are the programs of the corpus, with and without a gas counter, the pinned Starknet
example classes, and small programs in conformance/official in the style of a tutorial. The
corpus with a gas counter and these programs also go through the official front end. Each class runs twice: by itself,
and with a request for the claim about calls that end. `--write` replaces
conformance/certify-coverage.json. Without it, any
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
OFFICIAL = REPO / "conformance/official"
FORMAT = "hc-certify-coverage/v6"
GROUPS = ("with-gas", "without-gas", "classes", "official-front-end", "official-small")
CODES = {"certified": 0, "not-certified": 1}
# What a run with the official front end can claim.
BACK = {"sierra-to-casm", "typed", "typed-family", "safe-typing"}
# The claim about calls that end, which `hc certify` checks only on request.
LISTED = "finished-calls-listed"
KINDS = ("complete", "typed", "outcomes", "semantic", "safe")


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
    source = {p["strength"] for p in unit["proved"] if p["claim"].startswith("source-to-casm")
              and p["claim"] != "source-to-casm-honest"}
    if source:
        row["source"] = sorted(source)
    if unit["refusal"]:
        row["compiler"] = unit["refusal"]["reason"]
    return row


def contract(hc: str, env: dict[str, str], path: Path) -> dict:
    """The row of a class as `hc certify` gives it by itself, and next to it what it says on request about calls that end."""
    row = certify(hc, env, path)
    command = [hc, "certify", str(path), "--json", "--require", LISTED]
    done = subprocess.run(command, env=env, capture_output=True, text=True)
    report = json.loads(done.stdout)
    if CODES.get(report["result"]) != done.returncode:
        raise ValueError(f"{path} --require {LISTED}: exit code {done.returncode}: {report['reasons']}")
    [unit] = report["units"]
    [check] = [c for c in unit["checks"] if c["id"] == "finished-calls"]
    if set(report["claims"]) != set(row["claims"]) | set(check["claims"]) or (LISTED in check["claims"]) != (done.returncode == 0):
        raise ValueError(f"{path}: the request changes other claims: {report['claims']}")
    row["on_request"] = {"claims": check["claims"]}
    # Which entry points are covered in calls that end, and why the others are not.
    row["entry_points"] = {f"{e['kind']} {e['name']}": "accepted" if e["finished_calls"] else e["reason"]
                           for e in unit["entry_points"]}
    if len(row["entry_points"]) != len(unit["entry_points"]) or any(v is None for v in row["entry_points"].values()):
        raise ValueError(f"{path}: an entry point without a name or a verdict of its own")
    return row


def official(hc: str, env: dict[str, str], path: Path, *flags: str) -> dict:
    """One row from the official front end. It has no claim about the source."""
    row = certify(hc, env, path, "--frontend", "upstream", *flags)
    if not set(row["claims"]) <= BACK or not set(row["refused"]) <= {f"sierra-casm-{x}" for x in KINDS}:
        raise ValueError(f"{path}: more than Sierra to CASM: {row}")
    return row


def small(hc: str, env: dict[str, str], path: Path) -> dict:
    """The same with the refusal of our front end, if there is one. Then `hc` must offer the official one."""
    done = subprocess.run([hc, "certify", str(path), "--json"], env=env, capture_output=True, text=True)
    report = json.loads(done.stdout)
    if done.returncode == 0:
        return official(hc, env, path) | {"native": None}
    if done.returncode != 1 or not (report["suggestion"] or {}).get("command", "").endswith(" --frontend upstream"):
        raise ValueError(f"{path}: hc does not offer the official front end: {report['reasons']}")
    return official(hc, env, path) | {"native": report["units"][0]["refusal"]["reason"]}


def measure(args) -> dict:
    from check_class_binding import fixture_root

    env = {k: v for k, v in os.environ.items() if not k.startswith("HC_") or k == "HC_CORELIB"}
    env |= {"HC_HS": args.hs, "HC_CHECK": args.checker, "HC_ORACLE": args.oracle}
    pins = json.loads((REPO / "docs/spec/class-binding-fixtures.json").read_text())[UPSTREAM_VERSION]
    root = fixture_root(UPSTREAM_VERSION)
    jobs = {}
    for path in sorted(CORPUS.glob("*/program.cairo")):
        jobs["with-gas", path.parent.name] = (certify, path)
        jobs["without-gas", path.parent.name] = (certify, path, "--no-gas")
        jobs["official-front-end", path.parent.name] = (official, path)
    for path in sorted(OFFICIAL.glob("*.cairo")):
        jobs["official-small", path.stem] = (small, path)
    for name, pin in sorted(pins.items()):
        path = root / f"{name}.contract_class.json"
        if sha256_file(path) != pin["original_sha256"]:
            raise ValueError(f"{path} is not the pinned class")
        jobs["classes", name] = (contract, path)
    with ThreadPoolExecutor(max_workers=max(1, int(os.environ.get("HC_CHECK_JOBS", "2")))) as pool:
        rows = dict(zip(jobs, pool.map(lambda job: job[0](args.hc, env, *job[1:]), jobs.values())))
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
    changed = [f"{group}/{name}" for group in GROUPS
               for name in sorted(set(record[group]) | set(known.get(group, {})))
               if record[group].get(name) != known.get(group, {}).get(name)]
    if changed or record.keys() != known.keys():
        print(f"error: {RECORD.relative_to(REPO)} is out of date for {len(changed)} rows: {', '.join(changed[:8])}\n"
              "Run this tool with --write, then tools/test_docs.py --write, and review both changes.", file=sys.stderr)
        return 1
    print(f"hc certify: {sum(len(record[g]) for g in GROUPS)} runs match the record")
    return 0


if __name__ == "__main__":
    sys.exit(main())
