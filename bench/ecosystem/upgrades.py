"""Run `hc upgrade-check` on neighbouring versions of a public repository, and count its answers.

Usage: python3 -I bench/ecosystem/upgrades.py HC REPOSITORY WORK [--since DATE] [--limit N]
       [--trust-plugin NAME] [-o FILE]

REPOSITORY is a local clone. A pair is a commit that touches a line with a storage type, and its parent. Each version is
unpacked into WORK, and removed after its run. The Scarb.toml nearest to the root counts. HC_SCARB and HC_ORACLE name the
programs. `scarb fetch` needs the network, and nothing else does.

A commit is not an upgrade that somebody deployed. The survey shows how often the command has an answer for real source,
and which findings it has. It does not show that an answer is right.
"""
from __future__ import annotations

import argparse
from collections import Counter
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

STORED = r"(Map<|Map::<|Vec<|#\[substorage|#\[storage|starknet::Store|StorePacking)"


def git(repository, *args):
    return subprocess.run(["git", "-C", repository, *args], capture_output=True, text=True, check=True).stdout


def commits(repository, since, limit):
    """Commits with a parent, spread evenly over the time if there are too many."""
    log = git(repository, "log", "--no-merges", "--format=%H %P", "-G", STORED, f"--since={since}", "--", "*.cairo")
    found = [words for words in map(str.split, log.splitlines()) if len(words) == 2]
    step = max(1, -(-len(found) // limit))
    return found[::step]


def unpack(repository, commit, target):
    target.mkdir(parents=True)
    data = subprocess.run(["git", "-C", repository, "archive", commit], capture_output=True, check=True).stdout
    subprocess.run(["tar", "x", "-C", target], input=data, check=True)
    manifests = sorted(target.rglob("Scarb.toml"), key=lambda path: (len(path.parts), path))
    if not manifests:
        return None
    root = manifests[0].parent
    subprocess.run([os.environ["HC_SCARB"], "fetch"], cwd=root, capture_output=True, check=False, timeout=600,
                   env={k: v for k, v in os.environ.items() if k != "SCARB_OFFLINE"})
    return root


def compare(hc, repository, work, new, old, options):
    roots = [unpack(repository, commit, work / commit[:12]) for commit in (old, new)]
    try:
        if None in roots:
            return {"commit": new, "result": "no project"}
        done = subprocess.run([hc, "upgrade-check", *roots, "--json", *options], capture_output=True, text=True, check=False)
        report = json.loads(done.stdout)
        if done.returncode not in (0, 1, 3):
            return {"commit": new, "result": "error", "reason": report["reason"].replace(str(work), "")[:400]}
        rows = []
        for row in report["contracts"]:
            sources = [f["text"].split(". ")[0] for f in row["findings"] if f["kind"] == "source"]
            findings = [[f["kind"], f["name"], f["result"]] for f in row["findings"] if f["kind"] != "source"]
            rows.append({"name": row["name"], "result": row["result"], "variables": len(row["variables"]),
                         "counts": {k: n for k, n in (row.get("counts") or {}).items() if n}, "sources": sources[:1],
                         "findings": findings})
        return {"commit": new, "result": report["result"], "contracts": rows}
    finally:
        for commit in (old, new):
            shutil.rmtree(work / commit[:12], ignore_errors=True)


def summary(rows):
    count = Counter(pairs=len(rows))
    for row in rows:
        count[f"pairs {row['result']}"] += 1
        for contract in row.get("contracts", []):
            count["contracts"] += 1
            if contract["sources"]:
                kind = "with an answer for the variables only" if contract["variables"] else "without an answer"
                count[f"contracts {kind}"] += 1
            else:
                count[f"contracts {contract['result']}"] += 1
            count.update({f"variables {word}": n for word, n in contract["counts"].items()})
            count.update(f"findings {kind} {result}" for kind, _, result in contract["findings"])
    return dict(sorted(count.items()))


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("hc", type=Path)
    parser.add_argument("repository", type=Path)
    parser.add_argument("work", type=Path)
    parser.add_argument("--since", default="2023-01-01")
    parser.add_argument("--limit", type=int, default=20)
    parser.add_argument("--trust-plugin", action="append", default=[])
    parser.add_argument("-o", "--output", type=Path)
    args = parser.parse_args()
    rows = []
    options = [part for name in args.trust_plugin for part in ("--trust-plugin", name)]
    for new, old in commits(args.repository, args.since, args.limit):
        row = compare(str(args.hc.resolve()), args.repository, args.work.resolve(), new, old, options)
        rows.append(row)
        print(new[:10], row["result"], row.get("reason", ""), file=sys.stderr, flush=True)
    result = {"format": "hc-ecosystem-upgrades/v1", "head": git(args.repository, "rev-parse", "HEAD").strip(),
              "since": args.since, "trusted_plugins": args.trust_plugin, "totals": summary(rows), "pairs": rows}
    text = json.dumps(result, indent=1) + "\n"
    if args.output:
        args.output.write_text(text)
    else:
        sys.stdout.write(text)


if __name__ == "__main__":
    main()
