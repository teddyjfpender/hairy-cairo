"""Greedy, measured search over checked Sierra contract rewrites. See SLH_DSA.md."""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import subprocess


def read(path):
    return json.loads(path.read_bytes())


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def require(condition, message):
    if not condition:
        raise ValueError(message)


def program(path):
    doc = read(path)
    return {k: doc[k] for k in ("sierra_program", "abi", "entry_points_by_type", "contract_class_version")}


def measurements(report, entry, expected):
    require(report["format"] == "hc-gas-diff/v1" and report["result"] == "complete"
            and report["exit_code"] == 0, "incomplete gas diff")
    for key in ("failed_tests", "untraced", "new_calls", "removed_calls", "fuzz_tests"):
        require(report[key] == [], f"unmatched workload: {key}")
    require(report["profiles"]["new"] == report["profiles"]["old"], "profile changed")
    calls = {}
    for group in report["entries"]:
        for call in group["calls"]:
            identity = (group["entry"], call["test"], call["number"])
            require(identity not in calls and call["unknown"] is None, "duplicate or unknown call")
            require(call["failed"] == {"old": False, "new": False}, "unsuccessful call")
            old, new = call["old"], call["new"]
            require(type(old) is int and type(new) is int and 0 <= new <= old
                    and call["change"] == new - old, "invalid gas or regression")
            calls[identity] = old, new
    rows = [calls[k] for k in sorted(calls) if k[0] == entry]
    require(len(rows) == expected and expected > 0, "unexpected target call count")
    baseline = (report["prices"], report["profiles"], {k: v[0] for k, v in calls.items()})
    return baseline, [old for old, _ in rows], [new for _, new in rows]


def rank(gas, size):
    # Equal sample counts. Compare totals exactly, without rounding means.
    return sum(gas), max(gas), size


def run(directory, name, *command):
    with (directory / name).open("w") as log:
        subprocess.run(command, check=True, stdout=log)


def trial(args, rules, directory):
    directory.mkdir()
    bundle = directory / "bundle"
    candidate = directory / "class.json"
    flags = ["--contract", "--rules", ",".join(rules)]
    run(directory, "opt.log", "hc", "optimize", args.original, *flags, "-o", bundle)
    run(directory, "repack.log", "hc-oracle", "class-repack", args.original,
        bundle / "program.sierra.json", "--pass-gas", "--compute", "-o", candidate)
    run(directory, "verify.json", "hc", "verify", bundle, "--against", args.original,
        *flags, "--class", candidate, "--json")
    receipt = read(directory / "verify.json")
    total = sum(map(len, program(args.original)["entry_points_by_type"].values()))
    require(total > 0 and receipt["never_dearer"]["entries"] == list(range(total))
            and not receipt["not_compared"], "missing entry point proof")
    before = digest(candidate)
    require(receipt["class"]["file_sha256"] == before, "class digest mismatch")
    contract = args.entry.split(".")[0]
    run(directory, "gas.log", "hc", "gas", "diff", args.package, "--run",
        "--replace", f"{contract}={candidate}", "--report", directory / "gas.json")
    report = read(directory / "gas.json")
    replacement, = report["replaced"]
    require(replacement["contract"] == contract and Path(replacement["file"]).resolve() == candidate
            and digest(candidate) == before, "replacement changed")
    require(program(args.test_class) == program(args.original), "Foundry baseline differs")
    return measurements(report, args.entry, args.calls), candidate


def search(args):
    require(args.min_saving >= 0 and args.calls > 0, "invalid measurement limits")
    require(len(args.rules) == len(set(args.rules)), "duplicate rule")
    args.out.mkdir()
    original = digest(args.original)
    best = args.original
    rules = []
    baseline = None
    history = []
    for i, rule in enumerate(args.rules):
        proposed = rules + [rule]
        directory = args.out / str(i)
        (context, old, new), candidate = trial(args, proposed, directory)
        require(digest(args.original) == original, "original changed")
        if baseline is None:
            baseline = context
            score = rank(old, len(program(best)["sierra_program"]))
        require(context == baseline, "baseline or price table changed across trials")
        size = len(program(candidate)["sierra_program"])
        candidate_score = rank(new, size)
        accepted = candidate_score < score and (sum(old) - sum(new)) >= args.min_saving * len(old)
        if accepted:
            score, rules, best = candidate_score, proposed, candidate
        history.append(dict(rules=proposed, accepted=accepted, old=old, new=new,
                            sierra_felts=size, sha256=digest(candidate)))
        print(proposed, "mean saving", (sum(old) - sum(new)) / len(old), "accepted", accepted, flush=True)
    summary = dict(original_sha256=original, entry=args.entry, min_saving=args.min_saving,
                   trials=history, selected_rules=rules, selected=str(best), selected_sha256=digest(best))
    (args.out / "selection.json").write_text(json.dumps(summary, indent=2) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("original", "package", "test_class", "out"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    parser.add_argument("--entry", required=True, help="Contract.entry_point")
    parser.add_argument("--calls", required=True, type=int)
    parser.add_argument("--min-saving", type=int, default=1, help="mean gas vs original")
    parser.add_argument("--rules", nargs="+", default=["share", "joins", "inline"])
    search(parser.parse_args())
