"""Append a full revision's completed campaign results without copying sources or calldata."""

import argparse
import json
import subprocess
from pathlib import Path

from campaign_bench import read


def point(row):
    return {
        k: row[k]
        for k in ("total", "weighted", "worst", "words", "bytes", "felts", "entries")
    }


def sample(folder, checked):
    meta = read(folder / "campaign.json")
    r = read(folder / "result.json")
    selected = next(x for x in r["frontier"] if x["sha"] == r["choices"]["fastest"])
    original = r["baseline"]
    if not r["validation_calls"]:
        raise ValueError("missing validation")
    record = {
        key: r[key]
        for key in (
            "training_calls",
            "validation_calls",
            "trials",
            "builds",
            "rejected",
            "seconds",
            "build_seconds",
            "execution_seconds",
            "resumed",
            "first_improvement_seconds",
            "cache_hits",
            "cache_misses",
            "cache_usage",
        )
    }
    record.update(
        source=meta["inputs"]["source"],
        class_name=meta["class_name"],
        version=meta["inputs"]["version"],
        training=meta["training"],
        validation=meta["validation"],
        model=meta["model"],
        withheld=len(r["withheld"]),
        frontier_size=len(r["frontier"]),
        choices=r["choices"],
        baseline={
            "sha": original["sha"],
            "training": point(original),
            "validation": point(r["validation_baseline"]),
        },
        selected={
            "sha": selected["sha"],
            "training": point(selected),
            "validation": point(selected["validation"]),
            "operation": selected["operation"],
            "source_edits": len(selected["edits"]),
            "verified_from": selected.get("verified_from"),
        },
    )
    if checked:
        audit = read(folder / "audit.json")
        if not audit["sierra"] or audit["rebuilt"] != selected["verified_from"]:
            raise ValueError("missing Sierra replay")
        if checked == "kernel":
            binding = audit["lean"]["canonical_classes"]
            if (
                binding["candidate"]["class"] != audit["rebuilt"]
                or binding["original"]["class"] != original["sha"]
            ):
                raise ValueError("canonical artifacts disagree")
        record["audit"] = audit
    return record


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("revision")
    for name in ("kernels", "holdout", "transfer", "output"):
        parser.add_argument("--" + name, type=Path, required=True)
    args = parser.parse_args()
    rev, stamp = (
        subprocess.check_output(
            [
                "git",
                "show",
                "-s",
                "--format=%H %cI",
                "--end-of-options",
                args.revision + "^{commit}",
            ],
            text=True,
        )
        .strip()
        .split()
    )
    data = {"committed_at": stamp, "kernels": {}, "holdout": {}, "transfer": {}}
    names = read(args.kernels / "proofs.json")
    for name in names:
        if name not in ("map", "book"):
            data["kernels"][name] = sample(args.kernels / name, "kernel")
    if not data["kernels"]:
        raise ValueError("no checked kernels")
    for name in ("Linear", "Exponential", "Xyk", "loot", "cache"):
        data["holdout"][name] = sample(args.holdout / name, "class")
    for name in ("teacher", "cold", "informed"):
        data["transfer"][name] = sample(args.transfer / name, None)
    a, b = (data["transfer"][name] for name in ("cold", "informed"))
    if any(
        a[k] != b[k]
        for k in ("model", "source", "training", "validation", "trials", "baseline")
    ):
        raise ValueError("unmatched test arms")
    if (
        len(
            {
                r["model"]["hc"]
                for k in ("kernels", "holdout", "transfer")
                for r in data[k].values()
            }
        )
        != 1
    ):
        raise ValueError("mixed binaries")
    history = read(args.output) if args.output.exists() else {}
    if history.setdefault(rev, data) != data:
        raise ValueError("conflicting snapshot")
    temp = args.output.with_suffix(".tmp")
    temp.write_text(json.dumps(history, indent=2) + "\n")
    temp.replace(args.output)


if __name__ == "__main__":
    main()
