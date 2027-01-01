"""Append a snapshot from named hc campaign compare --gas-boundaries reports."""

import argparse
import json
import re
from collections import Counter
from pathlib import Path


def summarize(report):
    if report["format"] != "hc-class-comparison/v1":
        raise ValueError("unknown report format")
    probes = report["boundaries"]
    counts = Counter(probes["counts"])
    if (
        probes["probes"] <= 0
        or sum(counts.values()) != probes["probes"]
        or Counter(x["kind"] for x in probes["differences"])
        != counts - Counter(matched=counts["matched"])
        or probes["passed"] != (not probes["differences"])
        or report["passed"]
        != (
            report["effects_and_results_match"]
            and report["non_regressing"]
            and probes["passed"]
        )
    ):
        raise ValueError("inconsistent boundary report")
    base = {
        k: report[k]
        for k in (
            "inputs",
            "incumbent",
            "candidate",
            "policy",
            "totals",
            "effects_and_results_match",
            "non_regressing",
            "passed",
        )
    }
    base["boundaries"] = {
        k: v for k, v in probes.items() if k not in ("policy", "differences")
    }
    # Retain one replay location for each observed category.
    examples = {}
    for row in probes["differences"]:
        examples.setdefault(
            row["kind"],
            {
                k: row[k]
                for k in ("scenario", "call", "entry", "budget", "before", "after")
            },
        )
    base["examples"] = examples
    return base


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "revision", help="full commit of the measured Hairy-Cairo implementation"
    )
    parser.add_argument("output", type=Path)
    parser.add_argument("reports", type=Path, nargs="+")
    args = parser.parse_args()
    history = json.loads(args.output.read_bytes()) if args.output.exists() else {}
    if not re.fullmatch("[0-9a-f]{40}", args.revision) or args.revision in history:
        parser.error("expected a new full Git revision")
    rows = {}
    for p in sorted(args.reports):
        if p.stem in rows:
            parser.error("duplicate report name")
        rows[p.stem] = summarize(json.loads(p.read_bytes()))
    history[args.revision] = rows
    args.output.write_text(json.dumps(history, indent=2) + "\n")


if __name__ == "__main__":
    main()
