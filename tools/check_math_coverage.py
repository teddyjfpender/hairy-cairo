#!/usr/bin/env python3
"""Check the exact mathematical proof inventory against the pinned Sierra catalog.

The Lean control driver exports the actual checked rows. The catalog supplies
only names. No libfunc status, corpus hit or compiler answer implies coverage.
"""

import argparse
from copy import deepcopy
import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
CATALOG = ROOT / "libfuncs/index.json"
REPORT = ROOT / "docs/spec/mathematical-operations-coverage.json"
VERSION = "cairo-lang-sierra 2.22.0"
RULES = "hc-math/uint/v1"


def names(label, rows):
    if not isinstance(rows, list) or not all(isinstance(x, str) and x for x in rows):
        raise ValueError(f"malformed IDs in {label}")
    if len(rows) != len(set(rows)):
        raise ValueError(f"duplicate IDs in {label}")
    return set(rows)


def report(catalog, lean):
    ids = names("pinned catalog", catalog["ids"])
    families = names("V1.families", lean["families"])
    calls = names("V1.Decl.calls", lean["calls"])
    inventory = names("inventory", lean["inventory"])
    witnesses = names("execution witnesses", lean["witnesses"])
    if catalog["upstream"] != VERSION or lean["rules"] != RULES:
        raise ValueError("unreviewed Sierra or mathematical rules version")
    if len(ids) != catalog["count"] or len(ids) != 288:
        raise ValueError("catalog cardinality changed")
    if families & calls or families | calls != ids:
        raise ValueError(f"registry mismatch, unclassified {sorted(ids - families - calls)}, "
                         f"unknown {sorted((families | calls) - ids)}, overlap {sorted(families & calls)}")
    if calls != {"coupon_call", "dummy_function_call", "function_call"}:
        raise ValueError("whole-program call set changed")
    if not witnesses <= inventory <= families:
        raise ValueError("proof coverage outside the underlying inventory")
    if len(inventory) != 44 or witnesses != inventory:
        raise ValueError("unexpected mathematical proof counts")
    return {
        "catalog": "libfuncs/index.json",
        "upstream": VERSION,
        "rules": RULES,
        "unit": "distinct generic Sierra IDs",
        "scope": "standalone unsigned operation proofs, no whole-program verdict",
        "totals": {
            "pinned": len(ids),
            "local_families": len(families),
            "whole_program_calls": len(calls),
            "exact_sierra_and_conditional_casm": len(inventory),
            "also_constructive_local_execution": len(witnesses),
            "without_this_mathematical_bridge": len(ids - inventory),
        },
        "disjoint_groups": {
            "bridge_and_local_witness": sorted(witnesses),
            "bridge_without_local_witness": sorted(inventory - witnesses),
            "uncovered_local_families": sorted(families - inventory),
            "uncovered_whole_program_calls": sorted(calls),
        },
    }


def check_snapshot(data, snapshot):
    if json.dumps(data, indent=2) + "\n" != snapshot:
        raise ValueError(f"coverage differs from {REPORT.relative_to(ROOT)}, review --print before updating")


def negative_controls(catalog, lean, snapshot):
    # Retain cardinalities wherever possible so a count-only check cannot pass.
    for kind in ("unclassified", "renamed", "false_witness", "overstated", "duplicate", "lost_witness"):
        altered = deepcopy(lean)
        index = deepcopy(catalog)
        if kind == "unclassified":
            altered["families"].remove("felt252_add")
        elif kind == "renamed":
            # Simulate a simultaneous change of an uncovered ID in both tables.
            for rows in (index["ids"], altered["families"]):
                rows[rows.index("felt252_add")] = "renamed_uncovered"
        elif kind == "false_witness":
            altered["witnesses"][0] = "felt252_add"
        elif kind == "lost_witness":
            altered["witnesses"].remove("u8_sqrt")
        elif kind == "overstated":
            rows = altered["inventory"]
            rows[rows.index("u8_sqrt")] = "felt252_add"
        else:
            altered["inventory"].append("u8_eq")
        try:
            check_snapshot(report(index, altered), snapshot)
        except ValueError:
            continue
        raise ValueError(f"coverage control survived {kind}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--print", action="store_true", help="emit proposed JSON for review")
    args = parser.parse_args()
    result = subprocess.run(
        ["lake", "env", "lean", "-DwarningAsError=true", "--run", "../tools/check_math.lean", "--inventory"],
        cwd=ROOT / "checker", text=True, stdout=subprocess.PIPE, timeout=90, check=True,
    )
    catalog = json.loads(CATALOG.read_text())
    lean = json.loads(result.stdout)
    data = report(catalog, lean)
    if args.print:
        print(json.dumps(data, indent=2))
        return
    snapshot = REPORT.read_text()
    check_snapshot(data, snapshot)
    negative_controls(catalog, lean, snapshot)
    totals = data["totals"]
    print(f"{VERSION} {RULES} checked {totals['exact_sierra_and_conditional_casm']}/{totals['pinned']} IDs, "
          f"{totals['also_constructive_local_execution']} with standalone CASM witnesses, "
          f"{totals['without_this_mathematical_bridge']} without this bridge.")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, TypeError, OSError, subprocess.SubprocessError) as error:
        detail = " ".join(str(error).split())
        raise SystemExit(f"[OBL-LF-REFINE] tools/check_math_coverage.py: {detail}") from None
