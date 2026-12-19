"""Verify and execute metered bundles on the board, serially, using pinned Sierra bytes."""
from __future__ import annotations

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(ROOT / "tools"))
import run as board  # noqa: E402
from check_metered import EDGES, GAS, build, call, compare, read, require, sha256_file  # noqa: E402


def fixture(args, name, program, row, work):
    require(row["input"] == program["ref"] and sha256_file(program["src"]) == row["source_sha256"],
            f"{name}: board inputs changed")
    if args.cache:
        source = args.cache / name.replace("/", "__") / "base.sierra.json"
    else:
        source = work / "input.sierra.json"
        call(board.O1_RUN, "sierra", program["src"], "--corelib", board.UPSTREAM_CORELIB, "--gas", "-o", source)
    require(sha256_file(source) == row["sierra_sha256"], f"{name}: wrong Sierra")
    return source


def measure(args, name, program, row, edge, work):
    source = fixture(args, name, program, row, work)
    report, folder, _ = build(args, source, work)
    changed = bool(report["rewrites"])
    product = any(k in report["rewrites"] for k in ("products", "arithmetic"))
    tests = []

    def trial(argv, gas):
        result = compare(args.runner, source, folder, argv, gas, products=product, require_improvement=False)
        tests.append(result)
        return result

    first = trial(program["ref"], GAS)
    reference = row["arms"]["upstream"]
    for key in ("status", "gas_consumed", "gas_counter", "builtins"):
        require(first[key] == reference.get(key), f"{name}: {key} differs from board")
    digest = sha256(json.dumps(reference["values"], separators=(",", ":")).encode()).hexdigest()
    require(first["values_sha256"] == digest, f"{name}: reference values changed")
    for key in ("steps", "memory_holes", "bytecode_len"):
        require(first[key][0] == reference[key], f"{name}: reference {key} changed")
    if changed:
        for argv in program["alts"]:
            trial(argv, GAS)
        if edge:
            require(edge["sierra_sha256"] == row["sierra_sha256"], f"{name}: wrong gas transition")
            threshold = edge["reference"]
            budgets = {0, threshold - 1, threshold, threshold + 1, *edge["budgets"]}
            if first["gas_consumed"] is not None:
                budgets.add(first["gas_consumed"])
            for gas in sorted(budgets - {GAS}):
                trial(program["ref"], gas)
    return {"name": name, "sierra_sha256": row["sierra_sha256"], "structured": report["structured"],
            "rewrites": report["rewrites"], "lowering": report["lowering"],
            "manifest_sha256": sha256_file(folder / "manifest.json"),
            "base_words": len(read(folder / "base.casm.json")["bytecode"]),
            "out_words": report["output_words"], "tests": tests}


def stats(rows):
    first = [r["tests"][0] for r in rows]
    tests = [t for r in rows for t in r["tests"]]
    counts = {"programs": len(first), "changed": sum(bool(r["rewrites"]) for r in rows),
              "replayed": sum(r["structured"] for r in rows), "tests": len(tests),
              "panics": sum(t["status"] == "panic" for t in tests),
              "entry_refusals": sum(t["status"] == "entry-refusal" for t in tests)}
    for group, records in (("primary", first), ("all", tests)):
        for metric in ("steps", "memory_holes", "bytecode_len", "range_checks"):
            if metric == "range_checks":
                pairs = [t.get(metric, [t["builtins"].get("range_check_builtin", 0)] * 2)
                         for t in records if "builtins" in t]
            else:
                pairs = [t[metric] for t in records if metric in t]
            counts[f"{group}_{metric}"] = dict(fewer=sum(a > b for a, b in pairs), tied=sum(a == b for a, b in pairs),
                                               more=sum(a < b for a, b in pairs))
    return counts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", type=Path, help="use existing metered reference files with matching hashes")
    parser.add_argument("--runner", type=Path, default=board.O2_RUN)
    parser.add_argument("--oracle", type=Path, default=ROOT / "rs/target/release/hc-oracle")
    parser.add_argument("--hc", type=Path, default=ROOT / "rs/target/release/hc")
    parser.add_argument("--check", type=Path, default=board.HC_CHECK)
    parser.add_argument("--superopt", type=Path, default=os.environ.get("HC_SUPEROPT"))
    short = parser.add_mutually_exclusive_group()
    short.add_argument("--compact-arithmetic", action="store_true",
                       help="check six-cell products and biased singleton division")
    short.add_argument("--compact-products", action="store_true")
    parser.add_argument("--only", action="append", help="exact name, repeat to select several")
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    if not args.superopt:
        parser.error("provide HC_SUPEROPT or --superopt")
    programs, edges = board.discover(), read(EDGES)
    baseline = read(HERE / "results.json")
    pinned = {r["program"]: r for r in baseline["rows"] if r["mode"] == "metered"}
    require(programs.keys() == pinned.keys(), "different board")
    require(not args.out.exists(), "use a fresh output path")
    rows = []
    for name in args.only or sorted(pinned):
        with tempfile.TemporaryDirectory(prefix="hc-metered-board-") as scratch:
            print(name, end=" ", flush=True)
            row = measure(args, name, programs[name], pinned[name], edges.get(name), Path(scratch))
            print(row["rewrites"], row["tests"][0]["steps"], len(row["tests"]), flush=True)
            rows.append(row)
    counts = stats(rows)
    print(json.dumps(counts))
    data = {"format": "hc-metered-board/v1", "cairo": baseline["cairo_version"],
            "compact_products": args.compact_products, **({"compact_arithmetic": True} if args.compact_arithmetic else {}),
            "summary": counts, "rows": rows}
    args.out.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n")


if __name__ == "__main__":
    main()
