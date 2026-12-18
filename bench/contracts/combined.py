"""Measure a gas-preserving CASM pass on top of a verified, repriced class."""
from __future__ import annotations

import json
from types import SimpleNamespace

from run import build, call, read, require, sha256_file


def record(before, after, short):
    """Bind the fresh VM reference to the repriced stock run, including the full host trace."""
    label = before["name"]
    measures = {}
    copy = dict(after)
    for metric in ("steps", "memory_holes"):
        old, new = copy[metric]
        require(old >= new >= 0 and (metric != "steps" or new > 0), f"{label} {metric} regression")
        copy[metric] = old
        measures[metric] = new
    rc = before["builtins"].get("range_check_builtin", 0)
    if short:
        a, b = copy.pop("range_checks")
        require(a == rc and a >= b >= 0 and (a - b) % 3 == 0, f"{label} inconsistent range checks")
        rc = b
    require(copy == before, f"{label} repriced trace changed between runs")
    return dict(**measures, range_checks=rc)


def compact(args, work, scenario, src, entries, stock, path, receipt, baseline):
    """Use the new Sierra cost table for both lowerings. Decline unstructured programs."""
    target = work / "compact"
    target.mkdir()
    tools = SimpleNamespace(hc=args.rust, check=args.checker, oracle=args.oracle,
                            superopt=args.superopt, compact_arithmetic=True)
    report, bundle, _ = build(tools, src, target, entries=entries)
    require(read(bundle / "base.receipt.json") == receipt, "repriced and compact receipts disconnected")
    require(report["structured"] and report["rewrites"], "no structured metered rewrite")
    short = "arithmetic" in report["rewrites"]
    cmd = [args.runner, "contract", src, "--class", path, "--stock", stock,
           "--entry-costs", entries, "--scenario", scenario, "--casm", bundle / "output.ir.json"]
    if short:
        cmd.append("--compact-products")
    reference = json.loads(call(*cmd))
    require(reference["stock_words"] == baseline["stock_words"]
            and reference["candidate_words"] == report["output_words"] < baseline["stock_words"],
            "compact length mismatch")
    rows = [record(a, b, short) for a, b in zip(baseline["calls"], reference["calls"], strict=True)]
    evidence = dict(format="hc-repriced-compact/v1", rewrites=report["rewrites"],
                    manifest_sha256=sha256_file(bundle / "manifest.json"),
                    output_sha256=sha256_file(bundle / "output.casm.json"),
                    words=report["output_words"], calls=rows)
    if short:
        evidence["arithmetic_receipt"] = read(bundle / "arithmetic.receipt.json")
    return evidence
