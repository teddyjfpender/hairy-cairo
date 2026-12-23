"""Repackage repriced Sierra and run both classes using the pinned stock Cairo compiler.

Gas and panic thresholds are allowed to change. Compare high-budget results,
actual ordered effects and the gas charged by each individual host operation.
"""
from __future__ import annotations

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from run import ROOT, call, read, replay, require, resolve, select, sha256_file  # noqa: E402
from check_entry_proofs import compare  # noqa: E402


def encoded(obj):
    return (json.dumps(obj, separators=(",", ":"), sort_keys=True) + "\n").encode()


def normalized(effects):
    """Exclude balances at host boundaries, preserving each actual charge."""
    out = []
    for effect in effects:
        item = list(effect)
        gas_out = {"GetExecutionInfo": 2, "StorageWrite": 5, "StorageRead": 4,
                   "EmitEvent": 4, "SendMessageToL1": 4}[item[0]]
        delta = int(item[1]) - int(item[gas_out])
        require(delta >= 0, "unexpected syscall gas refund")
        del item[gas_out]
        item[1] = delta
        out.append(item)
    return out


def run(args, scenario, src, entries, stock, path):
    cmd = [args.runner, "contract", src, "--class", path, "--stock", stock,
           "--entry-costs", entries, "--scenario", scenario]
    return json.loads(call(*cmd))


def pair(step, base, new):
    label = step["name"]
    require(base["name"] == new["name"] == label and base["status"] == step.get("status", "success"),
            f"{label} fixture mismatch")
    for field in ("status", "values", "syscalls"):
        require(base[field] == new[field], f"{label} {field} differs")
    effects = normalized(base["effects"])
    require(effects == normalized(new["effects"]), f"{label} ordered effects differ")
    for row in (base, new):
        require(row["gas_counter"] + row["gas_consumed"] == step.get("gas", 1 << 40),
                f"{label} gas accounting error")
    result = {k: base[k] for k in ("name", "status", "values", "syscalls")}
    result["effects_sha256"] = sha256(encoded(effects)).hexdigest()
    for key in ("case", "vector"):
        if key in step:
            result[key] = step[key]
    for key in ("statement", "steps", "memory_holes", "gas_consumed", "builtins"):
        result[key] = [base[key], new[key]]
    return result


def execute(args, name, index, work):
    module, calls = args.fixtures[name]
    src, entries, stock, path = resolve(args, module, index)
    bundle = work / "bundle"
    env = dict(os.environ, HC_CHECK=str(args.checker.resolve()),
               HC_ORACLE=str(args.oracle.resolve()))
    cmd = [args.rust, "optimize-sierra", src, "--reprice-gas", "--entry-costs", entries, "-o", bundle]
    if args.specialize_products:
        cmd.append("--specialize-products")
    if args.tail_loops:
        cmd.append("--tail-loops")
    if args.share_stores:
        cmd.append("--share-stores")
    if args.reuse_addresses:
        cmd.append("--reuse-addresses")
    if args.inline:
        cmd.append("--inline")
    if args.inline_branches:
        cmd.append("--inline-branches")
    if args.never_dearer:
        cmd.append("--never-dearer")
    if args.refund_branches:
        cmd.append("--refund-branches")
    if args.field_products:
        cmd.append("--field-products")
    if args.constant_divisions:
        cmd.append("--constant-divisions")
    if args.reuse_hashes:
        cmd.append("--reuse-hashes")
    report = json.loads(call(*cmd, env=env))
    require(report["gas"] == "repriced" and report["format"] == "hc-sierra-traces/v1",
            "unexpected Sierra rewrite")
    if not args.explore:
        require(report == json.loads(call(*cmd, "--verify", env=env)), "unreplayable Sierra rewrite")
    candidate, moved = bundle / "program.sierra.json", bundle / "program.entries.json"
    new_class, new_stock = work / "new.contract_class.json", work / "new.compiled_contract_class.json"
    repack = ["--pass-gas"] if args.refund_branches else []
    if args.field_products or args.constant_divisions or args.reuse_hashes:
        repack.append("--compute")
    call(args.oracle, "class-repack", path, candidate, "-o", new_class, *repack)
    call(args.oracle, "class-casm", new_class, "-o", new_stock)
    old, new = read(path), read(new_class)
    for key in ("entry_points_by_type", "contract_class_version", "abi"):
        require(old[key] == new[key], f"{key} changed")
    decoded = work / "decoded"
    call(args.oracle, "class-inputs", new_class, "-o", decoded)
    require(read(decoded / "input.sierra.json") == read(candidate)
            and read(decoded / "input.entries.json") == read(moved), "changed on decode")
    scenario = work / "scenario.json"
    scenario.write_bytes(encoded({"calls": calls, "include_effects": True}))
    a = run(args, scenario, src, entries, stock, path)
    b = run(args, scenario, candidate, moved, new_stock, new_class)
    require([a["stock_words"], b["stock_words"]] == report["words"], "CASM length mismatch")
    pairs = [pair(*row) for row in zip(calls, a["calls"], b["calls"], strict=True)]
    receipt = None
    if not args.explore:
        proof = compare(args, candidate, moved, new_stock)
        require(proof["words"] == b["stock_words"], "receipt differs from stock compiler")
        receipt = proof["receipt"]
    row = dict(module=module, fixture_sha256=sha256(encoded({"calls": calls})).hexdigest(),
                class_id=[replay.identity(old), replay.identity(new)], sierra_sha256=sha256_file(src),
                entries_sha256=sha256_file(entries), report=report, receipt=receipt, calls=pairs,
                sierra_felts=[len(d["sierra_program"]) for d in (old, new)])
    if args.compact_arithmetic:
        from combined import compact
        row["compact"] = compact(args, work, scenario, candidate, moved, new_stock, new_class, receipt, b)
    return row


def summary(row):
    msg = [f'{len(row["calls"])} calls']
    for key in ("steps", "gas_consumed", "memory_holes"):
        pairs = [call[key] for call in row["calls"]]
        n, m = map(sum, zip(*pairs, strict=True))
        msg.append(f"{key} {n} -> {m}, {sum(a > b for a,b in pairs)} better, {sum(a < b for a,b in pairs)} worse")
    if "compact" in row:
        msg.append(f"compact steps {sum(c['steps'] for c in row['compact']['calls'])}")
    return ", ".join(msg)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ekubo", type=Path)
    parser.add_argument("--decoded", type=Path)
    parser.add_argument("--ecosystem", type=Path, required=True)
    parser.add_argument("--runner", type=Path, default=ROOT / "build/runners/release/o2-run")
    parser.add_argument("--oracle", type=Path, default=ROOT / "rs/target/release/hc-oracle")
    parser.add_argument("--rust", type=Path, default=ROOT / "rs/target/release/hc")
    parser.add_argument("--checker", type=Path, default=ROOT / "checker/.lake/build/bin/hc-check")
    parser.add_argument("--hs", type=Path, default=os.environ.get("HC_HS", "hc-hs"))
    parser.add_argument("--superopt", type=Path, default=os.environ.get("HC_SUPEROPT"))
    parser.add_argument("--compact-arithmetic", action="store_true",
                        help="replay a gas-preserving CASM optimization on the repriced class")
    parser.add_argument("--save", type=Path, help="retain programs, classes, receipts and individual reports")
    parser.add_argument("--specialize-products", action="store_true")
    parser.add_argument("--tail-loops", action="store_true")
    parser.add_argument("--share-stores", action="store_true")
    parser.add_argument("--reuse-addresses", action="store_true")
    parser.add_argument("--inline", action="store_true")
    parser.add_argument("--inline-branches", action="store_true")
    parser.add_argument("--never-dearer", action="store_true",
                        help="refuse each site that can cost more gas on some path")
    parser.add_argument("--refund-branches", action="store_true",
                        help="give back gas that a cheaper branch did not use, with --never-dearer")
    parser.add_argument("--field-products", action="store_true",
                        help="compute short wide products in the field; needs --never-dearer")
    parser.add_argument("--reuse-hashes", action="store_true",
                        help="compute equal hashes and storage addresses once; needs --never-dearer")
    parser.add_argument("--constant-divisions", action="store_true",
                        help="divide by constants limb by limb; needs --never-dearer")
    parser.add_argument("--explore", action="store_true", help="skip replay and full lowering certification")
    parser.add_argument("--suite", choices=["contracts", "falcon", "falcon-vectors", "falcon-rotation", "clob"], default="contracts")
    parser.add_argument("--only", action="append")
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    if args.compact_arithmetic and (args.explore or not args.superopt):
        parser.error("compact arithmetic requires full replay and --superopt or HC_SUPEROPT")
    if args.out.exists():
        parser.error("choose a fresh report path")
    rows = {}
    args.fixtures = select(args, parser)
    index = replay.load()
    for name in args.fixtures:
        print("Repricing", name, flush=True)
        with tempfile.TemporaryDirectory(prefix="hc-reprice-") as tmp:
            folder = args.save / name if args.save else Path(tmp) / name
            folder.mkdir(parents=True)
            row = execute(args, name, index, folder)
            (folder / "result.json").write_bytes(encoded(row))
            rows[name] = row
            print(name, summary(row), flush=True)
    fmt = "hc-contract-repriced/exploratory" if args.explore else "hc-contract-repriced/v1"
    args.out.write_text(json.dumps({"format": fmt, "cairo": replay.TARGET, "contracts": rows, **args.details},
                                   indent=2, sort_keys=True) + "\n")


if __name__ == "__main__":
    main()
