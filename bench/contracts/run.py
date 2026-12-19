"""Execute pinned Starknet entry points on two independent VM states. One class at a time."""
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
sys.path.insert(0, str(HERE.parent / "ecosystem"))
import replay  # noqa: E402
from check_metered import build, call, read, require, sha256_file, environment  # noqa: E402
from workloads import WORKLOADS  # noqa: E402


def fields(stock):
    digest = sha256()
    for v in read(stock)["bytecode"]:
        digest.update(int(v, 0).to_bytes(32, "big"))
    return digest.hexdigest()


def resolve(args, module, index):
    _, outputs, pins, _ = index
    if module.startswith("clober_cairo::"):
        data = read(HERE.parent / "backend/profiles/2.22.0/clob.json")
        info = data["modules"][module]
        stem = info["name"]
        pin = data["programs"][stem]
        root = args.ecosystem / "clob"
        source, entries, stock = [root / "decoded" / f"{stem}.{part}.json"
                                  for part in ("sierra", "entries", "stock")]
        path = root / data["scarb"] / "target/release" / f"{stem}.contract_class.json"
        require(sha256_file(source) == pin["sierra_sha256"] and fields(stock) == pin["field_sha256"]
                and sha256_file(entries) == info["entries_sha256"] and replay.identity(read(path)) == info["class_id"]
                and read(stock)["compiler_version"] == data["oracle"], f"changed CLOB input {module}")
    elif module.startswith("ekubo_"):
        pin = read(HERE.parent / "backend/profiles/2.22.0/ekubo.json")["programs"][module]
        source, entries, stock = [args.decoded / f"{module}.{part}.json" for part in ("sierra", "entries", "stock")]
        path = args.ekubo / f"{module}.contract_class.json"
        require(sha256_file(source) == pin["sierra_sha256"] and fields(stock) == pin["field_sha256"],
                f"changed pinned Ekubo input {module}")
    else:
        key, = {r["id"] for r in outputs if r["profile"] == "release" and r["module"] == module}
        folder = args.ecosystem / "artifacts" / key
        path = folder / "input.contract_class.json"
        require(replay.identity(read(path)) == key, f"changed class {module}")
        source, entries, stock = replay.binding(pins[key], folder / "decoded")
    return source, entries, stock, path


def select(args, parser):
    args.details = {}
    if args.suite == "falcon":
        from falcon import workloads
        selected, args.details["public_vectors"] = workloads(args.ecosystem)
    elif args.suite == "falcon-rotation":
        from falcon import rotation_workloads
        selected, args.details["public_vectors"] = rotation_workloads(args.ecosystem)
    elif args.suite == "falcon-vectors":
        from falcon import vector_workloads
        selected, args.details["public_vectors"] = vector_workloads(args.ecosystem)
    elif args.suite == "clob":
        from clob_cases import workloads
        from workloads import step, text
        selected = workloads(step, text)
    else:
        selected = WORKLOADS
        if not args.ekubo or not args.decoded:
            parser.error("provide --ekubo and --decoded for the contract fixtures")
    if args.only:
        if len(set(args.only)) != len(args.only) or any(x not in selected for x in args.only):
            parser.error(f"choose unique names from {', '.join(selected)}")
        return {k: selected[k] for k in args.only}
    return selected


def execute(args, name, index, work):
    module, calls = args.fixtures[name]
    if args.profile:
        calls = [dict(c, profile=True) if not args.suite.startswith("falcon")
                 or (c["name"] in ("__validate__", "validate") and c["case"] == "valid")
                 else c for c in calls]
    src, entries, stock, path = resolve(args, module, index)
    scenario = work / "scenario.json"
    scenario.write_text(json.dumps({"calls": calls}, separators=(",", ":"), sort_keys=True) + "\n")
    command = [args.runner, "contract", src, "--class", path, "--stock", stock,
               "--entry-costs", entries, "--scenario", scenario]
    meta = dict(module=module, sierra_sha256=sha256_file(src), entries_sha256=sha256_file(entries),
                class_id=replay.identity(read(path)), fixture_sha256=sha256_file(scenario))
    if args.stock_only:
        rows = json.loads(call(*command))
        for row, step in zip(rows["calls"], calls, strict=True):
            for key in ("case", "vector"):
                if key in step:
                    row[key] = step[key]
        return meta | rows
    if args.bundle_root is None:
        target = work
        if args.save:
            target = args.save / name
            target.mkdir(exist_ok=False, parents=True)
        report, bundle, _ = build(args, src, target, entries=entries)
    else:
        bundle = args.bundle_root / name / "bundle"
        costs = work / "costs.json"
        call(args.oracle, "gas-costs", src, "--entry-costs", entries, "-o", costs)
        report = json.loads(call(args.hc, "verify", bundle, "--against", src, "--sierra",
                                 "--preserve-gas", "--costs", costs, "--entry-costs", entries,
                                 *(["--compact-products"] if args.compact_products else []),
                                 *(["--compact-arithmetic"] if args.compact_arithmetic else []),
                                 env=environment(args)))
    stage = "arithmetic" if args.compact_arithmetic else "products"
    short = (args.compact_products or args.compact_arithmetic) and stage in report["rewrites"]
    if short:
        command.append("--compact-products")
        meta[stage + "_receipt"] = read(bundle / f"{stage}.receipt.json")
    scopes = {"base": "complete", **({stage: "complete"} if short else {})}
    require(report["lowering"] == scopes and report["gas"] is True,
            "missing complete metered proof")
    if report["structured"]:
        result = json.loads(call(*command, "--casm", bundle / "output.ir.json"))
    else:
        require(not report["rewrites"] and (bundle / "base.casm.json").read_bytes()
                == (bundle / "output.casm.json").read_bytes(), "unstructured rewrite")
        result = json.loads(call(*command))
        meta["verbatim"] = True
        result["candidate_words"] = result["stock_words"]
        for row in result["calls"]:
            for resource in ("steps", "memory_holes"):
                row[resource] = [row[resource]] * 2
    require(len(result["calls"]) == len(calls), "incomplete trace")
    require(result["candidate_words"] == report["output_words"] <= result["stock_words"],
            "wrong executable size")
    for out, step in zip(result["calls"], calls, strict=True):
        for key in ("case", "vector"):
            if key in step:
                out[key] = step[key]
        require(out["name"] == step["name"] and out["status"] == step.get("status", "success"),
                "different outcome")
        require(out["steps"][0] >= out["steps"][1] > 0 and out["memory_holes"][0] >= out["memory_holes"][1],
                f"{out['name']} resource regression")
    return meta | result | {"rewrites": report["rewrites"], "base_receipt": read(bundle / "base.receipt.json"),
                            "output_sha256": sha256_file(bundle / "output.casm.json"),
                            "manifest_sha256": sha256_file(bundle / "manifest.json")}


def summary(row):
    calls = row["calls"]
    pairs = [x["steps"] for x in calls]
    if row["candidate_words"] is None:
        return f"stock {len(calls)} calls, {sum(pairs)} steps"
    a, b = map(sum, zip(*pairs, strict=True))
    return (f"{len(calls)} calls, {sum(x > y for x, y in pairs)} faster, "
            f"{a} -> {b} steps ({(1-b/a)*100:.2f}% less), "
            f"{row['stock_words']} -> {row['candidate_words']} words")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ekubo", type=Path, help="2.22 Scarb target/dev")
    parser.add_argument("--decoded", type=Path, help="decoded Ekubo fixture directory")
    parser.add_argument("--ecosystem", type=Path, required=True, help="bench/ecosystem replay work directory")
    parser.add_argument("--runner", type=Path, default=ROOT / "build/runners/release/o2-run")
    parser.add_argument("--oracle", type=Path, default=ROOT / "rs/target/release/hc-oracle")
    parser.add_argument("--check", type=Path, default=ROOT / "checker/.lake/build/bin/hc-check")
    parser.add_argument("--hc", type=Path, default=ROOT / "rs/target/release/hc")
    parser.add_argument("--superopt", type=Path, default=os.environ.get("HC_SUPEROPT"))
    parser.add_argument("--stock-only", action="store_true", help="validate only fixture expectations and class bindings")
    short = parser.add_mutually_exclusive_group()
    short.add_argument("--compact-arithmetic", action="store_true",
                       help="check six-cell products and biased singleton division")
    short.add_argument("--compact-products", action="store_true",
                        help="also check the six-range-check multiplication lowering")
    parser.add_argument("--profile", action="store_true", help="include reference instruction counts")
    bundles = parser.add_mutually_exclusive_group()
    bundles.add_argument("--save", type=Path, help="save each built bundle and reference cost table")
    bundles.add_argument("--bundle-root", type=Path, help="independently recheck existing bundles")
    parser.add_argument("--suite", choices=["contracts", "falcon", "falcon-vectors", "falcon-rotation", "clob"], default="contracts")
    parser.add_argument("--only", action="append")
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    if not args.stock_only and not args.superopt:
        parser.error("provide HC_SUPEROPT or --superopt")
    if args.out.exists():
        parser.error("choose a fresh --out path")
    args.fixtures = select(args, parser)
    index = replay.load()
    rows = {}
    for name in args.fixtures:
        with tempfile.TemporaryDirectory(prefix="hc-class-") as tmp:
            print(f"Checking {name}", flush=True)
            rows[name] = execute(args, name, index, Path(tmp))
            print(name, summary(rows[name]), flush=True)
    args.out.write_text(json.dumps({"format": "hc-contract-execution/v1", "cairo": replay.TARGET,
                                     "contracts": rows, **args.details}, indent=2, sort_keys=True) + "\n")


if __name__ == "__main__":
    main()
