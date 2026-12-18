"""Select an independently replayed off-chain build for an explicit runtime input set."""
from __future__ import annotations

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import statistics
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
DRIVER = "97de423073372ee5e397c261e7c1ebbeb41c5b68924d77dc3de072e9de703b51"
STAGES = ("base", "o1", "o2", "power", "unroll", "fold")


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def run(*cmd):
    return subprocess.run(cmd, check=True, stdout=subprocess.PIPE, timeout=600).stdout


def qualify(args, directory, executable):
    """Use the pinned Stwo-Zig harness, including its separate official verifier."""
    script = args.stwo_zig / "scripts/cairo/benchmark_cairo.py"
    if digest(script) != DRIVER:
        raise ValueError("Review changed Stwo-Zig driver before updating its pin")
    inputs = [executable, args.product, args.verifier]
    identities = [digest(p) for p in inputs]
    run(sys.executable, "-I", script, "--product", args.product, "--oracle", args.verifier,
        "--program", executable, "--program-type", "executable", "--out", directory,
        "--trials", str(args.trials))
    data = json.loads((directory / "results.json").read_bytes())
    if (data["schema"] != "stwo-zig-cairo-benchmark-v2" or data["status"] != "qualified"
            or data["workload"]["kind"] != "run-and-prove" or len(data["trials"]) != args.trials
            or identities != [data["workload"]["sha256"], data["product_sha256"], data["oracle_sha256"]]
            or identities != [digest(p) for p in inputs] or digest(script) != DRIVER
            or len({t["backend"] for t in data["trials"]}) != 1):
        raise ValueError("unqualified or mismatched Stwo-Zig run")
    times, sizes = [], []
    for i, trial in enumerate(data["trials"], 1):
        proof = directory / f"trial-{i}.proof.json"
        official = json.loads((directory / f"trial-{i}.official.json").read_bytes())
        elapsed = trial["timing"]["prove_ns"]
        if (trial["index"] != i or trial["phase"] != "complete" or trial["status"] != "qualified"
                or official["verified"] is not True or digest(proof) != trial["proof_sha256"]
                or official["proof_sha256"] != trial["proof_sha256"]
                or type(elapsed) is not int or elapsed <= 0):
            raise ValueError("failed proof, time or verifier binding")
        times.append(elapsed)
        sizes.append(proof.stat().st_size)
    return {"prove_ns": statistics.median(times), "proof_bytes": max(sizes),
            "peak_rss_bytes": data["summary"]["peak_process_rss_bytes"],
            "backend": data["trials"][0]["backend"], "product": identities[1],
            "oracle": identities[2], "driver": DRIVER}


def execute(args, sierra, n, ir=None):
    doc = json.loads(run(args.vm, "run", sierra, "--arg", str(n),
                         *(["--casm", ir] if ir else [])))
    if doc["status"] != "success" or len(doc["values"]) != 1 or doc["gas"]:
        raise ValueError(f"unsupported execution at {n}")
    return doc


def select(rows, metric):
    # One static program per distribution. Never select a different algorithm after
    # observing the outputs of a particular invocation.
    return min(rows, key=lambda r: (sum(s[metric] for s in r["samples"]), r["words"]))


def search(args):
    args.out.mkdir(parents=True, exist_ok=False)
    flags = ["--no-gas", "--require-complete"]
    if args.sierra:
        flags.append("--sierra")
    if args.reference:
        reference = args.reference
    else:
        reference = args.out / "reference.sierra.json"
        run(args.oracle, "compile", args.source, "--no-gas", "-o", reference)
    original = digest(args.source), digest(reference)
    reference_runs = {n: execute(args, reference, n) for n in args.inputs}
    rows, seen = [], set()
    for stage in STAGES:
        bundle = args.out / stage
        build = json.loads(run(args.hc, "optimize", args.source, "-o", bundle, *flags,
                               "--through", stage))
        replay = json.loads(run(args.hc, "verify", bundle, "--against", args.source, *flags))
        if (build != replay or set(build["lowering"].values()) != {"complete"}
                or not build["structured"] or build["gas"] is not False):
            raise ValueError(f"{stage}: incomplete or inconsistent evidence")
        sierra, ir = bundle / "base.sierra.json", bundle / "output.ir.json"
        if rows and digest(sierra) != rows[0]["base_sha256"]:
            raise ValueError("frontend varied between trials")
        key = digest(ir)
        if key in seen:
            continue
        seen.add(key)
        row = {"stage": stage, "rewrites": build["rewrites"], "base_sha256": digest(sierra),
               "ir_sha256": key, "words": build["output_words"], "samples": []}
        for n, ref in reference_runs.items():
            measured = execute(args, sierra, n, ir)
            if ref["values"] != measured["values"]:
                raise ValueError(f"{stage}({n}): result mismatch")
            sample = {"input": n, "reference_steps": ref["steps"], "steps": measured["steps"],
                      "holes": measured["memory_holes"], "builtins": measured["builtins"],
                      "value": ref["values"][0]}
            if args.export or args.stwo_zig:
                exe = args.out / f"{stage}-{n}.executable.json"
                stats = json.loads(run(args.vm, "standalone", sierra, "--casm", ir, "--arg", str(n),
                    "--expected", sample["value"], "-o", exe))
                sample["standalone_steps"] = stats["vm_steps"]
                sample["executable_sha256"] = digest(exe)
                if args.stwo_zig:
                    sample.update(qualify(args, args.out / f"{stage}-{n}.proofs", exe))
            row["samples"].append(sample)
        if digest(ir) != key or digest(sierra) != row["base_sha256"]:
            raise ValueError("candidate changed during measurement")
        rows.append(row)
    if original != (digest(args.source), digest(reference)):
        raise ValueError("changed source or reference")
    if args.stwo_zig and len({(s["backend"], s["product"], s["oracle"])
                              for r in rows for s in r["samples"]}) != 1:
        raise ValueError("incompatible proof trials")
    metric = "prove_ns" if args.stwo_zig else "steps"
    winner = select(rows, metric)
    result = {"source_sha256": original[0], "reference_sha256": original[1],
              "objective": metric, "winner": winner["stage"], "candidates": rows}
    (args.out / "results.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"winner": winner["stage"], "metric": metric,
                      "total": sum(s[metric] for s in winner["samples"])}))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--inputs", nargs="+", type=int, required=True)
    parser.add_argument("--sierra", action="store_true")
    parser.add_argument("--reference", type=Path, help="trusted unmetered reference Sierra")
    parser.add_argument("--export", action="store_true")
    parser.add_argument("--hc", default=os.environ.get("HC", ROOT / "rs/target/release/hc"))
    parser.add_argument("--oracle", default=os.environ.get("HC_ORACLE", ROOT / "rs/target/release/hc-oracle"))
    parser.add_argument("--vm", default=os.environ.get("O2_RUN", ROOT / "build/runners/release/o2-run"))
    for name in ("stwo-zig", "product", "verifier"):
        parser.add_argument("--" + name, type=Path)
    parser.add_argument("--trials", type=int, default=3)
    args = parser.parse_args()
    if args.sierra and not args.reference:
        parser.error("--sierra requires --reference")
    if len(set(args.inputs)) != len(args.inputs) or any(n < 0 or n >= 2**32 for n in args.inputs):
        parser.error("supply distinct unsigned 32-bit inputs")
    if sum(bool(p) for p in [args.stwo_zig, args.product, args.verifier]) not in (0, 3):
        parser.error("supply --stwo-zig, --product and --verifier together")
    if not 3 <= args.trials <= 100:
        parser.error("use 3 to 100 proof trials")
    search(args)


if __name__ == "__main__":
    main()
