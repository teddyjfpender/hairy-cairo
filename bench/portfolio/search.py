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

sys.path.insert(0, str(Path(__file__).resolve().parent))
from public_input import PROFILE, check_public, prepare_profile  # noqa: E402

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from _optimizer import cairo_target  # noqa: E402

DRIVER = "97de423073372ee5e397c261e7c1ebbeb41c5b68924d77dc3de072e9de703b51"
# Each stage adds rules to those before it. The engine fixes the order in which they run.
STAGES = {"base": [], "o1": ["loop"], "o2": ["o2"], "power": ["power"], "unroll": ["unroll"],
          "fold": ["fold"], "product": ["product"], "superopt": ["superopt", "compact"]}


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def run(*cmd):
    return subprocess.run(cmd, check=True, stdout=subprocess.PIPE, timeout=600).stdout


def qualify(args, directory, executable, expected):
    """Prove once and require both official acceptance and the requested public statement."""
    script = args.stwo_zig / "scripts/cairo/benchmark_cairo.py"
    if digest(script) != DRIVER or digest(args.params) != PROFILE:
        raise ValueError("unexpected driver or proving profile")
    inputs = [executable, args.product, args.verifier]
    identities = [digest(p) for p in inputs]
    run(sys.executable, "-I", script, "--product", args.product, "--oracle", args.verifier,
        "--program", executable, "--program-type", "executable", "--params", args.params,
        "--out", directory, "--trials", "1")
    data = json.loads((directory / "results.json").read_bytes())
    if (data["schema"] != "stwo-zig-cairo-benchmark-v2" or data["status"] != "qualified"
            or data["workload"]["kind"] != "run-and-prove" or len(data["trials"]) != 1
            or identities != [data["workload"]["sha256"], data["product_sha256"], data["oracle_sha256"]]
            or identities != [digest(p) for p in inputs] or digest(script) != DRIVER
            or data["params_sha256"] != PROFILE or digest(args.params) != PROFILE):
        raise ValueError("unqualified or mismatched Stwo-Zig run")
    trial = data["trials"][0]
    proof = (directory / "trial-1.proof.json").read_bytes()
    official = json.loads((directory / "trial-1.official.json").read_bytes())
    elapsed = trial["timing"]["prove_ns"]
    if (trial["index"] != 1 or trial["phase"] != "complete" or trial["status"] != "qualified"
            or official["verified"] is not True or sha256(proof).hexdigest() != trial["proof_sha256"]
            or official["proof_sha256"] != trial["proof_sha256"]
            or type(elapsed) is not int or elapsed <= 0):
        raise ValueError("failed proof, time or verifier binding")
    check_public(json.loads(proof), json.loads(executable.read_bytes()), expected)
    return dict(prove_ns=elapsed, proof_bytes=len(proof), proof_sha256=trial["proof_sha256"],
                process_ns=trial["process"]["wall_ns"], verify_ns=official["wall_time_ns"],
                peak_rss_bytes=data["summary"]["peak_process_rss_bytes"], profile=trial["profile"],
                backend=trial["backend"], product=identities[1], oracle=identities[2])


def prove(args, rows):
    """Rotate candidate order by trial and input to spread first-run effects."""
    args.params = prepare_profile(args.stwo_zig, args.out / "profile")
    adapter = args.product.with_name("stwo-cairo-vm-adapter")
    adapter_hash = digest(adapter)
    evidence = set()
    for trial in range(args.trials):
        for i, n in enumerate(args.inputs + args.holdout):
            shift = (trial + i) % len(rows)
            for row in rows[shift:] + rows[:shift]:
                tag = f"{row['stage']}-{n}"
                sample = row["samples"][i]
                exe = args.out / f"{tag}.executable.json"
                if (digest(exe) != sample["executable_sha256"] or digest(adapter) != adapter_hash
                        or sample["input"] != n):
                    raise ValueError("changed candidate, adapter or sample order")
                result = qualify(args, args.out / f"{tag}-trial-{trial+1}", exe, sample["value"])
                evidence.add(tuple(result.pop(k) for k in ("backend", "product", "oracle")))
                if len(evidence) != 1 or digest(adapter) != adapter_hash:
                    raise ValueError("incompatible proof trials")
                sample.setdefault("proofs", []).append(result)
                print(f"{tag} trial {trial+1}: {result['prove_ns']} ns", file=sys.stderr, flush=True)
    for row in rows:
        for sample in row["samples"]:
            sample["prove_ns"] = statistics.median(t["prove_ns"] for t in sample["proofs"])
    (backend, product, oracle), = evidence
    return dict(backend=backend, product=product, oracle=oracle, driver=DRIVER, profile=PROFILE,
                adapter=adapter_hash, trials=args.trials, workers=os.environ.get("STWO_ZIG_WORKERS"))


def execute(args, sierra, n, ir=None):
    doc = json.loads(run(args.vm, "run", sierra, "--arg", str(n),
                         *(["--casm", ir] if ir else [])))
    if doc["status"] != "success" or len(doc["values"]) != 1 or doc["gas"]:
        raise ValueError(f"unsupported execution at {n}")
    return doc


def select(rows, metric):
    # One static program per distribution. Never select a different algorithm after
    # observing the outputs of a particular invocation.
    return min(rows, key=lambda r: (sum(s[metric] for s in r["samples"] if not s.get("holdout")), r["words"]))


def search(args):
    version = cairo_target(args.vm, None if args.reference else args.oracle)
    args.out.mkdir(parents=True, exist_ok=False)
    flags = ["--target-cairo", version, "--no-gas", "--require-complete"]
    if args.sierra:
        flags.append("--sierra")
    if args.reference:
        reference = args.reference
    else:
        reference = args.out / "reference.sierra.json"
        run(args.oracle, "compile", args.source, "--no-gas", "-o", reference)
    original = digest(args.source), digest(reference)
    reference_runs = {n: execute(args, reference, n) for n in args.inputs + args.holdout}
    rows, seen = [], set()
    rules = []
    for stage, more in STAGES.items():
        rules += more
        bundle = args.out / stage
        build = json.loads(run(args.hc, "optimize", "--json", args.source, "-o", bundle, *flags,
                               "--rules", ",".join(rules) or "none"))
        replay = json.loads(run(args.hc, "verify", "--json", bundle, "--against", args.source, *flags))
        if (build != replay or set(build["lowering"].values()) != {"complete"}
                or not build["structured"] or build["gas"] is not False):
            raise ValueError(f"{stage}: incomplete or inconsistent evidence")
        sierra, ir = bundle / "base.sierra.json", bundle / "output.ir.json"
        if json.loads((bundle / "base.cert.json").read_bytes())["upstream"] != "cairo-lang-" + version:
            raise ValueError("wrong lowering profile")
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
            if n in args.holdout:
                sample["holdout"] = True
            if args.export or args.stwo_zig:
                exe = args.out / f"{stage}-{n}.executable.json"
                stats = json.loads(run(args.vm, "standalone", sierra, "--casm", ir, "--arg", str(n),
                    "--expected", sample["value"], "-o", exe))
                sample["standalone_steps"] = stats["vm_steps"]
                sample["executable_sha256"] = digest(exe)
            row["samples"].append(sample)
        if digest(ir) != key or digest(sierra) != row["base_sha256"]:
            raise ValueError("candidate changed during measurement")
        rows.append(row)
    if original != (digest(args.source), digest(reference)):
        raise ValueError("changed source or reference")
    proving = prove(args, rows) if args.stwo_zig else None
    for row in rows:
        bundle = args.out / row["stage"]
        if (digest(bundle / "output.ir.json") != row["ir_sha256"]
                or digest(bundle / "base.sierra.json") != row["base_sha256"]):
            raise ValueError("candidate changed during selection")
    metric = "prove_ns" if args.stwo_zig else "steps"
    winner = select(rows, metric)
    result = {"cairo_version": version, "source_sha256": original[0], "reference_sha256": original[1],
              "objective": metric, "winner": winner["stage"], "candidates": rows}
    if proving:
        result["proving"] = proving
    if args.holdout:
        result["holdout_inputs"] = args.holdout
    (args.out / "results.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"winner": winner["stage"], "metric": metric,
                      "total": sum(s[metric] for s in winner["samples"] if not s.get("holdout"))}))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--inputs", nargs="+", type=int, required=True)
    parser.add_argument("--holdout", nargs="+", type=int, default=[],
                        help="measure additional inputs excluded from selection")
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
    inputs = args.inputs + args.holdout
    if len(set(inputs)) != len(inputs) or any(n < 0 or n >= 2**32 for n in inputs):
        parser.error("supply distinct unsigned 32-bit inputs")
    if sum(bool(p) for p in [args.stwo_zig, args.product, args.verifier]) not in (0, 3):
        parser.error("supply --stwo-zig, --product and --verifier together")
    if not 3 <= args.trials <= 100:
        parser.error("use 3 to 100 proof trials")
    if os.environ.get("STWO_CAIRO_VM_ADAPTER") and args.stwo_zig:
        parser.error("use the VM adapter installed adjacent to the selected Stwo product")
    search(args)


if __name__ == "__main__":
    main()
