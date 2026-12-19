"""Compare a fixed ERC20 observation set and independent Quint histories with Lean."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
HERE = ROOT / "conformance/host"
BENCH = ROOT / "bench/contracts"
sys.path.insert(0, str(BENCH))
from workloads import WORKLOADS  # noqa: E402

SEED = 231
KEYS = "mode n budget gas code a b allowed logs".split()


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def encode(data):
    return json.dumps(data, separators=(",", ":"), sort_keys=True) + "\n"


def generate(quint, folder):
    source = HERE / "token.qnt"
    subprocess.run([quint, "typecheck", source], check=True)
    subprocess.run([quint, "run", source, "--backend", "typescript", f"--seed={SEED}",
                    "--max-samples=16", "--n-traces=16", "--max-steps=12",
                    "--invariant=safe", "--out-itf", folder / "token{seq}.json", "--verbosity=0"], check=True)
    traces = []
    for i in range(16):
        data = json.loads((folder / f"token{i}.json").read_bytes(),
                          object_hook=lambda o: int(o["#bigint"]) if set(o) == {"#bigint"} else o)
        require(data["#meta"]["status"] == "ok" and len(data["states"]) == 13, "truncated Quint history")
        traces.append([[s["tx"][k] for k in KEYS] for s in data["states"][1:]])
    return traces


def benchmark(key, limit=None):
    report = json.loads((BENCH / "results.json").read_bytes())
    row = report["contracts"][key]
    module, fixture = WORKLOADS[key]
    require(report["cairo"] == "2.22.0" and row["module"] == module and
            row["fixture_sha256"] == sha256(encode(dict(calls=fixture)).encode()).hexdigest(),
            "ERC20 fixture identity")
    result = []
    for call, obs in zip(fixture[:limit], row["calls"][:limit], strict=True):
        require(call["name"] == obs["name"] and obs["status"] == "success", "entry or status")
        result.append(dict(name=call["name"], caller=call["caller"], address=call["address"],
                           args=[int(str(x), 0) for x in call["calldata"]],
                           values=[int(x) for x in obs["values"]], emissions=obs["syscalls"].get("EmitEvent", 0)))
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--quint", type=Path, help="generate and replay a second live sample")
    args = parser.parse_args()
    recorded = json.loads((HERE / "token.json").read_bytes())
    require(recorded["seed"] == SEED and recorded["keys"] == KEYS and
            recorded["sha256"] == sha256((HERE / "token.qnt").read_bytes()).hexdigest(), "stale Quint fixture")
    traces = recorded["traces"]
    pairs = {(m, code) for trace in traces for m, _, _, _, code, *_ in trace}
    require({(m, c) for m in range(5) for c in [0, 1]} | {(2, 2), (2, 3), (4, 3)} <= pairs,
            "missing success, exhaustion or rollback path")
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        path = root / "check.json"
        def replay(rows):
            path.write_text(encode(dict(calls=benchmark("openzeppelin"), traces=rows,
                                        account=benchmark("openzeppelin-account"),
                                        multisig=benchmark("openzeppelin-multisig"),
                                        swap=benchmark("ekubo", 8)[7])))
            subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--run",
                            "../tools/check_token.lean", path], check=True, cwd=ROOT / "checker")
        replay(traces)
        if args.quint:
            replay(generate(args.quint.resolve(strict=True), root))


if __name__ == "__main__":
    main()
