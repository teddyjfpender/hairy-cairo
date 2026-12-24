"""Replay a finite Quint gas model against the checked Lean solver and pinned Sierra."""
from __future__ import annotations

import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
HERE = ROOT / "conformance/gas-model"
MODEL = HERE / "gas.qnt"
QUINT, SEED = "0.35.0", 17
ORACLE = "cairo-lang 2.22.0"
# Each tuple binds the original Sierra bytes, local costs and comparison metadata.
PINS = {
    "gas_balance": (
        "55873bf259dfd7c15fd1cdb6ae91955d35df00384f2edc809a35f1131a1c19ba",
        "e4a3ab0b45a4d80644a81490c4d19f731140cef5c92ce65b7b3ba4070ed03eae",
        "a8b847845bcf322ae2d179d84018bc90ba7abfc267016b513d8aaed46f36563d",
    ),
    "felt_div": (
        "f12aca17e606a87b826bed15be96780f005b8fc7dca53069de2590c9737e15dc",
        "e39e4783acee033281b26a473fcd855c53135d7bc9493fb6d4a7209072e64a85",
        "677fa749bf28963fc1d631972464e94beb83830a0eca4ae4ae6eac8b3b7fcdee",
    ),
}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def load(path, digest):
    data = path.read_bytes()
    require(sha256(data).hexdigest() == digest, f"changed {path.name}")
    return json.loads(data)


def invoke(*args):
    return subprocess.check_output(args, text=True, timeout=90)


def generate(quint):
    require(invoke(quint, "--version").strip() == QUINT, "wrong Quint version")
    invoke(quint, "typecheck", MODEL)
    with tempfile.TemporaryDirectory() as tmp:
        invoke(quint, "run", MODEL, "--backend", "typescript", f"--seed={SEED}",
               "--invariant=safe", "--max-samples=48", "--n-traces=48", "--max-steps=29",
               "--out-itf", Path(tmp) / "path{seq}.json", "--verbosity=0")
        paths = {}
        for i in range(48):
            text = (Path(tmp) / f"path{i}.json").read_text()
            obj = json.loads(text, object_hook=lambda d: int(d["#bigint"]) if set(d) == {"#bigint"} else d)
            states = [row["ledger"] for row in obj["states"]]
            require(obj["#meta"]["status"] == "ok" and len(states) == 30, "incomplete ITF path")
            while len(states) > 1 and states[-1] == states[-2]:
                states.pop()
            key = states[-1]["pc"], states[0]["caller"]
            require(paths.setdefault(key, states) == states, "two paths unexpectedly share a case")
    return dict(format="hc-gas-path/v1", model_sha256=sha256(MODEL.read_bytes()).hexdigest(),
                seed=SEED, quint=QUINT, traces=[paths[k] for k in sorted(paths)])


def coverage(data):
    require(data["format"] == "hc-gas-path/v1" and data["seed"] == SEED and data["quint"] == QUINT
            and data["model_sha256"] == sha256(MODEL.read_bytes()).hexdigest(), "stale Quint fixture")
    actual = [(path[-1]["pc"], path[0]["caller"]) for path in data["traces"]]
    expected = {(5, 0), (5, 2**40 - 300), (95, 0), (95, 1969)}
    expected.update((end, funds) for end in [54, 68, 85] for funds in [1970, 1971, 3940])
    require(len(actual) == len(expected) and set(actual) == expected, "missing path or boundary")
    run = load(ROOT / "conformance/corpus/gas_balance/run.json",
               "af55b240519a84520a16749ee2248a678a6300ea3f101f49f0761db30805d9d5")
    measured = data["traces"][actual.index((5, 2**40 - 300))]
    values = [str(step["observed"]) for step in measured if step["observed"] >= 0]
    require(run["status"] == "success" and values == run["values"], "unspent VM observation mismatch")


def program(name, data, oracle, tmp):
    path = ROOT / "conformance/corpus" / name / "program.sierra.json"
    costs, meta = HERE / f"{name}.costs.json", HERE / f"{name}.meta.json"
    digest, table, baseline = PINS[name]
    sierra, local, comparison = load(path, digest), load(costs, table), load(meta, baseline)
    require(comparison["sierra_sha256"] == digest and comparison["upstream"] == "cairo-lang-2.22.0"
            and comparison["format"] == "hc-meta/gas/v1", "gas metadata binding")
    if oracle:
        for command, pin in (("gas-costs", costs), ("gas-meta", meta)):
            target = tmp / pin.name
            invoke(oracle, command, path, "-o", target)
            require(target.read_bytes() == pin.read_bytes(), f"{name} changed {command}")
    start = 0 if name == "gas_balance" else 36
    return dict(sierra=sierra, digest=digest, costs=local, amounts=comparison["gas"], entry=start,
                paths=[p for p in data["traces"] if p[0]["pc"] == start])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--quint", type=Path, help="regenerate and compare the pinned ITF projections")
    parser.add_argument("--oracle", type=Path, help="also reproduce cost and metadata bytes with hc-oracle")
    args = parser.parse_args()
    data = load(HERE / "traces.json", "0045c2f9269e98f8ed067584016ed71f79ae21cf934069cbf87ef70a4ea095f4")
    coverage(data)
    if args.quint:
        require(generate(args.quint) == data, "Quint trace drift")
    if args.oracle:
        require(invoke(args.oracle, "version").strip() == ORACLE, "unexpected oracle version")
    with tempfile.TemporaryDirectory() as directory:
        tmp = Path(directory)
        programs = [program(name, data, args.oracle, tmp) for name in PINS]
        require(sum(len(p["paths"]) for p in programs) == len(data["traces"]), "unexpected graph entry")
        path = tmp / "checked.json"
        path.write_text(json.dumps(programs))
        subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--run",
                        ROOT / "tools/check_gas_model.lean", path], cwd=ROOT / "checker", check=True)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, KeyError, IndexError, TypeError, subprocess.SubprocessError) as error:
        sys.exit(f"[OBL-GAS-MODEL] {error}")
