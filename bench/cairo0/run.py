"""Cairo 0 vs modern Cairo baseline suite: run every workload on every runner, check outputs agree,
write results.json and the README table.

Usage (from bench/cairo0/):  python3 -I run.py
Environment (defaults are the paths used for the committed results):
  C0_PYTHON    Python of the isolated venv with cairo-lang 0.14.0.1 (Cairo 0)
  C1_UPSTREAM  c1-run built from runner/Cargo.toml (cairo-lang =2.19.6)
  C1_FORK      c1-run-fork built from runner/fork/Cargo.toml (starknet-innovation/cairo)
  UPSTREAM_CORELIB, FORK_CORELIB   matching corelib/src directories
  FORK_REV     fork commit recorded in results.json
"""

import json
import math
import os
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
SCRATCH = "/private/tmp/claude-501/s/832703196465/scratchpad/snin"
C0_PYTHON = os.environ.get("C0_PYTHON", f"{SCRATCH}/venv-cairo0/env/bin/python")
C1_UPSTREAM = os.environ.get("C1_UPSTREAM", f"{SCRATCH}/c1-target/release/c1-run")
C1_FORK = os.environ.get("C1_FORK", f"{SCRATCH}/fork-target/release/c1-run-fork")
UPSTREAM_CORELIB = os.environ.get(
    "UPSTREAM_CORELIB", str(Path.home() / ".cache/hairy-cairo/cairo-2.19.6/corelib/src")
)
FORK_CORELIB = os.environ.get("FORK_CORELIB", f"{SCRATCH}/cairo/corelib/src")
FORK_REV = os.environ.get("FORK_REV", "953a81e")
GAS = str(1 << 40)

# workload -> Cairo 0 variants (idiomatic first). Modern source is modern/<workload>.cairo.
WORKLOADS = {
    "felt_loop": ["felt_loop", "felt_loop_expert"],
    "fib": ["fib", "fib_expert"],
    "fib_rec": ["fib_rec"],
    "u128_checked": ["u128_checked"],
    "u256_arith": ["u256_arith"],
    "div12289": ["div12289", "div12289_expert"],
    "recurrence": ["recurrence", "recurrence_expert"],
    "array_sort": ["array_sort"],
    "dict_transfers": ["dict_transfers"],
    "pedersen_chain": ["pedersen_chain", "pedersen_chain_expert"],
    "poseidon_chain": ["poseidon_chain", "poseidon_chain_expert"],
}


def run(cmd):
    out = subprocess.run(cmd, cwd=HERE, capture_output=True, text=True)
    if out.returncode:
        raise RuntimeError(f"{' '.join(cmd)} failed:\n{out.stderr[-3000:]}")
    result = json.loads(out.stdout.strip().splitlines()[-1])
    result["command"] = " ".join(cmd)
    return result


def modern(binary, corelib, label, name, gas):
    cmd = [binary, f"modern/{name}.cairo", "--corelib", corelib, "--compiler", label]
    if gas:
        cmd += ["--available-gas", GAS]
    return run(cmd)


def ratio(a, b):
    return round(a / b, 3) if b else None


def main():
    rows = []
    for name, variants in WORKLOADS.items():
        print(name, file=sys.stderr)
        cairo0 = {v: run([C0_PYTHON, "-I", "c0_run.py", f"cairo0/{v}.cairo"]) for v in variants}
        arms = {
            "upstream": modern(C1_UPSTREAM, UPSTREAM_CORELIB, "cairo-lang 2.19.6", name, False),
            "fork": modern(C1_FORK, FORK_CORELIB, f"starknet-innovation/cairo {FORK_REV}", name, False),
            "upstream_gas": modern(C1_UPSTREAM, UPSTREAM_CORELIB, "cairo-lang 2.19.6", name, True),
            "fork_gas": modern(C1_FORK, FORK_CORELIB, f"starknet-innovation/cairo {FORK_REV}", name, True),
        }
        expected = arms["upstream"]["values"]
        for label, res in list(cairo0.items()) + list(arms.items()):
            if res["status"] != "success" or res["values"] != expected:
                raise RuntimeError(f"{name}/{label}: outputs {res['values']} != {expected}")
        best = min(cairo0, key=lambda v: (cairo0[v]["steps"], v))
        c0 = cairo0[best]
        rows.append(
            {
                "workload": name,
                "outputs": expected,
                "cairo0_best_variant": best,
                "cairo0": cairo0,
                **arms,
                "ratios_vs_cairo0_best": {
                    arm: {
                        "steps": ratio(arms[arm]["steps"], c0["steps"]),
                        "range_check": ratio(
                            arms[arm]["builtins"].get("range_check_builtin", 0),
                            c0["builtins"].get("range_check_builtin", 0),
                        ),
                    }
                    for arm in arms
                },
            }
        )
    totals = {
        "cairo0_best": sum(r["cairo0"][r["cairo0_best_variant"]]["steps"] for r in rows),
        "cairo0_idiomatic": sum(r["cairo0"][WORKLOADS[r["workload"]][0]]["steps"] for r in rows),
        **{arm: sum(r[arm]["steps"] for r in rows) for arm in ("upstream", "fork", "upstream_gas", "fork_gas")},
    }
    geomean = {
        arm: round(
            math.exp(
                sum(math.log(r["ratios_vs_cairo0_best"][arm]["steps"]) for r in rows) / len(rows)
            ),
            3,
        )
        for arm in ("upstream", "fork", "upstream_gas", "fork_gas")
    }
    doc = {
        "description": "Cairo 0 baselines vs modern Cairo (bench/cairo0/README.md). Every figure "
        "below was produced by the command recorded next to it.",
        "runners": {
            "cairo0": "cairo-lang 0.14.0.1 (PyPI) Python VM, layout starknet_with_keccak, non-proof mode",
            "upstream": "cairo-lang =2.19.6 crates, SierraCasmRunner (runner/src/main.rs)",
            "fork": f"starknet-innovation/cairo at {FORK_REV} (Cargo version 2.22.0), same runner source",
            "gas": "upstream/fork: no gas (skip_auto_withdraw_gas, cfg gas=disabled); *_gas: "
            f"available gas {GAS} with automatic withdraw_gas",
        },
        "total_steps": totals,
        "geomean_step_ratio_vs_cairo0_best": geomean,
        "rows": rows,
    }
    (HERE / "results.json").write_text(json.dumps(doc, indent=2) + "\n")
    print(table(rows, totals, geomean))
    print()
    print(gas_table(rows))


def gas_table(rows):
    lines = [
        "| workload | Cairo 0 best | upstream+gas | fork+gas | upstream+gas / Cairo 0 | fork+gas / Cairo 0 |",
        "|---|---:|---:|---:|---:|---:|",
    ]
    for r in rows:
        c0 = r["cairo0"][r["cairo0_best_variant"]]["steps"]
        up, fk = r["upstream_gas"], r["fork_gas"]
        lines.append(
            f"| {r['workload']} | {c0} | {up['steps']} / {up['builtins'].get('range_check_builtin', 0)} "
            f"| {fk['steps']} / {fk['builtins'].get('range_check_builtin', 0)} "
            f"| {ratio(up['steps'], c0)} | {ratio(fk['steps'], c0)} |"
        )
    return "\n".join(lines)


def table(rows, totals, geomean):
    def rc(res):
        return res["builtins"].get("range_check_builtin", 0)

    lines = [
        "| workload | Cairo 0 best (variant) | upstream 2.19.6 | fork | upstream / Cairo 0 | fork / Cairo 0 |",
        "|---|---:|---:|---:|---:|---:|",
    ]
    for r in rows:
        c0 = r["cairo0"][r["cairo0_best_variant"]]
        up, fk = r["upstream"], r["fork"]
        lines.append(
            f"| {r['workload']} | {c0['steps']} / {rc(c0)} / {c0['memory_holes']} / {c0['bytecode_len']}"
            f" ({r['cairo0_best_variant']}) "
            f"| {up['steps']} / {rc(up)} / {up['memory_holes']} / {up['bytecode_len']} "
            f"| {fk['steps']} / {rc(fk)} / {fk['memory_holes']} / {fk['bytecode_len']} "
            f"| {ratio(up['steps'], c0['steps'])} | {ratio(fk['steps'], c0['steps'])} |"
        )
    lines.append(
        f"| **total steps** | {totals['cairo0_best']} | {totals['upstream']} | {totals['fork']} "
        f"| {ratio(totals['upstream'], totals['cairo0_best'])} | {ratio(totals['fork'], totals['cairo0_best'])} |"
    )
    lines.append(f"| **geomean of ratios** | | | | {geomean['upstream']} | {geomean['fork']} |")
    return "\n".join(lines)


if __name__ == "__main__":
    main()
