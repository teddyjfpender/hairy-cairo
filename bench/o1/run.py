"""O1 parity pilot scoreboard: modern Cairo with runtime inputs on upstream 2.22.0, the
starknet-innovation fork, and upstream after hc-opt (O1-LOOP, O1-RANGE), against Cairo 0.

Usage (from the repository root):  python3 -I bench/o1/run.py
Environment (the upstream binaries default to `make runners` output):
  O1_RUN        o1-run built from bench/o1/runner (cairo-lang =2.22.0)
  O1_RUN_FORK   o1-run-fork built from bench/o1/runner/fork (starknet-innovation/cairo)
  HC_OPT        the hc-opt executable (cabal list-bin hc-opt:exe:hc-opt in hs/)
  HC_ORACLE     hc-oracle (rs/target/release), passed to hc-opt --lower-with in the metered arm
                so an output upstream does not lower is refused rather than scored (`hc-oracle
                casm` computes gas metadata, so it cannot lower the unmetered arm; there o1-run
                lowers every output and the run fails if upstream rejects it)
  C0_PYTHON     Python of the isolated venv with cairo-lang 0.14.0.1 (Cairo 0)
  UPSTREAM_CORELIB, FORK_CORELIB   matching corelib/src directories
  O1_WORK       scratch directory for Sierra, optimised Sierra and certificates

Every optimised program is lowered by the unmodified upstream Sierra->CASM compiler and run on
upstream's VM. The script aborts unless, for every workload and every input in its differential
set (including the zero-trip and failure paths), every hc-opt variant returns exactly the
upstream build's status and values, and every Cairo 0 variant returns the scoreboard outputs.
"""

import json
import math
import os
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parent.parent
RUNNERS = REPO / "build/runners/release"
O1_RUN = os.environ.get("O1_RUN", str(RUNNERS / "o1-run"))
O1_RUN_FORK = os.environ.get("O1_RUN_FORK", str(RUNNERS / "o1-run-fork"))
HC_OPT = os.environ.get("HC_OPT", "")
HC_ORACLE = os.environ.get("HC_ORACLE", str(REPO / "rs/target/release/hc-oracle"))
C0_PYTHON = os.environ.get("C0_PYTHON", sys.executable)
UPSTREAM_CORELIB = os.environ.get(
    "UPSTREAM_CORELIB", str(Path.home() / ".cache/hairy-cairo/cairo-2.22.0/corelib/src")
)
FORK_CORELIB = os.environ.get("FORK_CORELIB", str(REPO / "build/fork/corelib/src"))
WORK = Path(os.environ.get("O1_WORK", REPO / "build/o1/work"))

# workload -> scoreboard input n, differential inputs, Cairo 0 variants (bench/o1/cairo0/).
WORKLOADS = {
    "felt_loop": (1000, [0, 1, 2, 7, 64], ["felt_loop_affine"]),
    "fib": (1000, [0, 1, 2, 7, 64], ["fib_ap3"]),
    "recurrence": (256, [0, 1, 2, 7, 64], ["recurrence_expert", "recurrence_loop"]),
    "u128_checked": (300, [0, 1, 2, 7, 64], ["u128_checked", "u128_checked_loop", "u128_checked_inline"]),
    # n = 257 overflows u32 in 16777213 * i + 12345: the failure path.
    "div12289": (256, [0, 1, 2, 7, 257], ["div12289_expert", "div12289_loop"]),
    "pedersen_chain": (64, [0, 1, 2, 7], ["pedersen_chain_expert"]),
    "poseidon_chain": (64, [0, 1, 2, 7], ["poseidon_chain_expert"]),
}

# hc-opt variants: label -> arguments.
VARIANTS = {
    "o1_loop": ["--range", "off", "--loop", "stores"],
    "o1_range": ["--range", "on", "--loop", "off"],
    "o1": ["--range", "on", "--loop", "stores"],
    "o1_peel": ["--range", "on", "--loop", "peel"],
}
GAS = 10**12
METRICS = ("steps", "range_check", "memory_holes", "bytecode_len")


def show(cmd):
    """The command as recorded: repository paths relative, the home directory as ~."""
    return " ".join(map(str, cmd)).replace(f"{REPO}/", "").replace(str(Path.home()), "~")


def run(cmd, *, json_out=True):
    out = subprocess.run([str(c) for c in cmd], cwd=REPO, capture_output=True, text=True)
    if out.returncode:
        raise RuntimeError(f"{' '.join(map(str, cmd))} failed ({out.returncode}):\n{out.stderr[-3000:]}")
    if not json_out:
        return out.stdout
    result = json.loads(out.stdout.strip().splitlines()[-1])
    result["command"] = show(cmd)
    return result


def metric(res, m):
    return res["builtins"].get("range_check_builtin", 0) if m == "range_check" else res[m]


def ratio(a, b):
    return round(a / b, 3) if b else None


def shape(res):
    return {m: metric(res, m) for m in METRICS} | {"builtins": res["builtins"]}


def hc_opt():
    if HC_OPT:
        return HC_OPT
    env = dict(os.environ)
    if Path("/Library/Developer/CommandLineTools/usr/bin/ld").exists():
        env["DEVELOPER_DIR"] = "/Library/Developer/CommandLineTools"
    out = subprocess.run(
        ["cabal", "list-bin", "--offline", "hc-opt:exe:hc-opt"], cwd=REPO / "hs", capture_output=True, text=True, env=env
    )
    if out.returncode:
        raise RuntimeError(out.stderr)
    return out.stdout.strip()


def main():
    if run([O1_RUN, "--version"], json_out=False).strip() != "o1-run 2.22.0":
        raise RuntimeError("expected the Cairo 2.22.0 o1-run binary from make runners")
    if run([HC_ORACLE, "version"], json_out=False).strip() != "cairo-lang 2.22.0":
        raise RuntimeError("expected the Cairo 2.22.0 hc-oracle binary")
    WORK.mkdir(parents=True, exist_ok=True)
    opt = hc_opt()
    rows = []
    for name, (n, diff_inputs, c0_variants) in WORKLOADS.items():
        print(name, file=sys.stderr)
        src = HERE / "workloads" / f"{name}.cairo"
        base = WORK / f"{name}.sierra.json"
        fork = WORK / f"{name}.fork.sierra.json"
        run([O1_RUN, "sierra", src, "--corelib", UPSTREAM_CORELIB, "-o", base, "--text", WORK / f"{name}.sierra"], json_out=False)
        run([O1_RUN_FORK, "sierra", src, "--corelib", FORK_CORELIB, "-o", fork], json_out=False)
        arms = {
            "upstream": run([O1_RUN, "run", base, "--arg", n, "--label", "cairo-lang 2.22.0"]),
            "fork": run([O1_RUN_FORK, "run", fork, "--arg", n, "--label", "starknet-innovation/cairo 953a81e"]),
        }
        reports = {}
        for label, args in VARIANTS.items():
            out = WORK / f"{name}.{label}.sierra.json"
            cert = WORK / f"{name}.{label}.cert.json"
            report = json.loads(run([opt, base, "-o", out, "--cert", cert, *args], json_out=False).strip().splitlines()[-1])
            certificate = json.loads(cert.read_text())
            report["certificate"] = {
                "format": certificate["format"],
                "status": certificate["status"],
                "gas_relation": certificate["gas_relation"]["relation"],
                "obligations": sorted({o["rule"] for o in certificate["obligations"]}),
            }
            report["command"] = show([opt, base, "-o", out, "--cert", cert, *args])
            reports[label] = report
            arms[label] = run([O1_RUN, "run", out, "--arg", n, "--label", f"hc-opt {label} + cairo-lang 2.22.0"])
        expected = arms["upstream"]
        for label, res in arms.items():
            if (res["status"], res["values"]) != (expected["status"], expected["values"]):
                raise RuntimeError(f"{name}/{label}: {res['status']} {res['values']} != {expected['values']}")
        # Differential runs, including the zero-trip and failure paths: identical status and values.
        paths = {}
        for k in diff_inputs:
            ref = run([O1_RUN, "run", base, "--arg", k])
            paths[str(k)] = {"status": ref["status"], "upstream": ref["steps"]}
            for label in VARIANTS:
                res = run([O1_RUN, "run", WORK / f"{name}.{label}.sierra.json", "--arg", k])
                if (res["status"], res["values"]) != (ref["status"], ref["values"]):
                    raise RuntimeError(f"{name}/{label} n={k}: {res['status']} {res['values']} != {ref['status']} {ref['values']}")
                paths[str(k)][label] = res["steps"]
        # Metered arm (--allow-metered): upstream's gas solver re-costs the rewritten program.
        # The run must agree in status and values; gas consumed is recorded against the relation
        # the certificate claims (gas-monotone for peel; gas-excess, no bound, for entry stores).
        gas_src = WORK / f"{name}.gas.sierra.json"
        run([O1_RUN, "sierra", src, "--corelib", UPSTREAM_CORELIB, "--gas", "-o", gas_src], json_out=False)
        gas_ref = run([O1_RUN, "run", gas_src, "--arg", n, "--available-gas", GAS])
        metered = {"upstream": shape(gas_ref) | {"gas_consumed": gas_ref["gas_consumed"], "command": gas_ref["command"]}}
        for label, args in (("o1", VARIANTS["o1"]), ("o1_peel", VARIANTS["o1_peel"])):
            out = WORK / f"{name}.gas.{label}.sierra.json"
            cert = WORK / f"{name}.gas.{label}.cert.json"
            run([opt, gas_src, "-o", out, "--cert", cert, *args, "--allow-metered", "--lower-with", HC_ORACLE], json_out=False)
            res = run([O1_RUN, "run", out, "--arg", n, "--available-gas", GAS])
            if (res["status"], res["values"]) != (gas_ref["status"], gas_ref["values"]):
                raise RuntimeError(f"{name}/metered {label}: {res['status']} {res['values']} != {gas_ref['values']}")
            relation = json.loads(cert.read_text())["gas_relation"]["relation"]
            metered[label] = shape(res) | {
                "gas_consumed": res["gas_consumed"],
                "certificate_gas_relation": relation,
                "gas_not_above_upstream": int(res["gas_consumed"]) <= int(gas_ref["gas_consumed"]),
                "command": res["command"],
            }
        cairo0 = {v: run([C0_PYTHON, "-I", HERE / "c0_run.py", HERE / "cairo0" / f"{v}.cairo", "--input", f"n={n}"]) for v in c0_variants}
        for v, res in cairo0.items():
            if res["values"] != expected["values"]:
                raise RuntimeError(f"{name}/cairo0 {v}: {res['values']} != {expected['values']}")
        best = min(cairo0, key=lambda v: (cairo0[v]["steps"], v))
        c0 = cairo0[best]
        rows.append(
            {
                "workload": name,
                "input": {"n": n},
                "outputs": expected["values"],
                "cairo0_best_variant": best,
                "cairo0": {v: shape(r) | {k: r[k] for k in ("output_io", "steps_with_io") if k in r} | {"command": r["command"]} for v, r in cairo0.items()},
                "arms": {a: shape(r) | {"command": r["command"]} for a, r in arms.items()},
                "hc_opt": reports,
                "differential_steps": paths,
                "metered": metered,
                "ratios_vs_cairo0": {
                    a: {m: ratio(metric(r, m), metric(c0, m)) for m in METRICS} for a, r in arms.items()
                },
                "ratios_vs_upstream": {
                    a: {m: ratio(metric(r, m), metric(arms["upstream"], m)) for m in METRICS} for a, r in arms.items()
                },
            }
        )
    arm_names = ["upstream", "fork", *VARIANTS]
    geomean = {
        a: round(math.exp(sum(math.log(r["ratios_vs_cairo0"][a]["steps"]) for r in rows) / len(rows)), 3)
        for a in arm_names
    }
    parity = {a: sum(1 for r in rows if r["ratios_vs_cairo0"][a]["steps"] <= 1.0) for a in arm_names}
    doc = {
        "description": "O1 parity pilot (bench/o1/README.md). Runtime inputs; unmetered (no gas). "
        "Every figure was produced by the command recorded next to it. hc-opt certificates are "
        "UNCHECKED: nothing here is certified.",
        "runners": {
            "cairo0": "cairo-lang 0.14.0.1 Python VM, layout starknet_with_keccak, non-proof mode, program_input; "
            "steps exclude output I/O (each serialize_word(x) replaced by a tempvar; bench/o1/c0_run.py), values as written",
            "upstream": "cairo-lang =2.22.0 crates (bench/o1/runner), SierraCasmRunner, ::main(runtime args)",
            "fork": "starknet-innovation/cairo 953a81e (2.22.0), same runner source (bench/o1/runner/fork)",
            "o1*": "hc-opt on upstream's Sierra, then upstream 2.22.0 Sierra->CASM and VM",
        },
        "geomean_step_ratio_vs_cairo0": geomean,
        "workloads_at_step_parity": parity,
        "rows": rows,
    }
    (HERE / "results.json").write_text(json.dumps(doc, indent=2) + "\n")
    print(table(rows, arm_names, geomean, parity))
    print()
    print(paths_table(rows))
    print()
    print(metered_table(rows))


def cell(res):
    return f"{res['steps']} / {res['range_check']} / {res['memory_holes']} / {res['bytecode_len']}"


def table(rows, arm_names, geomean, parity):
    lines = [
        "| workload (n) | Cairo 0 best | upstream | fork | o1 (loop+range) | o1 / Cairo 0 | o1 / upstream | o1 / fork |",
        "|---|---:|---:|---:|---:|---:|---:|---:|",
    ]
    for r in rows:
        c0 = r["cairo0"][r["cairo0_best_variant"]]
        a = r["arms"]
        lines.append(
            f"| {r['workload']} ({r['input']['n']}) | {cell(c0)} | {cell(a['upstream'])} | {cell(a['fork'])} "
            f"| {cell(a['o1'])} | {r['ratios_vs_cairo0']['o1']['steps']} "
            f"| {r['ratios_vs_upstream']['o1']['steps']} | {ratio(a['o1']['steps'], a['fork']['steps'])} |"
        )
    lines.append("")
    lines.append("| steps ratio vs Cairo 0 | " + " | ".join(arm_names) + " |")
    lines.append("|---|" + "---:|" * len(arm_names))
    for r in rows:
        lines.append(f"| {r['workload']} | " + " | ".join(str(r["ratios_vs_cairo0"][a]["steps"]) for a in arm_names) + " |")
    lines.append("| **geomean** | " + " | ".join(f"**{geomean[a]}**" for a in arm_names) + " |")
    lines.append("| at parity (<= 1.00) | " + " | ".join(str(parity[a]) for a in arm_names) + " |")
    return "\n".join(lines)


def paths_table(rows):
    lines = ["| workload | n | status | upstream | " + " | ".join(VARIANTS) + " |", "|---|---:|---|---:|" + "---:|" * len(VARIANTS)]
    for r in rows:
        for k, p in r["differential_steps"].items():
            lines.append(f"| {r['workload']} | {k} | {p['status']} | {p['upstream']} | " + " | ".join(str(p[v]) for v in VARIANTS) + " |")
    return "\n".join(lines)


def metered_table(rows):
    lines = [
        "| workload (n) | upstream steps / gas | o1 steps / gas (relation) | o1_peel steps / gas (relation) |",
        "|---|---:|---:|---:|",
    ]
    for r in rows:
        m = r["metered"]
        f = lambda a: f"{m[a]['steps']} / {m[a]['gas_consumed']}" + (
            f" ({m[a]['certificate_gas_relation']})" if "certificate_gas_relation" in m[a] else ""
        )
        lines.append(f"| {r['workload']} ({r['input']['n']}) | {f('upstream')} | {f('o1')} | {f('o1_peel')} |")
    return "\n".join(lines)


if __name__ == "__main__":
    main()
