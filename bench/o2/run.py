"""O2 pilot scoreboard (path C, ADR 0010): the bench/o1 workloads with runtime inputs, on
upstream 2.22.0, the starknet-innovation fork, O1 (hc-opt, then upstream), O2 (hc-opt, upstream's
CASM for O1's Sierra, then hc-o2) and the strongest Cairo 0 variant.

Usage (from the repository root):  python3 -I bench/o2/run.py
Environment (the upstream binaries default to `make runners` output):
  O1_RUN, O1_RUN_FORK  the bench/o1 runners (upstream cairo-lang =2.22.0, and the fork)
  O2_RUN       o2-run built from bench/o2/runner (cairo-lang =2.22.0)
  HC_OPT, HC_O2        hc-opt and hc-o2 (cabal list-bin in hs/ when unset)
  C0_PYTHON    Python of the isolated venv with cairo-lang 0.14.0.1 (Cairo 0)
  UPSTREAM_CORELIB, FORK_CORELIB   matching corelib/src directories
  O2_WORK      scratch directory

O2 CASM runs under upstream's own entry wrapper, hint processor and VM (`o2-run run --casm`); the
Sierra program only supplies `main`'s signature. The script aborts unless, for every workload and
every input of its differential set (zero-trip, one-trip, a panic path for div12289), every O2
variant returns exactly the upstream build's status and values, and unless `o2-run run` without
`--casm` reproduces `o1-run run` on O1's Sierra (same lowering, same VM, same steps).
"""

import hashlib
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
O2_RUN = os.environ.get("O2_RUN", str(RUNNERS / "o2-run"))
HC_OPT = os.environ.get("HC_OPT", "")
HC_O2 = os.environ.get("HC_O2", "")
HC_HS = os.environ.get("HC_HS", "")
HC_CHECK = os.environ.get("HC_CHECK", str(REPO / "checker/.lake/build/bin/hc-check"))
C0_PYTHON = os.environ.get("C0_PYTHON", sys.executable)
UPSTREAM_CORELIB = os.environ.get(
    "UPSTREAM_CORELIB", str(Path.home() / ".cache/hairy-cairo/cairo-2.22.0/corelib/src")
)
FORK_CORELIB = os.environ.get("FORK_CORELIB", str(REPO / "build/fork/corelib/src"))
WORK = Path(os.environ.get("O2_WORK", REPO / "build/o2/work"))
C0_RUN = REPO / "bench/o1/c0_run.py"
WORKLOADS_DIR = REPO / "bench/o1/workloads"
C0_DIR = REPO / "bench/o1/cairo0"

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

O1_ARGS = ["--range", "on", "--loop", "stores", "--no-gas"]
# hc-o2 variants: label -> arguments (ablations first, the full pass last). R4 = the rewrites
# added on r4/o2perf (O2-EXITDUP, O2-BOUND, O2-RANGE, O2-INLINE, O2-COPY, O2-PTR, O2-DEADRET); o2_r3 is the
# O2 of review 3 (every R4 rewrite off), o2_local adds the ones that need no inlining (EXITDUP,
# BOUND, RANGE), o2_checked is every rewrite hc-check casm-o2 accepts (no INLINE, RANGE,
# DEADRET), o2_range is o2 plus O2-RANGE, and o2 (the headline) is hc-o2's default: everything but
# O2-RANGE, which assumes the entry's caller passes a value of the declared type (review 4,
# finding 4: on a raw felt above it upstream returns an empty range where O2-RANGE runs on).
R4_OFF = ["--no-exit-dup", "--no-bound", "--no-inline", "--no-mid-copies", "--no-ptr", "--no-range", "--no-dead-ret"]
O2_VARIANTS = {
    "o2_rotate": ["--no-copies", "--no-iv", "--no-const", *R4_OFF],
    "o2_frame": ["--no-iv", "--no-const", *R4_OFF],
    "o2_noiv": ["--no-iv", *R4_OFF],
    "o2_r3": R4_OFF,
    "o2_local": ["--no-inline", "--no-mid-copies", "--no-ptr", "--no-dead-ret", "--range"],
    # every rewrite `hc-check casm-o2` has a rule for: O2-INLINE, O2-RANGE and O2-DEADRET off
    "o2_checked": ["--no-inline", "--no-range", "--no-dead-ret"],
    "o2_range": ["--range"],
    "o2": [],
}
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


def cabal_bin(target):
    env = dict(os.environ)
    if Path("/Library/Developer/CommandLineTools/usr/bin/ld").exists():
        env["DEVELOPER_DIR"] = "/Library/Developer/CommandLineTools"
    out = subprocess.run(["cabal", "list-bin", "--offline", target], cwd=REPO / "hs", capture_output=True, text=True, env=env)
    if out.returncode:
        raise RuntimeError(out.stderr)
    return out.stdout.strip()


def same(a, b):
    return (a["status"], a["values"]) == (b["status"], b["values"])


def checked_stages(name, o1, o2, o2_casm):
    """Check the base lowering and CASM rewrite as separate steps.

    Rotation can move a statement across a basic block and change its AP
    delta. A remapped list of instruction addresses can't certify that.
    Bind the complete base receipt to the actual O1 words, PCs and hints,
    then replay the optimizing checker against those same instructions.
    """
    hs = HC_HS or cabal_bin("hc-cli:exe:hc-hs")
    base = WORK / f"{name}.o1.casm.json"
    compiled = WORK / f"{name}.o1.hs.casm.json"
    assembled = WORK / f"{name}.o1.assembled.json"
    v1 = WORK / f"{name}.o1.hs.cert.json"
    lower = [hs, "compile", o1, "-o", compiled, "--target-cairo", "2.22.0", "--no-gas",
             "--cert-v1", v1, "--claims", "registry"]
    assemble = [O2_RUN, "artifact", base, "-o", assembled]
    for cmd in (lower, assemble):
        run(cmd, json_out=False)
    artifacts = [json.loads(p.read_bytes()) for p in (compiled, assembled)]
    for doc in artifacts:
        doc.pop("producer", None)
    if artifacts[0] != artifacts[1] or json.loads(v1.read_bytes())["upstream"] != "cairo-lang-2.22.0":
        raise RuntimeError(f"{name}: O1 IR and pinned certificate use different lowerings")
    check = [HC_CHECK, "sierra-casm-complete", o1, compiled, v1, "--no-gas", "--json"]
    receipt = json.loads(run(check, json_out=False))
    def digest(path):
        return hashlib.sha256(path.read_bytes()).hexdigest()
    if not isinstance(receipt.get("proof_scopes"), dict) or receipt.get("kernel") is not True or receipt != {
            "format": "hc-check/sierra-casm/v1", "scope": "complete", "mode": "unmetered",
            "kernel": True, "proof_scopes": receipt["proof_scopes"],
            "sierra_sha256": digest(o1), "casm_sha256": digest(compiled),
            "certificate_sha256": digest(v1)}:
        raise RuntimeError(f"{name}: O1 proof receipt did not validate")
    proof = WORK / f"{name}.o2.cert.json"
    replay = [HC_CHECK, "casm-o2", base, o2_casm, proof]
    verdict = run(replay, json_out=False)
    prefix = f"{proof}: accepted: casm-o2, "
    if not verdict.startswith(prefix):
        raise RuntimeError(f"{name}: rewrite checker did not accept the final O2 CASM")
    repeated = WORK / f"{name}.o2.repeat.casm.json"
    repeat = [o2, base, "--sierra", o1, "-o", repeated, "--cert",
              WORK / f"{name}.o2.repeat.cert.json", "--checker", HC_CHECK]
    run(repeat, json_out=False)
    if repeated.read_bytes() != o2_casm.read_bytes():
        raise RuntimeError(f"{name}: hc-o2 is not deterministic")
    return {"status": "checked", "stage": "o1", "scope": "complete",
            "receipt": receipt, "rewrite": verdict[len(prefix):].strip(),
            "commands": [show(c) for c in (lower, assemble, check, replay, repeat)]}


def main():
    if run([O1_RUN, "--version"], json_out=False).strip() != "o1-run 2.22.0":
        raise RuntimeError("expected the Cairo 2.22.0 o1-run binary from make runners")
    if run([O2_RUN, "--version"], json_out=False).strip() != "o2-run 2.22.0":
        raise RuntimeError("expected the Cairo 2.22.0 o2-run binary from make runners")
    WORK.mkdir(parents=True, exist_ok=True)
    opt = HC_OPT or cabal_bin("hc-opt:exe:hc-opt")
    o2 = HC_O2 or cabal_bin("hc-opt:exe:hc-o2")
    rows = []
    for name, (n, diff_inputs, c0_variants) in WORKLOADS.items():
        print(name, file=sys.stderr)
        src = WORKLOADS_DIR / f"{name}.cairo"
        base = WORK / f"{name}.sierra.json"
        fork = WORK / f"{name}.fork.sierra.json"
        o1 = WORK / f"{name}.o1.sierra.json"
        o1_casm = WORK / f"{name}.o1.casm.json"
        run([O1_RUN, "sierra", src, "--corelib", UPSTREAM_CORELIB, "-o", base], json_out=False)
        run([O1_RUN_FORK, "sierra", src, "--corelib", FORK_CORELIB, "-o", fork], json_out=False)
        run([opt, base, "-o", o1, "--cert", WORK / f"{name}.o1.cert.json", *O1_ARGS], json_out=False)
        run([O2_RUN, "casm", o1, "-o", o1_casm], json_out=False)
        reports = {}
        for label, args in O2_VARIANTS.items():
            out = WORK / f"{name}.{label}.casm.json"
            cert = WORK / f"{name}.{label}.cert.json"
            # certified or refused (Hairy L6): hc-o2 emits only what hc-check casm-o2 accepts;
            # a function whose rewrite is rejected stays upstream's (or a weaker accepted rewrite)
            cmd = [o2, o1_casm, "-o", out, "--cert", cert, "--sierra", o1, "--checker", HC_CHECK, *args]
            report = json.loads(run(cmd, json_out=False).strip().splitlines()[-1])
            certificate = json.loads(cert.read_text())
            if report["status"] != "ACCEPTED" or certificate["gate"]["verdict"] != "accepted":
                raise RuntimeError(f"{name} {label}: hc-o2 output not accepted by hc-check casm-o2")
            reports[label] = {
                "command": show(cmd),
                "certificate": {"format": certificate["format"], "status": certificate["status"]},
                "gate": {"accepted": certificate["gate"]["accepted"],
                         "rejected": [r["function"] for r in certificate["gate"]["rejected"]]},
                "loops": [
                    {"function": lp["function"], "applied": lp["applied"]}
                    | ({"reason": lp["reason"]} if not lp["applied"] else {
                        k: lp["witness"][k] for k in ("k_old", "k_new", "glue_cells", "rotated")
                    } | {
                        "induction_variable": lp["witness"]["induction_variable"] is not None,
                        "affine": bool(lp["witness"]["induction_variable"] and lp["witness"]["induction_variable"]["affine"]),
                        "deleted_pushes": len(lp["witness"]["deleted_pushes"]),
                    })
                    for lp in report["loops"]
                ],
            }

        reports["o2"]["sierra_casm_v1"] = checked_stages(name, o1, o2, WORK / f"{name}.o2.casm.json")

        def o2_run(label, k):
            return run([O2_RUN, "run", o1, "--casm", WORK / f"{name}.{label}.casm.json", "--arg", k, "--label", f"hc-opt o1 + hc-o2 {label}"])

        arms = {
            "upstream": run([O1_RUN, "run", base, "--arg", n, "--label", "cairo-lang 2.22.0"]),
            "fork": run([O1_RUN_FORK, "run", fork, "--arg", n, "--label", "starknet-innovation/cairo 953a81e"]),
            "o1": run([O1_RUN, "run", o1, "--arg", n, "--label", "hc-opt o1 + cairo-lang 2.22.0"]),
        }
        runner_check = run([O2_RUN, "run", o1, "--arg", n])
        if (runner_check["steps"], runner_check["values"], runner_check["memory_holes"]) != (
            arms["o1"]["steps"], arms["o1"]["values"], arms["o1"]["memory_holes"]
        ):
            raise RuntimeError(f"{name}: o2-run on upstream's CASM differs from o1-run")
        for label in O2_VARIANTS:
            arms[label] = o2_run(label, n)
        expected = arms["upstream"]
        for label, res in arms.items():
            if not same(res, expected):
                raise RuntimeError(f"{name}/{label}: {res['status']} {res['values']} != {expected['values']}")
        paths = {}
        for k in diff_inputs:
            ref = run([O1_RUN, "run", base, "--arg", k])
            paths[str(k)] = {"status": ref["status"], "upstream": ref["steps"]}
            o1_res = run([O1_RUN, "run", o1, "--arg", k])
            if not same(o1_res, ref):
                raise RuntimeError(f"{name}/o1 n={k}: differs from upstream")
            paths[str(k)]["o1"] = o1_res["steps"]
            for label in O2_VARIANTS:
                res = o2_run(label, k)
                if not same(res, ref):
                    raise RuntimeError(f"{name}/{label} n={k}: {res['status']} {res['values']} != {ref['status']} {ref['values']}")
                paths[str(k)][label] = res["steps"]
        cairo0 = {v: run([C0_PYTHON, "-I", C0_RUN, C0_DIR / f"{v}.cairo", "--input", f"n={n}"]) for v in c0_variants}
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
                "hc_o2": reports,
                "differential_steps": paths,
                "ratios_vs_cairo0": {a: {m: ratio(metric(r, m), metric(c0, m)) for m in METRICS} for a, r in arms.items()},
                "ratios_vs_upstream": {
                    a: {m: ratio(metric(r, m), metric(arms["upstream"], m)) for m in METRICS} for a, r in arms.items()
                },
            }
        )
    arm_names = ["upstream", "fork", "o1", *O2_VARIANTS]
    geomean = {
        a: round(math.exp(sum(math.log(metric(r["arms"][a], "steps") / metric(r["cairo0"][r["cairo0_best_variant"]], "steps")) for r in rows) / len(rows)), 4)
        for a in arm_names
    }
    parity = {a: sum(1 for r in rows if r["ratios_vs_cairo0"][a]["steps"] <= 1.0) for a in arm_names}
    doc = {
        "description": "O2 pilot (bench/o2/README.md). Runtime inputs; unmetered (no gas); off-chain "
        "only (ADR 0010 path C). Every figure was produced by the command recorded next to it. "
        "Every o2* arm is hc-o2's certified-or-refuse output: hc-check casm-o2 accepted it (a function whose "
        "rewrite was rejected is upstream's, or a weaker accepted rewrite; see hc_o2.*.gate). casm-o2's lift "
        "(LIFT-1..7) is trusted, and hc-opt's O1 certificate is UNCHECKED: nothing here is certified end to end.",
        "runners": {
            "cairo0": "cairo-lang 0.14.0.1 Python VM, layout starknet_with_keccak, non-proof mode, program_input; "
            "steps, holes and builtins of the program with each serialize_word(x) replaced by a tempvar (no output I/O, "
            "as the modern arm returns its value to the runner; bench/o1/c0_run.py), values from the program as written",
            "upstream": "cairo-lang =2.22.0 crates (bench/o1/runner), SierraCasmRunner, ::main(runtime args)",
            "fork": "starknet-innovation/cairo 953a81e (2.22.0), same runner source (bench/o1/runner/fork)",
            "o1": "hc-opt --range on --loop stores on upstream's Sierra, then upstream 2.22.0 Sierra->CASM and VM",
            "o2*": "o1's Sierra lowered by upstream 2.22.0, CASM rewritten by hc-o2, run by o2-run (upstream entry wrapper, hint processor and VM)",
        },
        "geomean_step_ratio_vs_cairo0": geomean,
        "sierra_casm_v1": {r["workload"]: r["hc_o2"]["o2"]["sierra_casm_v1"] for r in rows},
        "workloads_at_step_parity": parity,
        "rows": rows,
    }
    (HERE / "results.json").write_text(json.dumps(doc, indent=2) + "\n")
    print(table(rows, arm_names, geomean, parity))
    print()
    print(paths_table(rows))


def cell(res):
    return f"{res['steps']} / {res['range_check']} / {res['memory_holes']} / {res['bytecode_len']}"


def table(rows, arm_names, geomean, parity):
    lines = [
        "| workload (n) | Cairo 0 best | upstream | fork | o1 | o2 | o2 / Cairo 0 | o2 / upstream | o2 / fork | o2 / o1 |",
        "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|",
    ]
    for r in rows:
        c0 = r["cairo0"][r["cairo0_best_variant"]]
        a = r["arms"]
        lines.append(
            f"| {r['workload']} ({r['input']['n']}) | {cell(c0)} | {cell(a['upstream'])} | {cell(a['fork'])} "
            f"| {cell(a['o1'])} | {cell(a['o2'])} | {r['ratios_vs_cairo0']['o2']['steps']} "
            f"| {r['ratios_vs_upstream']['o2']['steps']} | {ratio(a['o2']['steps'], a['fork']['steps'])} "
            f"| {ratio(a['o2']['steps'], a['o1']['steps'])} |"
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
    labels = ["o1", *O2_VARIANTS]
    lines = ["| workload | n | status | upstream | " + " | ".join(labels) + " |", "|---|---:|---|---:|" + "---:|" * len(labels)]
    for r in rows:
        for k, p in r["differential_steps"].items():
            lines.append(f"| {r['workload']} | {k} | {p['status']} | {p['upstream']} | " + " | ".join(str(p[v]) for v in labels) + " |")
    return "\n".join(lines)


if __name__ == "__main__":
    main()
