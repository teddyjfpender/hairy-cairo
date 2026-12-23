"""Review 3 counterexamples (adversarial review of main 66dd4c1, the m1c/o2 integration).

Each section reproduces one finding and counts it as *standing* while it reproduces; the runner
exits 1 if any stands. All three are fixed, so `make conform` runs it as a regression test
(B and C run when O2_RUN / C0_PYTHON are set, and are skipped otherwise). Run it after
`make rs hs lean`:

    python3 -I conformance/forgeries/review3/run.py --only A
    O2_RUN=<o2-run from bench/o2/runner> python3 -I conformance/forgeries/review3/run.py --only AB
    O2_RUN=... C0_PYTHON=<venv python with cairo-lang 0.14.0.1> python3 -I conformance/forgeries/review3/run.py

A  hc-check's certificate mode takes upstream's gas metadata from the certificate's own
   `inputs.meta`: a forged `withdraw_gas` charge (review 2's loop_sum undercharge, registry-claimed)
   is accepted when the certificate names a metadata file that agrees with the forgery. The same
   triple is rejected with upstream's metadata (control).
B  hc-o2's affine accumulator rewrite (OBL-O2-AFFINE) miscompiles a loop whose body reads the
   *new* accumulator value (`y = y + x` / `y = y * x` after `x = x * 3 + i`): the loop carries
   `w = x + c`, so the later reader sees `x + c`. Inputs: o2/*.o1.{sierra,casm}.json, written by
   `o2-run casm` from the O1 Sierra (`hc-opt --range on --loop stores`) of o2/*.cairo. The
   reference is upstream's own CASM for the same O1 Sierra (`o2-run run` without `--casm`).
C  The O2 scoreboard's "strongest Cairo 0 variant" for recurrence and u128_checked is a
   call-per-iteration recursion; the same computation as a Cairo 0 `jmp` loop (cairo0/, same
   range checks, same kernel call for u128_checked) takes fewer steps than O2.
"""

from __future__ import annotations

import argparse
import importlib.util
import json
import math
import os
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
sys.path.insert(0, str(HERE.parent / "review2"))
import review_pins as pins  # noqa: E402

CORPUS = REPO / "build" / "targets" / pins.UPSTREAM_VERSION / "corpus"


def review2():
    spec = importlib.util.spec_from_file_location("review2_run", REPO / "conformance/forgeries/review2/run.py")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def hs_bin(target: str) -> str:
    env = dict(os.environ)
    if Path("/Library/Developer/CommandLineTools/usr/bin/ld").exists():
        env["DEVELOPER_DIR"] = "/Library/Developer/CommandLineTools"
    out = subprocess.run(["cabal", "list-bin", "--offline", target], cwd=REPO / "hs",
                         capture_output=True, text=True, env=env, check=True)
    return out.stdout.strip()


# --------------------------------------------------------------------------------------------
# A: the certificate chooses its own semantics through inputs.meta


def section_a(scratch: Path) -> int:
    r2 = review2()
    tools = r2.Tools()
    pins.require_release(tools.hc_oracle, CORPUS)
    recipe = json.loads((REPO / "conformance/forgeries/review2/recipes/f-gas/loop_sum.withdraw-gas-undercharge.json")
                        .read_text())
    case = recipe["case"]
    sierra = json.loads((CORPUS / case / "program.sierra.json").read_text())
    casm = json.loads((CORPUS / case / "program.casm.json").read_text())
    cert = r2.oracle_cert(tools, case, scratch)
    # the recipe's set-cert edits are the registry claims (review2 Forge), then the forgery
    for e in recipe["edits"]:
        if e["op"] == "set-word":
            casm["bytecode"][e["pc"]] = e["to"]
        elif e["op"] == "set-hint":
            next(p for p in casm["instructions"] if p["pc"] == e["pc"])["hints"][e["index"]] = e["to"]
        elif e["op"] == "set-cert":
            r2.ptr_set(cert, e["pointer"], e["from"], e["to"])
    d = scratch / "A"
    d.mkdir(parents=True, exist_ok=True)
    (d / "program.sierra.json").write_text((CORPUS / case / "program.sierra.json").read_text())
    (d / "casm.json").write_text(json.dumps(casm))
    upstream = json.loads(r2.gas_meta(tools, case, scratch).read_text())
    forged = json.loads(json.dumps(upstream))
    rows = [g for g in forged["gas"] if g["statement"] == 40]
    assert rows and rows[0]["amount"] == 1840, rows
    rows[0]["amount"] = 1
    (d / "meta.forged.json").write_text(json.dumps(forged))
    (d / "meta.upstream.json").write_text(json.dumps(upstream))
    standing = 0
    print("A  certificate-named metadata (loop_sum statement 40, withdraw_gas charges 1, not 1840):")
    for meta in ("meta.forged.json", "meta.upstream.json"):
        c = dict(cert)
        c["inputs"] = {"sierra": "program.sierra.json", "casm": "casm.json", "meta": meta}
        path = d / f"cert.{meta.split('.')[1]}.json"
        path.write_text(r2.canonical(c))
        p = subprocess.run([tools.hc_check, str(path)], capture_output=True, text=True)
        out = (p.stdout + p.stderr).strip().splitlines()[-1].split(": ", 1)[-1]
        ok = p.returncode == 1 and "inputs.meta:" in out and "verifier's input" in out
        standing += not ok
        print(f"   {'control ok' if ok else 'CONTROL BAD'}: hc-check {path.name} (inputs.meta = {meta}): "
              f"exit {p.returncode}: {out[:140]}")
    # After the fix: the verifier supplies the metadata. The forgery (no inputs.meta) must be
    # rejected with upstream's (--meta) for the gas reason; with the forged file it is accepted,
    # which is the trusted-input assumption made explicit, not a finding.
    c = dict(cert)
    c["inputs"] = {"sierra": "program.sierra.json", "casm": "casm.json"}
    path = d / "cert.json"
    path.write_text(r2.canonical(c))
    p = subprocess.run([tools.hc_check, "--meta", str(d / "meta.upstream.json"), str(path)], capture_output=True, text=True)
    out = (p.stdout + p.stderr).strip().splitlines()[-1].split(": ", 1)[-1]
    hit = p.returncode != 1 or not all(s in out for s in ("OBL-GLUE-INSTANCE", "statement 40", "withdraw_gas"))
    standing += hit
    print(f"   {'STANDING' if hit else 'fixed   '}: hc-check --meta <upstream> cert.json: exit {p.returncode}: {out[:140]}")
    p = subprocess.run([tools.hc_check, "--meta", str(d / "meta.forged.json"), str(path)], capture_output=True, text=True)
    out = (p.stdout + p.stderr).strip()
    ok = p.returncode == 0 and ": accepted:" in out
    standing += not ok
    detail = out.split(": ", 1)[-1][:140]
    print(f"   {'control ok' if ok else 'CONTROL BAD'}: hc-check --meta <forged> cert.json: exit {p.returncode}: {detail}")
    return standing


# --------------------------------------------------------------------------------------------
# B: hc-o2 affine miscompile


def o2_run(o2run: str, *args) -> dict:
    p = subprocess.run([o2run, "run", *map(str, args)], capture_output=True, text=True)
    if p.returncode:
        raise SystemExit(f"{o2run} failed on {args} ({p.returncode}): {p.stderr.strip()[-400:]}")
    outcome = json.loads(p.stdout.strip().splitlines()[-1])
    if outcome["status"] != "success" or not isinstance(outcome["values"], list) or not outcome["values"]:
        raise SystemExit(f"Unexpected result from {o2run} on {args}: {outcome}")
    return outcome


def section_b(scratch: Path) -> int:
    o2run = os.environ.get("O2_RUN")
    if not o2run:
        print("B  skipped: set O2_RUN")
        return 0
    pins.require_runner(o2run, "o2-run")
    hc_o2 = hs_bin("hc-opt:exe:hc-o2")
    standing = 0
    print("B  hc-o2 (all rewrites) against upstream's CASM for the same O1 Sierra:")
    for name in ("two_acc", "acc_mul2"):
        sierra = HERE / "o2" / f"{name}.o1.sierra.json"
        out = scratch / f"{name}.o2.casm.json"
        p = subprocess.run([hc_o2, "--unchecked", HERE / "o2" / f"{name}.o1.casm.json", "-o", out, "--cert",
                            scratch / f"{name}.o2.cert.json", "--sierra", sierra], capture_output=True, text=True)
        if p.returncode == 3:
            print(f"   {name}: hc-o2 refused ({p.stderr.strip()[-120:]}): fixed")
            continue
        p.check_returncode()
        loops = json.loads(p.stdout.strip().splitlines()[-1])["loops"]
        affine = any(lp["applied"] and (lp["witness"]["induction_variable"] or {}).get("affine") for lp in loops)
        diffs = []
        for n in range(0, 6):
            ref = o2_run(o2run, sierra, "--arg", n)
            got = o2_run(o2run, sierra, "--casm", out, "--arg", n)
            if (ref["status"], ref["values"]) != (got["status"], got["values"]):
                diffs.append((n, ref["values"], got["values"]))
        standing += bool(diffs)
        print(f"   {'STANDING' if diffs else 'fixed   '}: {name} (affine applied: {affine}): "
              f"{len(diffs)} of 6 inputs differ")
        for n, a, b in diffs[:2]:
            print(f"      n={n}: upstream {a}, O2 {b}")
    return standing


# --------------------------------------------------------------------------------------------
# C: weak Cairo 0 baselines


def section_c(scratch: Path) -> int:
    py = os.environ.get("C0_PYTHON")
    if not py:
        print("C  skipped: set C0_PYTHON")
        return 0
    pins.require_cairo0(py)
    results = json.loads((REPO / "bench/o2/results.json").read_text())
    rows = {r["workload"]: r for r in results["rows"]}
    loops = {"recurrence": "recurrence_loop", "u128_checked": "u128_checked_loop"}
    c0 = {w: r["cairo0"][r["cairo0_best_variant"]]["steps"] for w, r in rows.items()}
    o2 = {w: r["arms"]["o2"]["steps"] for w, r in rows.items()}
    standing = 0
    print("C  Cairo 0 jmp loops against bench/o2's strongest Cairo 0 variant (steps at the scoreboard n):")
    for w, f in loops.items():
        n = rows[w]["input"]["n"]
        p = subprocess.run([py, "-I", REPO / "bench/o1/c0_run.py", HERE / "cairo0" / f"{f}.cairo", "--input", f"n={n}"],
                           capture_output=True, text=True, check=True)
        res = json.loads(p.stdout.strip().splitlines()[-1])
        assert res["values"] == rows[w]["outputs"], (res["values"], rows[w]["outputs"])
        hit = res["steps"] < c0[w]  # the committed "strongest" variant is not the strongest
        standing += hit
        print(f"   {'STANDING' if hit else 'fixed   '}: {w} n={n}: {f} {res['steps']} steps "
              f"({res['builtins'].get('range_check_builtin', 0)} rc), committed best {c0[w]}, O2 {o2[w]}: "
              f"O2/Cairo0 {o2[w] / c0[w]:.3f} -> {o2[w] / res['steps']:.3f}")
        c0[w] = min(c0[w], res["steps"])
    g = math.exp(sum(math.log(o2[w] / c0[w]) for w in o2) / len(o2))
    parity = sum(1 for w in o2 if round(o2[w] / c0[w], 3) <= 1.0)
    print(f"   O2 steps geomean vs Cairo 0 with these baselines: {g:.4f} "
          f"(committed {results['geomean_step_ratio_vs_cairo0']['o2']}); at parity {parity} / {len(o2)}")
    return standing


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--only", default="ABC")
    args = ap.parse_args()
    standing = 0
    with tempfile.TemporaryDirectory(prefix="review3-") as tmp:
        for s, fn in zip("ABC", (section_a, section_b, section_c)):
            if s in args.only:
                standing += fn(Path(tmp))
                print()
    print(f"review3: {standing} counterexample(s) standing")
    return 1 if standing else 0


if __name__ == "__main__":
    sys.exit(main())
