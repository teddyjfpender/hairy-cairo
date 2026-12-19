"""Review 4 regression tests (`make conform`): every counterexample of README.md that was fixed,
replayed in its fast form. Exit 1 if any reproduces again. (`run.py` is the full adversarial run:
17393 complete-certificate mutants, 35 shapes x 4 configurations, 3945 casm-o2 mutants; about 20
minutes.)

    make rs hs lean runners
    python3 -I conformance/forgeries/review4/regress.py [--only 1456D]
    C0_PYTHON=<cairo-lang 0.14.0.1 venv python> python3 -I conformance/forgeries/review4/regress.py

1  O2-INLINE + O2-COPY miscompiles (b12_u128_kernel_one, a22_u128_mixed): the full O2 must agree
   with upstream on every input of the shape's header.
4  O2-RANGE on a raw input outside the declared type (a02_range_u32_badarg, n = P - 1 and 2^128):
   the default hc-o2 must agree with upstream (O2-RANGE is opt-in, `--range`).
5  casm-o2 on IR instructions upstream's assembler cannot encode: `inc_ap` set on every call, ret
   and `ap +=` of the o2_checked output of the 7 bench/o2 workloads must be rejected, and the
   genuine output accepted (control).
6  casm-o2 on b09_u64_counter_cmp (was 49 GB, killed after 119 s): every configuration's output
   must get a verdict within 60 s.
D  Cairo 0 parity baselines (findings 2 and 3): bench/o2/results.json must take u128_checked's
   best from a variant list that includes the hand-inlined kernel, and every Cairo 0 figure must
   exclude output I/O. With C0_PYTHON, the committed baselines are also re-measured against the
   review-4 variants (cairo0/*_noser.cairo, u128_checked_inline.cairo): none may be cheaper.
"""
from __future__ import annotations

import argparse
import copy
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
sys.path.insert(0, str(HERE))
from o2shapes import CONFIGS, RUNNERS, CORELIB, cabal_bin, outcome, require_runners, same  # noqa: E402
from review_pins import require_cairo0  # noqa: E402

CHK = REPO / "checker/.lake/build/bin/hc-check"
WL = REPO / "bench/o1/workloads"
CHECKED = ["--no-inline", "--no-dead-ret"]


def sh(cmd, timeout=60):
    try:
        return subprocess.run([str(c) for c in cmd], capture_output=True, text=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return subprocess.CompletedProcess(cmd, 124, "", f"timeout after {timeout} s")


def tools():
    require_runners()
    return {"o1": RUNNERS / "o1-run", "o2r": RUNNERS / "o2-run", "opt": cabal_bin("hc-opt:exe:hc-opt"),
            "o2": cabal_bin("hc-opt:exe:hc-o2")}


def lower(t, src: Path, d: Path):
    """base Sierra, O1 Sierra and upstream's CASM for O1's Sierra."""
    d.mkdir(parents=True, exist_ok=True)
    base, o1 = d / "base.sierra.json", d / "o1.sierra.json"
    for cmd in ([t["o1"], "sierra", src, "--corelib", CORELIB, "-o", base],
                [t["opt"], base, "-o", o1, "--cert", d / "o1.cert.json", "--range", "on", "--loop", "stores"],
                [t["o2r"], "casm", o1, "-o", d / "o1.casm.json"]):
        p = sh(cmd, timeout=300)
        if p.returncode:
            raise RuntimeError(f"{' '.join(map(str, cmd))}: {p.stderr[-400:]}")
    return base, o1


def o2(t, d: Path, o1: Path, label: str, flags):
    out, cert = d / f"{label}.casm.json", d / f"{label}.cert.json"
    p = sh([t["o2"], d / "o1.casm.json", "-o", out, "--cert", cert, "--sierra", o1, "--unchecked", *flags], timeout=120)
    if p.returncode:
        raise RuntimeError(f"hc-o2 {label}: {p.stderr[-400:]}")
    return out, cert


def inputs(src: Path):
    return [x.strip() for x in src.read_text().splitlines()[0].split(":", 1)[1].split(",")]


def shapes_agree(t, work: Path, names, configs) -> int:
    standing = 0
    for name in names:
        src = HERE / "o2shapes" / f"{name}.cairo"
        d = work / name
        base, o1 = lower(t, src, d)
        ns = inputs(src)
        up = {n: outcome(sh([t["o1"], "run", base, "--arg", n], timeout=20)) for n in ns}
        if name == "a02_range_u32_badarg":
            # Keep both raw inputs as independent controls of the reference VM.
            p_minus_one = str((1 << 251) + 17 * (1 << 192))
            required = {p_minus_one: {"status": "success", "values": ["0"]},
                        str(1 << 128): {"status": "range-check-failure", "values": [str(1 << 129)]}}
            for n, expected in required.items():
                if n not in up or not same(up[n], expected):
                    raise SystemExit(f"{name} n={n} expected {expected} from upstream, got {up.get(n)}")
        for label in configs:
            out, _ = o2(t, d, o1, label, CONFIGS[label])
            bad = []
            for n in ns:
                r = outcome(sh([t["o2r"], "run", o1, "--casm", out, "--arg", n], timeout=20))
                if not same(up[n], r):
                    bad.append((n, up[n], r))
            for n, u, r in bad:
                print(f"  STANDING {name} {label} n={n}: upstream {u}, O2 {r}")
            standing += bool(bad)
            print(f"{name} {label}: {'agrees with upstream' if not bad else 'MISCOMPILES'} on n = {', '.join(ns)}")
    return standing


def finding1(t, work):
    return shapes_agree(t, work, ["b12_u128_kernel_one", "a22_u128_mixed"], ["o2", "o2_noinline", "o2_nocopy"])


def finding4(t, work):
    return shapes_agree(t, work, ["a02_range_u32_badarg"], ["o2", "o2_noinline", "o2_nocopy"])


def finding6(t, work):
    src = HERE / "o2shapes" / "b09_u64_counter_cmp.cairo"
    d = work / src.stem
    _, o1 = lower(t, src, d)
    standing = 0
    for label in CONFIGS:
        out, cert = o2(t, d, o1, label, CONFIGS[label])
        c = sh([CHK, "casm-o2", d / "o1.casm.json", out, cert], timeout=60)
        text = (c.stdout + c.stderr).strip()
        ok = c.returncode in (0, 1) and (": accepted" in text or ": rejected" in text)
        standing += not ok
        print(f"b09_u64_counter_cmp {label}: casm-o2 {'verdict' if ok else 'NO VERDICT'}: {text.splitlines()[-1][-160:] if text else c.returncode}")
    return standing


def finding5(t, work):
    standing = 0
    for src in sorted(WL.glob("*.cairo")):
        d = work / f"wl_{src.stem}"
        _, o1 = lower(t, src, d)
        out, cert = o2(t, d, o1, "o2_checked", CHECKED)
        g = sh([CHK, "casm-o2", d / "o1.casm.json", out, cert], timeout=120)
        doc = json.loads(out.read_text())
        mutants = rejected = 0
        for i, ins in enumerate(doc["instructions"]):
            kind = next(iter(ins["body"]))
            if kind not in ("Call", "Ret", "AddAp") or ins["inc_ap"]:
                continue
            m = copy.deepcopy(doc)
            m["instructions"][i]["inc_ap"] = True
            f = d / f"incap_{i}.casm.json"
            f.write_text(json.dumps(m))
            c = sh([CHK, "casm-o2", d / "o1.casm.json", f, cert], timeout=120)
            mutants += 1
            if c.returncode != 0 and "not encodable" in c.stdout + c.stderr:
                rejected += 1
            else:
                print(f"  STANDING {src.stem}: inc_ap on {kind} at instruction {i}: {(c.stdout + c.stderr).strip()[-200:]}")
            f.unlink()
        bad = mutants - rejected + (g.returncode != 0)
        standing += bad
        print(f"{src.stem}: genuine o2_checked {'accepted' if g.returncode == 0 else 'REJECTED: ' + g.stderr.strip()[-200:]}; "
              f"{rejected}/{mutants} inc_ap mutants (call, ret, ap +=) rejected as not encodable")
    return standing


def findingD():
    standing = 0
    res = json.loads((REPO / "bench/o2/results.json").read_text())
    for r in res["rows"]:
        for v, c in r["cairo0"].items():
            if c.get("output_io") != "excluded":
                standing += 1
                print(f"  STANDING bench/o2 {r['workload']}: Cairo 0 {v} steps include output I/O")
    u = next(r for r in res["rows"] if r["workload"] == "u128_checked")
    if "u128_checked_inline" not in u["cairo0"]:
        standing += 1
        print("  STANDING bench/o2 u128_checked: the hand-inlined kernel is not among the Cairo 0 variants")
    print(f"D: bench/o2/results.json: u128_checked best {u['cairo0_best_variant']}; "
          f"o2 geomean {res['geomean_step_ratio_vs_cairo0']['o2']}, at parity {res['workloads_at_step_parity']['o2']}/7")
    c0 = os.environ.get("C0_PYTHON")
    if not c0:
        print("D: re-measurement skipped (C0_PYTHON unset)")
        return standing
    require_cairo0(c0)
    run = REPO / "bench/o1/c0_run.py"

    def steps(path, n, *extra):
        p = subprocess.run([c0, "-I", str(run), str(path), "--input", f"n={n}", *extra], capture_output=True, text=True, check=True)
        return json.loads(p.stdout)

    pairs = [("fib", "fib_ap3", 1000), ("recurrence", "recurrence_loop", 256), ("felt_loop", "felt_loop_affine", 1000),
             ("pedersen_chain", "pedersen_chain_expert", 64), ("poseidon_chain", "poseidon_chain_expert", 64)]
    for wl, name, n in pairs:
        row = next(r for r in res["rows"] if r["workload"] == wl)
        committed = row["cairo0"][row["cairo0_best_variant"]]["steps"]
        b = steps(HERE / f"cairo0/{name}_noser.cairo", n, "--with-io")["steps"]
        standing += b < committed
        print(f"D: {wl} n={n}: committed best {committed} steps, review-4 variant without serialize_word {b}")
    row = next(r for r in res["rows"] if r["workload"] == "u128_checked")
    committed = row["cairo0"][row["cairo0_best_variant"]]["steps"]
    b = steps(HERE / "cairo0/u128_checked_inline_noser.cairo", 300, "--with-io")["steps"]
    standing += b < committed
    print(f"D: u128_checked n=300: committed best {committed} steps, review-4 inlined variant without serialize_word {b}")
    return standing


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--only", default="1456D")
    ap.add_argument("--work", default=None)
    a = ap.parse_args()
    missing = [p for p in (RUNNERS / "o1-run", RUNNERS / "o2-run", CHK) if not p.exists()]
    if missing and set(a.only) & set("1456"):
        print(f"review4 regress: missing {', '.join(map(str, missing))} (make runners lean)")
        return 1
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(a.work) if a.work else Path(tmp)
        t = tools() if set(a.only) & set("1456") else None
        total = 0
        if "1" in a.only: total += finding1(t, work)
        if "4" in a.only: total += finding4(t, work)
        if "5" in a.only: total += finding5(t, work)
        if "6" in a.only: total += finding6(t, work)
        if "D" in a.only: total += findingD()
    print(f"review4 regress: {total} counterexample(s) standing")
    return 1 if total else 0


if __name__ == "__main__":
    sys.exit(main())
