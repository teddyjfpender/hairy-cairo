"""Review 4 counterexamples (adversarial review of the r4 integration, main 1a3aeb2).

Sections (README.md has the findings):

A  complete certificates: CASM word and hint mutants of the 13 complete corpus programs
   (complete_mutants.py). Regression: any accepted mutant stands.
B  hand-written loop shapes through O1 + O2 (o2shapes.py): every MISCOMPILE-O2 of the full O2
   stands; a CHECKER-UNSOUND row (casm-o2 accepting a miscompile) stands twice.
C  single-field mutants of the o2_checked output of the 7 bench/o2 workloads (o2mutate.py):
   every mutant casm-o2 accepts whose run differs from upstream stands.
D  Cairo 0 parity baselines (needs C0_PYTHON, the cairo-lang 0.14.0.1 venv): the committed
   baselines are not the strongest when the review-4 variants (cairo0/) take fewer steps.

    make rs hs lean runners
    python3 -I conformance/forgeries/review4/run.py [--only ABCD]

Exit 1 while any counterexample stands.
"""
from __future__ import annotations
import argparse, json, os, subprocess, sys, tempfile
from pathlib import Path
HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
PY = [sys.executable, "-I"]

def section_a(tmp: Path) -> int:
    p = subprocess.run(PY + [str(HERE / "complete_mutants.py"), str(tmp / "a")], capture_output=True, text=True)
    print("A:", (p.stdout.strip().splitlines() or ["no output"])[0])
    return 0 if p.returncode == 0 else 1

def section_b(tmp: Path) -> int:
    rep = tmp / "b.json"
    subprocess.run(PY + [str(HERE / "o2shapes.py"), "--report", str(rep), "--work", str(tmp / "b")], capture_output=True, text=True)
    standing = 0
    for r in json.loads(rep.read_text()):
        for label, c in r.get("configs", {}).items():
            if c.get("class") == "CHECKER-UNSOUND":
                standing += 2; print(f"B: {r['program']} {label}: casm-o2 ACCEPTED a miscompile")
            elif c.get("class") == "MISCOMPILE-O2" and label == "o2":
                standing += 1; print(f"B: {r['program']} full O2 miscompiles on n={sorted(c['diff'])} (casm-o2 {c['checker']})")
        if r.get("o1_diff"):
            standing += 1; print(f"B: {r['program']} O1 miscompiles")
    return standing

def section_c(tmp: Path) -> int:
    rep = tmp / "c.json"
    subprocess.run(PY + [str(HERE / "o2mutate.py"), "--report", str(rep), "--work", str(tmp / "c")], capture_output=True, text=True)
    d = json.loads(rep.read_text())
    for k, v in d["summary"].items():
        print(f"C: {k}: {v['mutants']} mutants, {v['accepted']} accepted, {v['accepted_and_changed']} accepted and changed")
    kinds = sorted({tuple(u["path"]) for u in d["unsound"]})
    print(f"C: accepted-and-changed mutant fields: {kinds}")
    return len(d["unsound"])

def section_d() -> int:
    # Since the fixes the committed Cairo 0 figures exclude output I/O and u128_checked's variant
    # list includes the hand-inlined kernel; regress.py's D compares the committed best of
    # bench/o2/results.json with the review-4 variants (re-measured when C0_PYTHON is set).
    sys.path.insert(0, str(HERE))
    from regress import findingD
    return findingD()

def main() -> int:
    ap = argparse.ArgumentParser(); ap.add_argument("--only", default="ABCD"); a = ap.parse_args()
    with tempfile.TemporaryDirectory() as t:
        tmp = Path(t); total = 0
        if "A" in a.only: total += section_a(tmp)
        if "B" in a.only: total += section_b(tmp)
        if "C" in a.only: total += section_c(tmp)
        if "D" in a.only: total += section_d()
    print(f"review4: {total} counterexample(s) standing")
    return 1 if total else 0

if __name__ == "__main__":
    sys.exit(main())
