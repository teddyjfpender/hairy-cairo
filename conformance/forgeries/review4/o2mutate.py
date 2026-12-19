"""Review 4: single-field mutants of hc-o2's o2_checked output on the 7 bench/o2 workloads,
judged by `hc-check casm-o2` and, when accepted, run on upstream's VM (D-EXEC) against
upstream's result. A mutant that is accepted and changes a result is CHECKER-UNSOUND.

    make rs hs lean runners
    python3 -I conformance/forgeries/review4/o2mutate.py [--only felt_loop,...] [--report out.json]
"""
from __future__ import annotations
import argparse, concurrent.futures as cf, copy, json, os, subprocess, sys
from pathlib import Path
HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
sys.path.insert(0, str(HERE))
from o2shapes import cabal_bin, sh, outcome, require_runners, same, RUNNERS, CORELIB  # noqa: E402
WL = REPO / "bench/o1/workloads"
NS = {"div12289": ["0", "1", "2", "7", "257"], "pedersen_chain": ["0", "1", "2", "7"], "poseidon_chain": ["0", "1", "2", "7"]}
FLAGS = ["--no-inline", "--no-range", "--no-dead-ret"]

def walk(x, path=()):
    """Yields (path, value) for every int-like leaf (offsets, hex immediates, inc_ap)."""
    if isinstance(x, dict):
        for k, v in x.items(): yield from walk(v, path + (k,))
    elif isinstance(x, list):
        for i, v in enumerate(x): yield from walk(v, path + (i,))
    elif isinstance(x, bool): yield path, x
    elif isinstance(x, int): yield path, x
    elif isinstance(x, str) and (x.startswith("0x") or x.startswith("-0x")): yield path, x

def setp(x, path, v):
    for k in path[:-1]: x = x[k]
    x[path[-1]] = v

def variants(v):
    if isinstance(v, bool): return [not v]
    if isinstance(v, int): return [v + 1, v - 1]
    n = int(v, 16)
    return [hex(n + 1), hex(n - 1) if n > 0 else "-0x1"]

def main():
    ap = argparse.ArgumentParser(); ap.add_argument("--only"); ap.add_argument("--report")
    ap.add_argument("--work", default=str(REPO / "build/review4-o2mutate"))
    a = ap.parse_args()
    require_runners()
    o1r, o2r, opt, o2, chk = RUNNERS / "o1-run", RUNNERS / "o2-run", cabal_bin("hc-opt:exe:hc-opt"), cabal_bin("hc-opt:exe:hc-o2"), REPO / "checker/.lake/build/bin/hc-check"
    names = [p.stem for p in sorted(WL.glob("*.cairo"))]
    if a.only: names = [n for n in names if n in a.only.split(",")]
    summary = {}; unsound = []
    for name in names:
        d = Path(a.work) / name; d.mkdir(parents=True, exist_ok=True)
        base, o1 = d / "base.sierra.json", d / "o1.sierra.json"
        sh([o1r, "sierra", WL / f"{name}.cairo", "--corelib", CORELIB, "-o", base])
        sh([opt, base, "-o", o1, "--cert", d / "o1.cert.json", "--range", "on", "--loop", "stores"])
        sh([o2r, "casm", o1, "-o", d / "o1.casm.json"])
        p = sh([o2, d / "o1.casm.json", "-o", d / "o2.casm.json", "--cert", d / "o2.cert.json", "--sierra", o1, "--unchecked", *FLAGS])
        cert = json.loads((d / "o2.cert.json").read_text())
        g = sh([chk, "casm-o2", d / "o1.casm.json", d / "o2.casm.json", d / "o2.cert.json"])
        ns = NS.get(name, ["0", "1", "2", "3", "7", "20"])
        up = {n: outcome(sh([o1r, "run", base, "--arg", n])) for n in ns}
        doc = json.loads((d / "o2.casm.json").read_text())
        loopfns = {l["function"] for l in cert["loops"] if l["applied"]}
        fns = sorted(doc["functions"], key=lambda f: f["entry"])
        # instruction index ranges of the rewritten functions
        pcs, pc = [], 0
        for ins in doc["instructions"]:
            pcs.append(pc); pc += 0  # sizes are not needed: index by function entry order below
        targets = []
        # every instruction (rewritten functions and the rest): mutate every int-like leaf once each way
        for i, ins in enumerate(doc["instructions"]):
            for path, v in walk(ins):
                for nv in variants(v): targets.append((i, path, nv))
        def judge(t):
            i, path, nv = t
            m = copy.deepcopy(doc); setp(m["instructions"][i], path, nv)
            f = d / f"m_{i}_{'_'.join(map(str, path))}_{abs(hash(str(nv)))}.json"
            f.write_text(json.dumps(m))
            c = sh([chk, "casm-o2", d / "o1.casm.json", f, d / "o2.cert.json"])
            res = None
            if c.returncode == 0:
                r = {n: outcome(sh([o2r, "run", o1, "--casm", f, "--arg", n])) for n in ns}
                res = {n: r[n] for n in ns if not same(up[n], r[n])}
            f.unlink()
            return (i, list(path), nv, c.returncode, res)
        acc = changed = 0
        with cf.ThreadPoolExecutor(12) as ex:
            for i, path, nv, rc, res in ex.map(judge, targets):
                if rc == 0:
                    acc += 1
                    if res:
                        changed += 1; unsound.append({"workload": name, "instruction": i, "path": path, "to": nv, "diff": res})
        summary[name] = {"genuine": "accepted" if g.returncode == 0 else "rejected: " + g.stderr[-200:],
                         "applied": sorted(loopfns), "mutants": len(targets), "accepted": acc, "accepted_and_changed": changed}
        print(name, summary[name], flush=True)
    if a.report: Path(a.report).write_text(json.dumps({"summary": summary, "unsound": unsound}, indent=1))
    print("CHECKER-UNSOUND mutants:", len(unsound))
    for u in unsound[:20]: print(" ", u)
    return 1 if unsound else 0

if __name__ == "__main__":
    sys.exit(main())
