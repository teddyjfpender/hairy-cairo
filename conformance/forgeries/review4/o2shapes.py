"""Review 4: hand-written loop shapes through O1 + O2 (each hc-o2 configuration), against
the pinned current Cairo release, with `hc-check casm-o2` on every O2 output.

    make rs hs lean runners
    python3 -I conformance/forgeries/review4/o2shapes.py [--only name,...] [--report out.json]

Per program in o2shapes/*.cairo (header line `// n: a,b,c` gives the inputs):
upstream on the base Sierra, upstream on O1's Sierra, upstream's VM on each O2 CASM. A row is
MISCOMPILE-O2 if status or values differ; CHECKER-UNSOUND if casm-o2 accepted it as well.
"""
from __future__ import annotations
import argparse, json, os, subprocess, sys
from pathlib import Path
HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
RUNNERS = REPO / "build/runners/release"
sys.path.insert(0, str(HERE.parent / "review2"))
from review_pins import CORELIB, require_corelib, require_runner  # noqa: E402

def require_runners():
    for name in ("o1-run", "o2-run"):
        require_runner(RUNNERS / name, name)
    require_corelib()

CONFIGS = {
    "o2": [],
    "o2_checked": ["--no-inline", "--no-range", "--no-dead-ret"],
    "o2_noinline": ["--no-inline"],
    "o2_nocopy": ["--no-mid-copies"],
}
def cabal_bin(t):
    env = dict(os.environ)
    if Path("/Library/Developer/CommandLineTools/usr/bin/ld").exists():
        env["DEVELOPER_DIR"] = "/Library/Developer/CommandLineTools"
    return subprocess.run(["cabal", "list-bin", "--offline", t], cwd=REPO / "hs", capture_output=True, text=True, env=env, check=True).stdout.strip()
def sh(cmd, timeout=20):
    try:
        return subprocess.run([str(c) for c in cmd], capture_output=True, text=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return subprocess.CompletedProcess(cmd, 124, "", "timeout after 20 s")
# The raw 2^128 argument of a02_range_u32_badarg leads both VMs to
# range-check 2^129. Other process failures are never comparable results.
RANGE_ERROR = ("Error: run failed\n\nCaused by:\n"
               f"    Range-check validation failed, number {1 << 129} is out of valid range [0, {1 << 128}]")
def outcome(p):
    if p.returncode == 1 and not p.stdout and p.stderr.strip() == RANGE_ERROR:
        return {"status": "range-check-failure", "values": [str(1 << 129)]}
    if p.returncode:
        return {"status": "error", "exit": p.returncode, "stderr": p.stderr.strip()[-200:]}
    d = json.loads(p.stdout)
    if d["status"] not in ("success", "panic") or not isinstance(d.get("values"), list):
        raise SystemExit(f"Unexpected VM result: {p.stdout[:240]}")
    return {"status": d["status"], "values": d.get("values"), "steps": d.get("steps")}
def same(a, b):
    return (a["status"] in ("success", "panic", "range-check-failure") and a["status"] == b["status"]
            and isinstance(a.get("values"), list) and a["values"] == b.get("values"))
def run_one(src: Path, work: Path, tools) -> dict:
    ns = [x.strip() for x in src.read_text().splitlines()[0].split(":", 1)[1].split(",")]
    d = work / src.stem; d.mkdir(parents=True, exist_ok=True)
    base, o1 = d / "base.sierra.json", d / "o1.sierra.json"
    rec = {"program": src.stem, "n": ns}
    p = sh([tools["o1"], "sierra", src, "--corelib", CORELIB, "-o", base])
    if p.returncode: return rec | {"class": "gen-invalid", "detail": p.stderr[-300:]}
    p = sh([tools["opt"], base, "-o", o1, "--cert", d / "o1.cert.json", "--range", "on", "--loop", "stores"])
    if p.returncode: return rec | {"class": "o1-refused" if p.returncode == 3 else "O1-CRASH", "detail": p.stderr[-300:]}
    if sh([tools["o2r"], "casm", o1, "-o", d / "o1.casm.json"]).returncode: return rec | {"class": "O1-BUG-unlowerable"}
    sh([tools["o2r"], "casm", base, "-o", d / "base.casm.json"])
    c1 = sh([tools["chk"], "o1-loop", d / "base.casm.json", d / "o1.casm.json"])
    rec["o1_checker"] = "accepted" if c1.returncode == 0 else "rejected"
    up = {n: outcome(sh([tools["o1"], "run", base, "--arg", n])) for n in ns}
    o1r = {n: outcome(sh([tools["o1"], "run", o1, "--arg", n])) for n in ns}
    rec["upstream"] = up
    bad1 = [n for n in ns if not same(up[n], o1r[n])]
    if bad1: rec["o1_diff"] = {n: o1r[n] for n in bad1}
    rec["configs"] = {}
    for label, flags in CONFIGS.items():
        out, cert = d / f"{label}.casm.json", d / f"{label}.cert.json"
        p = sh([tools["o2"], d / "o1.casm.json", "-o", out, "--cert", cert, "--sierra", o1, "--unchecked", *flags])
        if p.returncode:
            rec["configs"][label] = {"o2": "refused" if p.returncode == 3 else "crash", "detail": p.stderr[-200:]}; continue
        loops = json.loads(p.stdout.strip().splitlines()[-1])["loops"]
        applied = [l["function"] for l in loops if l["applied"]]
        r = {n: outcome(sh([tools["o2r"], "run", o1, "--casm", out, "--arg", n])) for n in ns}
        bad = [n for n in ns if not same(up[n], r[n])]
        c = sh([tools["chk"], "casm-o2", d / "o1.casm.json", out, cert])
        cls = ("MISCOMPILE-O2" if bad else ("ok" if applied else "ok-no-o2-loop"))
        if bad and c.returncode == 0: cls = "CHECKER-UNSOUND"
        rec["configs"][label] = {"class": cls, "applied": applied, "checker": "accepted" if c.returncode == 0 else "rejected",
                                 "checker_detail": (c.stdout if c.returncode == 0 else c.stderr).strip()[-300:],
                                 "diff": {n: r[n] for n in bad}, "steps": {n: r[n].get("steps") for n in ns}}
    rec["class"] = "MISCOMPILE-O1" if bad1 else "ok"
    return rec
def main():
    ap = argparse.ArgumentParser(); ap.add_argument("--only"); ap.add_argument("--report"); ap.add_argument("--work", default=str(REPO / "build/review4-o2shapes"))
    a = ap.parse_args()
    require_runners()
    tools = {"o1": RUNNERS / "o1-run", "o2r": RUNNERS / "o2-run", "opt": cabal_bin("hc-opt:exe:hc-opt"),
             "o2": cabal_bin("hc-opt:exe:hc-o2"), "chk": REPO / "checker/.lake/build/bin/hc-check"}
    srcs = sorted((HERE / "o2shapes").glob("*.cairo"))
    if a.only: srcs = [s for s in srcs if s.stem in a.only.split(",")]
    recs = []; bad = 0
    for s in srcs:
        r = run_one(s, Path(a.work), tools); recs.append(r)
        cfg = " ".join(f"{k}={v.get('class', v.get('o2'))}/{v.get('checker','-')}" for k, v in r.get("configs", {}).items())
        print(f"{s.stem}: {r['class']} o1-loop={r.get('o1_checker','-')} {cfg}", flush=True)
        for k, v in r.get("configs", {}).items():
            if v.get("diff"):
                for n, o in v["diff"].items(): print(f"    {k} n={n}: upstream {r['upstream'][n]} vs {o}")
            if v.get("class") == "CHECKER-UNSOUND": bad += 1
        if r.get("o1_diff"): print("    O1 diff", r["o1_diff"]); 
    if a.report: Path(a.report).write_text(json.dumps(recs, indent=1))
    return 1 if bad else 0
if __name__ == "__main__":
    sys.exit(main())
