"""Differential fuzzer for O1 (hc-opt) and O2 (hc-o2) over generated loop shapes.

Each seed generates a small Cairo program (`gen`): a `main(n)` with a loop (`while i != n`, a
count-down, or `loop { if .. { break; } }`), several felt252 accumulators updated in sequence (so
later updates read earlier ones' new values), affine updates `x = x * c + i` (O2-AFFINE's shape),
u32 accumulators with range-checked arithmetic (O1-RANGE's shape, some of which can overflow and
panic), breaks on counters and accumulators, and calls to helpers (`#[inline(never)]`, plain, and
helpers with loops of their own, so loops nest through calls).

Per program, with upstream cairo-lang 2.19.6 (the bench/o1 and bench/o2 runners):

    o1-run sierra  -> base Sierra
    hc-opt --range on --loop stores  -> O1 Sierra         (refused: exit 3, recorded)
    o2-run casm    -> base CASM, O1 CASM                  (upstream rejecting O1 Sierra: O1 BUG)
    hc-o2          -> O2 CASM + casm-o2 certificate       (refused: exit 3, recorded)
    hc-check casm-o2, hc-check o1-loop (the Lean checker) (accept / reject)
    for every n: upstream on base Sierra, upstream on O1 Sierra, upstream's VM on O2 CASM;
                 status and values must be equal         (else MISCOMPILE)

A checker that accepts a program with a MISCOMPILE is UNSOUND (exit 1); a checker that rejects
an O2 output with no difference is reported as incomplete, not failed.

Usage (from the repository root, after `make hs lean` and building the runners as in
bench/o2/README.md):

    python3 -I hs/hc-opt/test/fuzz/o2fuzz.py --seeds 0:200 [--n 0,1,2,3,5,8,13,40] [--work DIR]
    python3 -I hs/hc-opt/test/fuzz/o2fuzz.py --seeds 0:24 --emit-corpus hs/hc-opt/test/fuzz/corpus

`--emit-corpus` writes, per seed whose O1 Sierra lowers, the replay case `hc-opt-test` runs in
`make check` (no Rust runner needed): program.cairo, base.casm.json, o1.casm.json and
expected.json (upstream's status and values per n). Environment: O1_RUN, O2_RUN, HC_OPT, HC_O2,
HC_CHECK, UPSTREAM_CORELIB (defaults as in bench/o2/run.py, runners under O2FUZZ_TARGET).
"""

from __future__ import annotations

import argparse
import json
import os
import random
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[3]
TARGET = os.environ.get("O2FUZZ_TARGET", "")
# Extra hc-o2 flags, e.g. O2FUZZ_O2_FLAGS="--no-inline --no-range --no-dead-ret" (bench/o2's
# o2_checked: the rewrites hc-check casm-o2 has a rule for).
O2_FLAGS = os.environ.get("O2FUZZ_O2_FLAGS", "").split()
UPSTREAM_CORELIB = os.environ.get(
    "UPSTREAM_CORELIB", str(Path.home() / ".cache/hairy-cairo/cairo-2.19.6/corelib/src"))
DEFAULT_NS = [0, 1, 2, 3, 5, 8, 13, 40]


def cabal_bin(target: str) -> str:
    env = dict(os.environ)
    if Path("/Library/Developer/CommandLineTools/usr/bin/ld").exists():
        env["DEVELOPER_DIR"] = "/Library/Developer/CommandLineTools"
    out = subprocess.run(["cabal", "list-bin", "--offline", target], cwd=REPO / "hs",
                         capture_output=True, text=True, env=env, check=True)
    return out.stdout.strip()


def tool(env: str, default) -> str:
    value = os.environ.get(env)
    if value:
        return value
    return default() if callable(default) else default


# ----------------------------------------------------------------------------------------------
# Program generator


class Gen:
    def __init__(self, seed: int):
        self.r = random.Random(seed)
        self.helpers: list[str] = []
        self.helper_names: list[str] = []

    def const(self) -> int:
        return self.r.choice([0, 1, 2, 3, 5, 7, 11, 13, 1000003, 2**64 + 13])

    def helper(self) -> str:
        """A felt252 -> felt252 -> felt252 helper; some loop, some are inline(never)."""
        k = len(self.helper_names)
        name = f"h{k}"
        kind = self.r.choice(["affine", "mul", "loop", "loop"])
        attr = "#[inline(never)]\n" if self.r.random() < 0.6 else ""
        if kind == "affine":
            body = f"    a * {self.r.choice([2, 3, 5])} + b + {self.const()}"
        elif kind == "mul":
            body = f"    a * b + {self.const()}"
        else:
            trips = self.r.choice([1, 2, 3])
            body = (f"    let mut acc = a;\n    let mut k: felt252 = 0;\n"
                    f"    while k != {trips} {{\n        acc = acc * {self.r.choice([2, 3])} + b + k;\n"
                    f"        k += 1;\n    }}\n    acc")
        self.helpers.append(f"{attr}fn {name}(a: felt252, b: felt252) -> felt252 {{\n{body}\n}}\n")
        self.helper_names.append(name)
        return name

    def felt_expr(self, fs: list[str], counter: str) -> str:
        a, b = self.r.choice(fs), self.r.choice(fs)
        c = self.const()
        forms = [
            f"{a} * {self.r.choice([2, 3, 5, 7])} + {counter}",  # O2-AFFINE's shape
            f"{a} * {self.r.choice([2, 3])} + {b}",
            f"{a} + {b}",
            f"{a} - {c}",
            f"{a} * {b}",
            f"{a} + {counter}",
            f"{c} * {counter} + {a}",
            f"{a} + {c}",
        ]
        if self.r.random() < 0.25:
            h = self.r.choice(self.helper_names) if self.helper_names and self.r.random() < 0.5 else self.helper()
            return f"{h}({a}, {self.r.choice([b, counter])})"
        return self.r.choice(forms)

    def u32_stmt(self, us: list[str]) -> str:
        a, b = self.r.choice(us), self.r.choice(us)
        forms = [
            f"{a} = ({a} * {self.r.choice([3, 5, 7])} + {self.r.choice([1, 7, 11])}) % 65521;",
            f"{a} = ({a} + {b}) % 1000;",
            f"{a} = {a} + {self.r.choice([1, 2, 3])};",
            f"{a} = {a} + 100000000;",  # overflows u32 after ~43 iterations: a panic path
            f"{a} = {a} / 2 + {self.r.choice([1, 9])};",
        ]
        return self.r.choice(forms)

    def program(self) -> str:
        r = self.r
        nf = r.randint(1, 4)
        nu = r.choice([0, 0, 1, 2])
        fs = [f"f{k}" for k in range(nf)]
        us = [f"u{k}" for k in range(nu)]
        shape = r.choice(["while", "while", "down", "loop"])
        counter = "i" if shape != "down" else "j"
        lines = []
        for f in fs:
            lines.append(f"    let mut {f}: felt252 = {self.const()};")
        for u in us:
            lines.append(f"    let mut {u}: u32 = {r.choice([0, 1, 5, 100])};")
        body = []
        for _ in range(r.randint(1, 5)):
            roll = r.random()
            if us and roll < 0.25:
                body.append(self.u32_stmt(us))
            elif roll < 0.85:
                f = r.choice(fs)
                body.append(f"{f} = {self.felt_expr(fs, counter)};")
            else:
                cond = r.choice([
                    f"{counter} == {r.choice([3, 5, 17])}",
                    f"{r.choice(fs)} == {self.const()}",
                ] + ([f"{r.choice(us)} > {r.choice([50, 500, 60000])}"] if us else []))
                body.append(f"if {cond} {{ break; }}")
        if shape == "while":
            lines.append("    let mut i: felt252 = 0;")
            lines.append("    while i != n {")
            lines += [f"        {s}" for s in body]
            lines.append("        i += 1;")
            lines.append("    }")
        elif shape == "down":
            lines.append("    let mut j: felt252 = n;")
            lines.append("    while j != 0 {")
            lines.append("        j -= 1;")
            lines += [f"        {s}" for s in body]
            lines.append("    }")
        else:
            lines.append("    let mut i: felt252 = 0;")
            lines.append("    loop {")
            lines.append("        if i == n { break; }")
            lines += [f"        {s}" for s in body]
            lines.append("        i += 1;")
            lines.append("    }")
        rets = fs + us
        ty = ", ".join(["felt252"] * nf + ["u32"] * nu)
        lines.append(f"    ({', '.join(rets)},)" if len(rets) == 1 else f"    ({', '.join(rets)})")
        sig = f"fn main(n: felt252) -> ({ty},) {{" if len(rets) == 1 else f"fn main(n: felt252) -> ({ty}) {{"
        return "".join(self.helpers) + sig + "\n" + "\n".join(lines) + "\n}\n"


def generate(seed: int) -> str:
    return f"// o2fuzz seed {seed}\n" + Gen(seed).program()


# ----------------------------------------------------------------------------------------------
# Pipeline


def sh(cmd, **kw):
    return subprocess.run([str(c) for c in cmd], capture_output=True, text=True, **kw)


def outcome(proc) -> dict:
    if proc.returncode != 0:
        return {"status": "error", "stderr": proc.stderr.strip()[-300:]}
    d = json.loads(proc.stdout)
    return {"status": d["status"], "values": d.get("values"), "steps": d.get("steps")}


def same(a: dict, b: dict) -> bool:
    return a["status"] == b["status"] and a.get("values") == b.get("values")


def run_seed(seed: int, work: Path, tools: dict, ns: list[int]) -> dict:
    d = work / f"s{seed}"
    d.mkdir(parents=True, exist_ok=True)
    src = d / "program.cairo"
    src.write_text(generate(seed))
    rec: dict = {"seed": seed}
    base, o1, o2 = d / "base.sierra.json", d / "o1.sierra.json", d / "o2.casm.json"
    p = sh([tools["o1_run"], "sierra", src, "--corelib", UPSTREAM_CORELIB, "-o", base])
    if p.returncode:
        rec["class"] = "gen-invalid"
        rec["detail"] = p.stderr.strip()[-400:]
        return rec
    p = sh([tools["hc_opt"], base, "-o", o1, "--cert", d / "o1.cert.json", "--range", "on", "--loop", "stores"])
    if p.returncode == 3:
        rec["class"] = "o1-refused"
        return rec
    if p.returncode:
        rec["class"] = "O1-CRASH"
        rec["detail"] = p.stderr.strip()[-400:]
        return rec
    rec["o1_report"] = json.loads(p.stdout) if p.stdout.strip() else None
    p = sh([tools["o2_run"], "casm", base, "-o", d / "base.casm.json"])
    if p.returncode:
        rec["class"] = "upstream-casm-failed"
        rec["detail"] = p.stderr.strip()[-400:]
        return rec
    p = sh([tools["o2_run"], "casm", o1, "-o", d / "o1.casm.json"])
    if p.returncode:
        rec["class"] = "O1-BUG-unlowerable"
        rec["detail"] = p.stderr.strip()[-400:]
        return rec
    c1 = sh([tools["hc_check"], "o1-loop", d / "base.casm.json", d / "o1.casm.json"])
    rec["o1_checker"] = "accepted" if c1.returncode == 0 else "rejected"
    up = {n: outcome(sh([tools["o1_run"], "run", base, "--arg", n])) for n in ns}
    o1r = {n: outcome(sh([tools["o1_run"], "run", o1, "--arg", n])) for n in ns}
    rec["expected"] = {str(n): up[n] for n in ns}
    bad_o1 = [n for n in ns if not same(up[n], o1r[n])]
    p = sh([tools["hc_o2"], d / "o1.casm.json", "-o", o2, "--cert", d / "o2.cert.json", "--sierra", o1, "--unchecked", *O2_FLAGS])
    o2_applied = False
    bad_o2: list[int] = []
    if p.returncode == 3:
        rec["o2"] = "refused"
    elif p.returncode:
        rec["o2"] = "crash"
        rec["detail"] = p.stderr.strip()[-400:]
    else:
        loops = json.loads(p.stdout)["loops"]
        o2_applied = any(l["applied"] for l in loops)
        rec["o2"] = {"applied": [l["function"] for l in loops if l["applied"]],
                     "refused": {l["function"]: l.get("reason") for l in loops if not l["applied"]}}
        o2r = {n: outcome(sh([tools["o2_run"], "run", o1, "--casm", o2, "--arg", n])) for n in ns}
        bad_o2 = [n for n in ns if not same(up[n], o2r[n])]
        c = sh([tools["hc_check"], "casm-o2", d / "o1.casm.json", o2, d / "o2.cert.json"])
        rec["checker"] = "accepted" if c.returncode == 0 else "rejected"
        rec["checker_detail"] = (c.stdout if c.returncode == 0 else c.stderr).strip()[-600:]
        if bad_o2:
            rec["o2_diff"] = {str(n): {"upstream": up[n], "o2": o2r[n]} for n in bad_o2}
    if bad_o1:
        rec["o1_diff"] = {str(n): {"upstream": up[n], "o1": o1r[n]} for n in bad_o1}
    if bad_o1:
        rec["class"] = "MISCOMPILE-O1"
    elif bad_o2:
        rec["class"] = "MISCOMPILE-O2"
    else:
        rec["class"] = "ok" if o2_applied else "ok-no-o2-loop"
    if rec.get("checker") == "accepted" and bad_o2:
        rec["class"] = "CHECKER-UNSOUND"
    if rec.get("o1_checker") == "accepted" and bad_o1:
        rec["class"] = "CHECKER-UNSOUND"
    return rec


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--seeds", default="0:50", help="a:b (half-open)")
    ap.add_argument("--n", default=",".join(map(str, DEFAULT_NS)))
    ap.add_argument("--work", default=None)
    ap.add_argument("--emit-corpus", default=None)
    ap.add_argument("--report", default=None, help="write the per-seed records as JSON")
    ap.add_argument("--print", dest="print_seed", type=int, default=None, help="print one program and exit")
    args = ap.parse_args()
    if args.print_seed is not None:
        print(generate(args.print_seed), end="")
        return 0
    a, b = (int(x) for x in args.seeds.split(":"))
    ns = [int(x) for x in args.n.split(",")]
    tools = {
        "o1_run": tool("O1_RUN", f"{TARGET}/o1-run"),
        "o2_run": tool("O2_RUN", f"{TARGET}/o2-run"),
        "hc_opt": tool("HC_OPT", lambda: cabal_bin("hc-opt:exe:hc-opt")),
        "hc_o2": tool("HC_O2", lambda: cabal_bin("hc-opt:exe:hc-o2")),
        "hc_check": tool("HC_CHECK", str(REPO / "checker/.lake/build/bin/hc-check")),
    }
    for k, v in tools.items():
        if not Path(v).is_file():
            print(f"o2fuzz: {k} not found at {v!r} (set {k.upper()} or O2FUZZ_TARGET)", file=sys.stderr)
            return 2
    work = Path(args.work) if args.work else Path(tempfile.mkdtemp(prefix="o2fuzz-"))
    records = []
    counts: dict[str, int] = {}
    checker = {"accepted": 0, "rejected": 0}
    o1checker = {"accepted": 0, "rejected": 0}
    for seed in range(a, b):
        rec = run_seed(seed, work, tools, ns)
        records.append(rec)
        counts[rec["class"]] = counts.get(rec["class"], 0) + 1
        if "checker" in rec:
            checker[rec["checker"]] += 1
        if "o1_checker" in rec:
            o1checker[rec["o1_checker"]] += 1
        flag = rec["class"]
        if flag not in ("ok", "ok-no-o2-loop", "o1-refused"):
            print(f"seed {seed}: {flag} {json.dumps({k: rec[k] for k in rec if k in ('detail', 'o1_diff', 'o2_diff', 'checker_detail')})[:800]}")
        if args.emit_corpus and rec["class"] in ("ok", "ok-no-o2-loop", "MISCOMPILE-O2", "CHECKER-UNSOUND"):
            out = Path(args.emit_corpus) / f"s{seed:04d}"
            out.mkdir(parents=True, exist_ok=True)
            d = work / f"s{seed}"
            shutil.copyfile(d / "program.cairo", out / "program.cairo")
            for f in ("base.casm.json", "o1.casm.json"):
                doc = json.loads((d / f).read_text())
                doc.pop("statements", None)
                for ins in doc["instructions"]:
                    ins.pop("text", None)
                    ins.pop("pc", None)
                (out / f).write_text(json.dumps(doc, separators=(",", ":")) + "\n")
            (out / "expected.json").write_text(json.dumps({"seed": seed, "class": rec["class"],
                                                           "checker": rec.get("checker"),
                                                           "upstream": rec["expected"]}, indent=1) + "\n")
    summary = {"seeds": f"{a}:{b}", "n": ns, "classes": counts, "checker_on_o2_outputs": checker, "o1_loop_checker": o1checker, "work": str(work)}
    print(json.dumps(summary))
    if args.report:
        Path(args.report).write_text(json.dumps({"summary": summary, "records": records}, indent=1) + "\n")
    bad = counts.get("CHECKER-UNSOUND", 0) + counts.get("MISCOMPILE-O2", 0) + counts.get("MISCOMPILE-O1", 0) \
        + counts.get("O1-CRASH", 0) + counts.get("O1-BUG-unlowerable", 0)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
