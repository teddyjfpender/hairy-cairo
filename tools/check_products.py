"""End-to-end universal proofs and refusal controls for both native compilers."""

import argparse
import hashlib
import json
from pathlib import Path
import random
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
VERSIONS = ("2.19.6", "2.22.0")
FLAGS = ("--no-gas", "--json")


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def run(*args, refusal=None):
    result = subprocess.run(args, capture_output=True, cwd=ROOT)
    if refusal is None:
        require(result.returncode == 0, (args, result.stderr.decode()))
        return result.stdout
    require(result.returncode == 1 and refusal in result.stderr.decode(), (args, result.stderr.decode()))
    return result.stderr.decode()


def generate(seed):
    rng = random.Random(seed)
    a, b, c = rng.sample(["x", "y", "z"], 3)
    name = "sum" + str(rng.randrange(1 << 28))
    decl = "fn main(x: felt252, y: felt252, z: felt252) -> felt252 "
    add = f"{a} * {b} + {c} * {a}"
    sub = f"{b} * {a} - {c} * {a}"
    return {
        "factor": decl + "{ " + add + " }",
        "branches": decl + f"{{ if {b} == 0 {{ {add} }} else {{ {sub} }} }}",
        "eliminate": decl + f"{{ if {c} == 0 {{ {add} }} else {{ {add} }} }}",
        "correlated": decl + ("{ if x != y { x * y + z * x } else { x * y + z * x + z + z + z } }"),
        "calls": ("#[inline(never)]\n" + decl.replace("main", name) + "{ " + add + " }\n"
                  + decl + f"{{ {name}(x, y, z) + x }}"),
    }


def exercise(tools, root):
    checker = tools.checker
    frozen = hashlib.sha256(checker.read_bytes()).hexdigest()
    cases = generate(tools.seed)
    cmd = [sys.executable, "-I", ROOT / "tools/prove_products.py", "--hs", tools.hs,
           "--rust", tools.rust, "--checker", checker]
    summary = {"seed": tools.seed, "checker": frozen, "cases": {}, "refusals": []}
    for label, program in cases.items():
        src, out = root / (label + ".cairo"), root / label
        src.write_text(program + "\n")
        if label == "correlated":
            # Overlapping min/max bounds require relating the tests x-y and y-x.
            alternate = root / "alternate.cairo"
            alternate.write_text(program.split("{")[0] +
                                 "{ if y == x { x * (y + z) + z + z + z } else { x * (y + z) } }")
            run(*cmd, src, "--out", out, "--candidate", alternate, "--policy", "strict")
        else:
            run(*cmd, src, "--out", out, "--optimize")
        proof = json.loads((out / "proofs.json").read_bytes())
        require(set(proof["proofs"]) == set(VERSIONS), "missing release")
        summary["cases"][label] = {"original": program, "proposal": (out / "candidate.cairo").read_text(),
                                   "proofs": {}}
        for version in VERSIONS:
            d = out / version
            results = proof["proofs"][version]
            require(len(results) == 3, "missing product")
            for key, record in results.items():
                left, right = key.split("-to-")
                mode = "strict" if right.startswith("new-") else "equivalent"
                receipt = json.loads(run(checker, "unit-compare", version, src, mode, d / left, d / right, *FLAGS))
                require(receipt == record and record["policy"] == mode, "non-reproducible receipt")
                rows = record["entries"]
                require(len(rows) == (2 if label == "calls" else 1) and rows[-1]["entry"] == "main",
                        "incomplete unit")
                if mode == "strict" and label == "correlated":
                    require(rows[0]["candidate"]["max_steps"] >= rows[0]["baseline"]["min_steps"],
                            "fixture no longer requires path correlation")
                summary["cases"][label]["proofs"].setdefault(version, {})[key] = rows
    for version, other in zip(VERSIONS, reversed(VERSIONS), strict=True):
        d = root / "factor" / version
        src = root / "factor.cairo"
        a, b = d / "haskell", d / "rust"

        def reject(label, statement, left, right, reason, mode="equivalent"):
            diagnostic = json.loads(run(checker, "unit-compare", version, statement, mode, left,
                                        right, *FLAGS, refusal=reason))
            require(diagnostic["scope"] == "refused", diagnostic)
            summary["refusals"].append([version, label, diagnostic["obligation"]])

        # The longer branch improves. The shorter one is unchanged.
        tie = root / "tie.cairo"
        tie.write_text(cases["correlated"].replace("x * y + z * x + z + z + z", "x * (y + z) + z + z + z"))
        alternate = root / ("tie-" + version)
        run(*cmd, tie, "--target-cairo", version, "--out", alternate)
        before = root / "correlated" / version / "rust"
        after = alternate / version / "rust"
        original = root / "correlated.cairo"
        reject("tie on one path", original, before, after, "step policy", "strict")
        run(checker, "unit-compare", version, original, "non-increasing", before, after, *FLAGS)
        reject("strict tie", src, a, a, "step policy", "strict")
        reject("regression", src, d / "new-rust", b, "step policy", "non-increasing")
        reject("unrecognized policy", src, a, b, "unknown step policy", "sampled")
        reject("target profile", src, a, root / "factor" / other / "rust",
               "profile mismatch")
        bad = root / "wrong.cairo"
        bad.write_text(cases["factor"].replace(" + ", " - "))
        reject("common wrong result", bad, a, b, "source result disagrees")
        bad.write_text(cases["factor"].replace("{ ", "{ 0 - (").replace(" }", ") }"))
        reject("sign flip on result", bad, a, b, "source result disagrees")
        reject("wrong candidate", src, a, root / "branches" / version / "rust", "candidate statement")
        bad.write_text(cases["factor"] + "\nfn hidden() -> felt252 { 9 }\n")
        reject("omitted function", bad, a, b, "function counts differ")
        lir = b / "lir.json"
        saved = lir.read_bytes()
        lir.write_bytes((d / "new-rust" / "lir.json").read_bytes())
        reject("stale LIR", src, a, b, "candidate:")
        lir.write_bytes(saved)
        data = json.loads(run(checker, "entry-compare", version, src, "main", "non-increasing",
                              "0", a, "0", d / "new-rust", *FLAGS))
        require(data["scope"] == "all-source-field-inputs" and "entries" not in data, data)
        run(checker, "entry-compare", version, src, "main", "equivalent", "0", a, "777", b,
            *FLAGS, refusal="requested id")
        # A hidden bad helper is invisible at the selected entry. Full coverage must reject it.
        unused = root / "unused.cairo"
        unused.write_text("fn extra(x: felt252) -> felt252 { x + 1 }\n" + cases["factor"])
        folder = root / ("unused-" + version)
        run(*cmd, unused, "--target-cairo", version, "--out", folder)
        bad.write_text(unused.read_text().replace("x + 1", "x + 2"))
        x, y = folder / version / "haskell", folder / version / "rust"
        run(checker, "entry-compare", version, bad, "main", "equivalent", "1", x, "1", y, *FLAGS)
        reject("wrong unused helper", bad, x, y, "extra (id 0)")
    stopped = root / "refused"
    run(*cmd, root / "factor.cairo", "--candidate", root / "branches.cairo", "--out", stopped,
        refusal="candidate statement")
    require(not stopped.exists(), "refusal published output")
    require(frozen == hashlib.sha256(checker.read_bytes()).hexdigest(), "checker changed")
    return summary


def main():
    parser = argparse.ArgumentParser()
    for name in ("checker", "hs", "rust"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--seed", type=int, default=3521)
    parser.add_argument("--report", type=Path)
    tools = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        report = exercise(tools, Path(tmp))
    if tools.report:
        tools.report.parent.mkdir(parents=True, exist_ok=True)
        tools.report.write_text(json.dumps(report, indent=2) + "\n")
    print(f"{len(report['cases'])} units on both versions, {len(report['refusals'])} unit refusals, "
          "selected-entry checks and failed publication checked")


if __name__ == "__main__":
    main()
