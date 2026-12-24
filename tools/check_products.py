"""End-to-end universal proofs and refusal controls for both native compilers."""

import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import random
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
VERSIONS = ("2.22.0",)
# An unsupported release, for the target control.
OTHER = "2.21.0"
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


def batch(seed):
    """Exercise the same rules under a larger method table and fresh operands."""
    rng = random.Random(seed)
    declarations = []
    for i in range(96):
        a, b, c = rng.sample("xyz", 3)
        sign = rng.choice("+-")

        def expression():
            left = rng.choice([f"{a} * {b}", f"{b} * {a}"])
            right = rng.choice([f"{a} * {c}", f"{c} * {a}"])
            return f"{left} {sign} {right}"

        body = expression()
        if i % 3 == 0:
            body = f"if {b} == 0 {{ {body} }} else {{ {expression()} + {rng.randint(10, 300)} }}"
        declarations.append(f"fn test{i}(x: felt252, y: felt252, z: felt252) -> felt252 {{ {body} }}")
    declarations.append("fn main(x: felt252, y: felt252, z: felt252) -> felt252 { test4(y, z, x) + test11(x, y, z) }")
    return "\n".join(declarations) + "\n"


def exercise_batch(tools, root, cmd, independent):
    source, out = root / "batch.cairo", root / "batch"
    source.write_text(batch(tools.batch_seed))
    run(*cmd, source, "--optimize", "--out", out)
    proofs = json.loads(run(*independent, source, "--replay", out, "--policy", "strict"))
    summary = {"seed": tools.batch_seed, "source_sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
               "candidate_sha256": hashlib.sha256((out / "candidate.cairo").read_bytes()).hexdigest(),
               "profiles": {}}
    for version in VERSIONS:
        by_product = {}
        for product in ("haskell", "rust"):
            proof = proofs[version][product + "-to-new-" + product]
            entries = proof["entries"]
            require(proof["policy"] == "strict" and len(entries) == 97, "incomplete batch")
            counts = Counter((r["baseline"]["min_steps"], r["baseline"]["max_steps"],
                              r["candidate"]["min_steps"], r["candidate"]["max_steps"]) for r in entries)
            by_product[product] = {
                "declarations": len(entries),
                "baseline_casm_sha256": proof["baseline"]["backend"]["casm_sha256"],
                "candidate_casm_sha256": proof["candidate"]["backend"]["casm_sha256"],
                "bounds": [{"before": [a, b], "after": [c, d], "count": count}
                           for (a, b, c, d), count in sorted(counts.items())],
            }
        summary["profiles"][version] = by_product
    return summary


def exercise(tools, root):
    checker = tools.checker
    frozen = hashlib.sha256(checker.read_bytes()).hexdigest()
    cases = generate(tools.seed)
    cmd = [sys.executable, "-I", ROOT / "tools/prove_products.py", "--hs", tools.hs,
           "--rust", tools.rust, "--checker", checker]
    independent = [*cmd[:3], "--checker", checker]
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
        replay = [*independent, src, "--replay", out]
        require(json.loads(run(*replay, "--policy", "strict")) == proof["proofs"], "independent replay")
        if label == "factor":
            run(*replay, refusal="missing policy")
            run(*replay, "--policy", "equivalent", refusal="replay differs")
            saved = (out / "proofs.json").read_bytes()
            changed = json.loads(saved)
            del changed["proofs"][VERSIONS[0]]["haskell-to-new-haskell"]
            (out / "proofs.json").write_text(json.dumps(changed))
            run(*replay, "--policy", "strict", refusal="replay differs")
            (out / "proofs.json").write_bytes(saved)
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
    for version in VERSIONS:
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
        foreign = root / ("foreign-" + version)
        shutil.copytree(b, foreign)
        cert = foreign / "cert.json"
        cert.write_text(json.dumps(dict(json.loads(cert.read_bytes()), upstream="cairo-lang-" + OTHER)))
        reject("target profile", src, a, foreign, f"unsupported upstream cairo-lang-{OTHER}")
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
    # Exercise the binary-change workflow with an identical toolchain. It
    # must pass the weak policy, and is never a strict improvement.
    updated = root / "update"
    program = root / "factor.cairo"
    opts = ["--new-hs", tools.hs, "--new-rust", tools.rust, "--target-cairo", VERSIONS[0]]
    run(*cmd, program, *opts, "--policy", "non-increasing", "--out", updated)
    run(*independent, program, "--replay", updated, "--policy", "non-increasing", "--target-cairo", VERSIONS[0])
    run(*independent, program, "--replay", updated, "--policy", "strict", "--target-cairo", VERSIONS[0],
        refusal="step policy")
    run(*independent, program, "--replay", root / "unused-2.22.0", "--target-cairo", VERSIONS[0],
        refusal="different original source")
    run(*independent, unused, "--replay", folder, "--target-cairo", version)
    stopped = root / "refused"
    run(*cmd, root / "factor.cairo", "--candidate", root / "branches.cairo", "--out", stopped,
        refusal="candidate statement")
    require(not stopped.exists(), "refusal published output")
    summary["batch"] = exercise_batch(tools, root, cmd, independent)
    require(frozen == hashlib.sha256(checker.read_bytes()).hexdigest(), "checker changed")
    return summary


def main():
    parser = argparse.ArgumentParser()
    for name in ("checker", "hs", "rust"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--seed", type=int, default=3521)
    parser.add_argument("--batch-seed", type=int, default=78591)
    parser.add_argument("--report", type=Path)
    tools = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        report = exercise(tools, Path(tmp))
    if tools.report:
        tools.report.parent.mkdir(parents=True, exist_ok=True)
        tools.report.write_text(json.dumps(report, indent=2) + "\n")
    print(f"{len(report['cases'])} units plus 97 declarations, {len(report['refusals'])} unit refusals, "
          "selected-entry checks and failed publication checked")


if __name__ == "__main__":
    main()
