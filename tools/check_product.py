"""Exercise the checked narrow product on real lowerings, overflow inputs and altered evidence."""

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import os
from copy import deepcopy
import json
from pathlib import Path
import random
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _optimizer import rewrite  # noqa: E402

ROOT = Path(__file__).resolve().parents[1]
R = 2**128


def run(*command, code=0):
    p = subprocess.run(command, capture_output=True, timeout=90)
    if p.returncode != code:
        raise ValueError(f"{command}: expected {code}, got {p.returncode}: {p.stderr[:500]}")
    return p.stdout


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def controls(args, folder, paths):
    """Recompute the plan and compare every changed instruction, hint and edge."""
    s, a, b, cert = [json.loads(path.read_bytes()) for path in paths]
    start, stop = cert["start"], cert["stop"]
    check = [args.check, "casm-product"]
    bad = folder / "altered"
    count = 0

    def reject(index, doc):
        nonlocal count
        bad.write_text(json.dumps(doc))
        trial = list(paths)
        trial[index] = bad
        run(*check, *trial, code=1)
        count += 1

    for idx, doc in enumerate([a, b], start=1):
        reject(idx, dict(doc, gas=True))
        for i, ins in enumerate(doc["instructions"]):
            # No change in size or layout, including mutations to the
            # retained hint and each individual arithmetic constraint.
            if start-4 <= ins["pc"] < (stop if idx == 1 else stop-21):
                altered = deepcopy(doc)
                item = altered["instructions"][i]
                if item["hints"]:
                    item["hints"] = []
                else:
                    item["inc_ap"] = not item["inc_ap"]
                reject(idx, altered)
    for key in ("statement", "start", "stop", "index"):
        reject(3, dict(cert, **{key: cert[key]+1}))
    reject(3, dict(cert, post=cert["post"][1:]))
    reject(3, dict(cert, lhs=cert["rhs"]))
    wrong = deepcopy(s)
    token = wrong["statements"][cert["statement"]+1]["Invocation"]["args"][1]
    token["id"] += 1
    reject(0, wrong)
    wrong = deepcopy(a)
    wrong["statements"][cert["statement"]+1] += 1
    reject(1, wrong)
    # A branch reaching the hint directly would bypass the literal.
    if folder.name == "dict":
        altered = deepcopy(a)
        call = next(ins for ins in altered["instructions"] if ins["pc"] < start and "Jnz" in ins["body"])
        call["body"]["Jnz"]["jump_offset"]["Immediate"] = hex(start - 2 - call["pc"])
        reject(1, altered)
        targets = []
        for i, ins in enumerate(b["instructions"]):
            if ins["pc"] < start + 9:
                continue
            for hint in ins["hints"]:
                c = hint.get("Felt252DictEntryInit", {}).get("key", {}).get("Deref")
                if c and c["register"] == "AP":
                    targets.append(i)
        require(targets, "no deep dictionary hint access")
        for i in targets:
            altered = deepcopy(b)
            item = altered["instructions"][i]
            item["hints"][0]["Felt252DictEntryInit"]["key"]["Deref"]["offset"] -= 12
            reject(2, altered)
        altered = deepcopy(b)
        call = next(ins for ins in altered["instructions"] if ins["pc"] < start
                    and "Call" in ins["body"] and int(ins["body"]["Call"]["target"]["Immediate"], 0)
                    + ins["pc"] > stop)
        call["body"]["Call"]["target"]["Immediate"] = "0x0"
        reject(2, altered)
    else:
        # A live old temporary, an escaping RC pointer and a non-narrow factor.
        for index, doc, pc in [(1, a, stop), (2, b, start+9)]:
            altered = deepcopy(doc)
            j = next(ins for ins in altered["instructions"] if ins["pc"] == pc)
            j["body"]["Jnz"]["condition"]["offset"] = -1
            reject(index, altered)
        altered = deepcopy(a)
        literal = next(ins for ins in altered["instructions"] if ins["pc"] == start-4)
        literal["body"]["AssertEq"]["b"]["Immediate"] = hex(2**64)
        reject(1, altered)
        altered = deepcopy(a)
        store = next(ins for ins in altered["instructions"] if ins["pc"] > stop and
                     "BinOp" in ins["body"].get("AssertEq", {}).get("b", {}))
        store["body"]["AssertEq"]["b"]["BinOp"]["b"]["Immediate"] = "0x8"
        reject(1, altered)
    return count


def exercise(args, folder, name, expr, arity, samples):
    folder.mkdir()
    src = folder / f"{name}.cairo"
    if name == "dict":
        src.write_bytes((ROOT / "bench/parity/dict_transfers/program.cairo").read_bytes())
    else:
        params = "x: u128" + (", y: u128" if arity == 2 else "")
        src.write_text(f"fn main({params}) -> u128 {{ {expr} }}\n")
    s, a, b, cert = [folder / k for k in ("sierra", "old", "new", "cert")]
    run(args.oracle, "compile", src, "--no-gas", "-o", s)
    run(args.vm, "casm", s, "-o", a)
    action = (args.hc, args.opt, args.check, "product", s, a, b, cert)
    stats = Counter()
    if not samples:
        b.write_text("keep")
        require(not rewrite(*action), "accepted an unsupported product")
        require(b.read_text() == "keep" and not cert.exists(), "declined rewrite published output")
        stats["refused"] += 1
        return stats
    require(rewrite(*action), f"no product rewrite in {name}")
    verdict = run(args.check, "casm-product", s, a, b, cert)
    require(b"accepted: casm-product," in verdict, "missing verifier decision")
    if name in ("left", "dict"):
        stats["rejected"] = controls(args, folder, (s, a, b, cert))
    for values in samples:
        flags = [k for x in values for k in ("--arg", str(x))]
        old, new = [json.loads(run(args.vm, "run", s, "--casm", doc, *flags)) for doc in (a, b)]
        for k in ("status", "values", "gas_consumed", "gas_counter", "memory_holes"):
            require(new[k] == old[k], f"{name}{values}: different {k}")
        steps = old["steps"] - new["steps"]
        before, after = (dict(r["builtins"]) for r in (old, new))
        cells = before.pop("range_check_builtin", 0) - after.pop("range_check_builtin", 0)
        require(steps >= 0 and steps % 16 == 0 and cells == 6 * (steps // 16)
                and before == after, f"{name}{values}: resource mismatch")
        require(new["bytecode_len"] + 21 == old["bytecode_len"], "unexpected static size")
        if arity == 1:
            factor = 2**64 - 1 if name == "large" else 10
            product = values[0] * factor
            require(steps == 16 and ((new["status"] == "panic") == (product >= R)), "wrong overflow")
            if product < R:
                require(new["values"] == [str(product)], "wrong exact product")
        stats[new["status"]] += 1
    return stats


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    for key in ("hc", "oracle", "vm", "check", "opt"):
        ap.add_argument(key, type=Path)
    args = ap.parse_args()
    rng = random.Random(21906)

    def inputs(scale):
        q = (R - 1) // scale
        return [(x,) for x in [0, 1, 2, q-1, q, q+1, R-2, R-1, *[rng.randrange(R) for _ in range(12)]]]

    pairs = [(0, 0), (0, 1), (1, 1), (R-1, 1), (R-1, R-1), (R//10, 0),
             (7, R-20), (R//17, 1), *[(rng.randrange(R//9), rng.randrange(R//10)) for _ in range(16)]]
    tasks = [
        ("left", "x * 10", 1, inputs(10)), ("right", "10 * x", 1, inputs(10)),
        ("large", "x * 18446744073709551615", 1, inputs(2**64 - 1)),
        ("addition", "x * 3 + y", 2, pairs), ("before", "(x + y) * 17", 2, pairs),
        ("double", "x * 9 + y * 10", 2, pairs),
        ("dict", None, 3, [(0, 0, 0), (1, 0, 11), (3, 7, 0), (8, 8, 100), (8, 8, 101),
                           (5, 9, 37), (4, 5, R-1), (7, 20, 15), (12, 29, 124)]),
        ("limit", "x * 18446744073709551616 + y", 2, []), ("general", "x * y", 2, [])]
    with tempfile.TemporaryDirectory(prefix="hc-product-") as tmp, ThreadPoolExecutor(int(os.getenv("HC_CHECK_JOBS", "3"))) as pool:
        counts = sum(pool.map(lambda task: exercise(args, Path(tmp)/task[0], *task), tasks), Counter())
    require(all(counts[k] for k in ("success", "panic", "refused", "rejected")), "missing test class")
    print("product:", dict(counts))


if __name__ == "__main__":
    main()
