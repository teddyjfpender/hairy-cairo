"""Differential tests of the sort recognizer, full result buffers and fallback."""

from concurrent.futures import ThreadPoolExecutor
import os
from copy import deepcopy
from itertools import product
import json
from pathlib import Path
from random import Random
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_fold import ROOT, casm, mutations, run  # noqa: E402

EXAMPLE = (ROOT / "bench/parity/array_sort/program.cairo").read_text()


def arbitrary(bits: int, length: int) -> str:
    # Keep the algorithm but replace both the input generator and result
    # projection. Every scalar is a runtime argument and every item returns.
    function = EXAMPLE[EXAMPLE.index("fn one_pass"):EXAMPLE.index("fn main")]
    driver = EXAMPLE[EXAMPLE.index("    loop {"):EXAMPLE.index("    let mut check")]
    names = [f"x{k}" for k in range(length)]
    args = ", ".join(f"{x}: u32" for x in names)
    outputs = ", ".join(["u32"] * length)
    observe = ", ".join(f"*values[{k}]" for k in range(length))
    text = (f"{function}fn main({args}) -> ({outputs}) {{\n"
            f"    let mut values: Array<u32> = array![{', '.join(names)}];\n"
            f"{driver}    ({observe})\n}}\n")
    return text.replace("u32", f"u{bits}").replace("one_pass", "exchange")


def samples(bits: int, count: int):
    hi = 2**bits - 1
    rng = Random(9700 + bits)
    yield [hi] * count
    yield [0] * count
    yield list(range(count))
    yield list(reversed(range(count)))
    yield [0, hi] * (count // 2) + ([hi] if count % 2 else [])
    yield [hi, 0] + [hi] * (count-2)
    for _ in range(14):
        yield [rng.randrange(hi + 1) for _ in range(count)]
        yield [rng.randrange(3) for _ in range(count)]
    if count == 5:
        yield from product([0, hi], repeat=count)


def refuse(check, oracle, root):
    """All examples type check. Each changes one required semantic detail."""
    text = arbitrary(32, 7)
    changes = [("carry > next", "carry < next"), ("*values[0]", "*values[1]"),
               ("if !swapped", "if swapped"), ("swapped = false", "swapped = true"),
               ("out.append(next)", "out.append(carry)"), ("carry = next;", "carry = 7;"),
               ("swapped = true;", "swapped = false;"), ("slice(1,", "slice(0,"),
               ("out.append(carry);\n    (out, swapped)", "out.append(0);\n    (out, swapped)")]
    src, s = root / "changed.cairo", root / "changed.json"
    for a, b in changes + [("", "")]:
        altered = text.replace(a, b, 1)
        if a and altered == text:
            raise ValueError(f"ineffective control {a}")
        src.write_text(altered)
        run(oracle, "compile", src, "-o", s, *(["--no-gas"] if a else []))
        run(check, "plan-fold", s, expect=3)
    return len(changes) + 1


def corrupt(check, loc, docs):
    """Perturb all new branches and all redirects to the new entry."""
    _, original, code, _ = [json.loads(p.read_bytes()) for p in docs]
    first = len(code["instructions"]) - len(original["instructions"])
    alterations = 0
    for k, ins in enumerate(code["instructions"]):
        key, body = next(iter(ins["body"].items()))
        if key not in ("Call", "Jnz", "Jump"):
            continue
        if k >= first and body == original["instructions"][k-first]["body"].get(key):
            continue
        altered = deepcopy(code)
        altered["instructions"][k]["inc_ap"] = not ins["inc_ap"]
        if k >= first:
            altered["instructions"][k]["body"] = original["instructions"][k-first]["body"]
            altered["instructions"][k]["inc_ap"] = ins["inc_ap"]
        else:
            target = altered["instructions"][k]["body"][key]
            field = "target" if "target" in target else "jump_offset"
            if field not in target:
                raise ValueError(f"unknown control transfer {ins}")
            target[field] = {"Immediate": "0x0"}
        bad = loc / "corrupt.json"
        bad.write_text(json.dumps(altered))
        run(check, "casm-fold", docs[0], docs[1], bad, docs[3], expect=1)
        alterations += 1
    if alterations < 10:
        raise ValueError("missing control flow coverage")
    return mutations(check, loc, docs) + alterations


def test_width(bins, root, bits, count):
    hc, oracle, vm, check, fold = bins
    loc = root / f"u{bits}"
    loc.mkdir()
    src = loc / "unseen.cairo"
    src.write_text(arbitrary(bits, count))
    docs = [loc / f"{k}.json" for k in ("sierra", "old", "fast", "proof")]
    s, old, new, proof = docs
    run(oracle, "compile", src, "-o", s, "--no-gas")
    run(vm, "casm", s, "-o", old)
    run(fold, s, old, "-o", new, "--cert", proof, "--checker", check)
    run(check, "casm-fold", *docs)
    plan = json.loads(proof.read_bytes())
    if plan["kind"] != "merge" or plan["element"] != f"u{bits}":
        raise ValueError(f"wrong plan {plan}")
    run(hc, "assemble-ir", new, "-o", loc / "rust")
    run(vm, "artifact", new, "-o", loc / "reference")
    if casm(loc / "rust") != casm(loc / "reference"):
        raise ValueError("assembly mismatch")
    vectors = list(samples(bits, count))
    for xs in vectors:
        argv = [a for x in xs for a in ("--arg", str(x))]
        reference, actual = [json.loads(run(vm, "run", s, "--casm", f, *argv)) for f in (old, new)]
        expected = list(map(str, sorted(xs)))
        if any(r["status"] != "success" or r["values"] != expected for r in [actual, reference]):
            raise ValueError(f"wrong u{bits} sort of {xs}, got {actual} and {reference}")
        if list(xs) == sorted(xs) and actual["steps"] > reference["steps"]:
            raise ValueError("sorted data regressed")
    return len(vectors), (corrupt(check, loc, docs) if bits == 128 else 0)


def main():
    if len(sys.argv) != 6:
        sys.exit("check_sort.py HC ORACLE O2_RUN CHECK FOLD")
    bins = [Path(p).resolve() for p in sys.argv[1:]]
    with tempfile.TemporaryDirectory() as tmp, ThreadPoolExecutor(int(os.getenv("HC_CHECK_JOBS", "3"))) as pool:
        root = Path(tmp)
        tests = [(8, 5), (16, 6), (32, 11), (64, 13), (128, 8)]
        jobs = [pool.submit(test_width, bins, root, *pair) for pair in tests]
        invalid = refuse(bins[3], bins[1], root)
        vectors, changed = map(sum, zip(*(job.result() for job in jobs)))
    print(f"merge: {vectors} full arrays matched across five widths, "
          f"{invalid} source controls and {changed} alterations rejected")


if __name__ == "__main__":
    main()
