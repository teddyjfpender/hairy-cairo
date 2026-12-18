"""Exercise guarded folds on the pinned VM, including their original panic exits."""

from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
from copy import deepcopy
import json
from pathlib import Path
from random import Random
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_sierra import casm  # noqa: E402

ROOT = Path(__file__).resolve().parents[1]
U32 = 1 << 32
U64 = 1 << 64


def run(*cmd, expect=0):
    p = subprocess.run(cmd, capture_output=True, timeout=40)
    if p.returncode != expect:
        raise RuntimeError(f"expected {expect}, got {p.returncode} from {cmd} "
                           f"{(p.stdout + p.stderr).decode(errors='replace')[:480]}")
    return p.stdout


def cases():
    rng = Random(2301)
    ordinary = (ROOT / "bench/o1/workloads/u128_checked.cairo").read_text()
    runtime = (ROOT / "bench/parity/u128_checked/program.cairo").read_text()
    yield "square", ordinary, [(n,) for n in (0, 1, 2, 3, 7, 29, 98, 300)]
    edge = [(0, U64-1, U64-1), (1, U64-1, U32-1), (1, 1, U32),
            (2, U32-1, 0), (2, U32, 0), (2, U64-1, 1), (3, U64-1, 0),
            (U64-1, 1, U32), (300, 1000, 5), (65, 0, U32-1)]
    randoms = [(rng.randrange(90), rng.randrange(1 << 27), rng.randrange(U32)) for _ in range(24)]
    yield "opaque", runtime, edge + randoms
    # Changing both constants exercises the length guard and wide accumulator:
    # a one-term sum can fit when the second addition panics.
    altered = runtime.replace("1000003", str(U64-1)).replace("x * x + 7", f"x * x + {U32-1}")
    yield "large", altered, [(n, 0, x) for n in (0, 1, 2, 4) for x in (3, U32-1, U32)]

    ordinary = (ROOT / "bench/o1/workloads/div12289.cairo").read_text()
    runtime = (ROOT / "bench/parity/div12289/program.cairo").read_text()
    yield "quotients", ordinary, [(n,) for n in (0, 1, 2, 3, 31, 255, 256, 257, 258)]
    edge = [(0, U32-1, U32-1), (1, 0, 0), (1, U32-1, U32-1),
            (2, 1, U32-2), (2, U32-1, 1), (3, U32-1, 0), (U32-1, U32-1, 1),
            (256, 16777213, 12345), (89, 0, U32-1), (100, 12289, 12289)]
    randoms = [(rng.randrange(65), rng.randrange(1 << 26), rng.randrange(U32)) for _ in range(36)]
    yield "division", runtime, edge + randoms
    # A small divisor limits the quotient sum and a large one limits
    # the residue sum. Both can send a normal input to the fallback.
    for divisor in (3, 10007, 65537, U32-1):
        yield f"mod{divisor}", runtime.replace("12289", str(divisor)), [
            (n, a, b) for n in (1, 2, 5, 19) for a, b in ((0, U32-2), (7, 5), (621, 804))]

    ordinary = (ROOT / "bench/o1/workloads/recurrence.cairo").read_text()
    runtime = (ROOT / "bench/parity/recurrence/program.cairo").read_text()
    yield "scalar", ordinary, [(n,) for n in (0, 1, 2, 3, 8, 9, 17, 256)]
    probes = [(17, n) for n in (0, 1, 2, 7, 8, 9, 63, 64, 65, 256, 511, 512, 513)]
    probes += [(x, n) for n in (0, 1, 5) for x in (0, 12288, 12289, 65536, U32-1)]
    probes += [(rng.randrange(12289), rng.randrange(290)) for _ in range(14)]
    yield "recurrence", runtime, probes
    for a, b, m in [(9, 3, 29), (37, 11, 144), (2, 1, 1 << 31)]:
        text = runtime.replace("65537", str(a)).replace("23)", f"{b})").replace("12289", str(m))
        yield f"affine{m}", text, [(x, n) for x in (0, m-1, m) for n in (0, 1, 8, 23, 64)]


def full_width(vm, src, new):
    # Use cycle detection, independent of the compiler's bit decomposition.
    seen = {}
    values = []
    x = 11
    while x not in seen:
        seen[x] = len(values)
        values.append(x)
        x = (x*65537+23) % 12289
    start, period = seen[x], len(values) - seen[x]
    counts = [2**k+d for k in range(8, 32) for d in (-1, 0, 1)] + [U32-1, 0xAAAAAAAA, 0x55555555]
    for n in counts:
        index = n if n < start else start + (n-start) % period
        got = json.loads(run(vm, "run", src, "--casm", new, "--arg", "11", "--arg", str(n)))
        if got["status"] != "success" or got["values"] != [str(values[index])]:
            raise RuntimeError(f"full-width recurrence at {n} differs: {got}")
    return len(counts)


def mutations(check, loc, docs):
    s, before, after, cert = [json.loads(p.read_bytes()) for p in docs]
    n = len(after["instructions"]) - len(before["instructions"])
    edits = []

    def edit(i, path, val):
        obj = deepcopy((s, before, after, cert)[i])
        ref = obj
        for k in path[:-1]:
            ref = ref[k]
        ref[path[-1]] = val
        edits.append((i, obj))

    # Flip AP motion throughout the entry and remove each hint in turn.
    # Sample offsets across the 32 repeated binary steps of a recurrence.
    for k, row in enumerate(after["instructions"][:n]):
        if n < 150 or k % 5 == 0 or k == n-1:
            edit(2, ["instructions", k, "inc_ap"], not row["inc_ap"])
        if row["hints"]:
            edit(2, ["instructions", k, "hints"], [])
    for idx, doc in ((1, before), (2, after)):
        end = len(doc["instructions"]) - 1
        edit(idx, ["instructions", end, "inc_ap"], not doc["instructions"][end]["inc_ap"])
        edit(idx, ["functions", 0, "params"], doc["functions"][0]["params"] + 1)
        edit(idx, ["gas"], True)
    for k in cert:
        edit(3, [k], None)
    for k, item in enumerate(s["libfunc_declarations"]):
        if item["long_id"]["generic_id"] in {"u64_overflowing_add", "u32_safe_divmod", "int_range_pop_front"}:
            edit(0, ["libfunc_declarations", k, "long_id", "generic_id"], "unrecognized")

    def reject(pair):
        k, (idx, obj) = pair
        paths = list(docs)
        paths[idx] = loc / f"edit-{k}"
        paths[idx].write_text(json.dumps(obj))
        run(check, "casm-fold", *paths, expect=1)
        paths[idx].unlink()

    with ThreadPoolExecutor(3) as pool:
        list(pool.map(reject, enumerate(edits)))
    return len(edits)


def exercise(bins, root, item):
    hc, oracle, vm, check, fold = bins
    name, text, samples = item
    loc = root / name
    loc.mkdir()
    src = loc / "example.cairo"
    src.write_text(text)
    docs = [loc / f"{k}.json" for k in ("sierra", "old", "fast", "proof")]
    s, old, new, proof = docs
    run(oracle, "compile", src, "-o", s, "--no-gas")
    run(vm, "casm", s, "-o", old)
    run(fold, s, old, "-o", new, "--cert", proof, "--checker", check)
    run(check, "casm-fold", *docs)
    run(hc, "assemble-ir", new, "-o", loc / "rust")
    run(vm, "artifact", new, "-o", loc / "reference")
    if casm(loc / "rust") != casm(loc / "reference"):
        raise RuntimeError(f"reassembly differs on {name}")
    panics = wins = 0
    for inputs in samples:
        argv = [a for x in inputs for a in ("--arg", str(x))]
        base, fast = [json.loads(run(vm, "run", s, "--casm", f, *argv)) for f in (old, new)]
        for r in (base, fast):
            r["builtins"].pop("range_check_builtin", None)
        if any(fast[k] != base[k] for k in ("status", "values", "gas_consumed", "builtins")):
            raise RuntimeError(f"incorrect fold {name} {inputs}: {base} vs {fast}")
        panics += fast["status"] == "panic"
        wins += fast["steps"] < base["steps"]
    if name in ("opaque", "division", "recurrence") and not (panics and wins):
        raise RuntimeError("expected both fast and panic paths")
    checks = mutations(check, loc, docs) if name in ("opaque", "division", "recurrence") else 0
    # An altered transition or gas policy must never obtain the original plan.
    if name == "opaque":
        for flags, source in (([], text), (["--no-gas"], text.replace("x * x", "x * 2"))):
            src.write_text(source)
            run(oracle, "compile", src, "-o", s, *flags)
            run(check, "plan-fold", s, expect=3)
            run(fold, s, old, "-o", loc / "declined", "--cert", loc / "unused", "--checker", check, expect=3)
            if (loc / "declined").exists() or (loc / "unused").exists():
                raise RuntimeError("declined fold wrote output")
    full = full_width(vm, s, new) if name == "recurrence" else 0
    return len(samples), panics, checks, full


def main():
    if len(sys.argv) != 6:
        sys.exit("check_fold.py HC ORACLE O2_RUN CHECK FOLD")
    bins = [Path(p).resolve() for p in sys.argv[1:]]
    with tempfile.TemporaryDirectory() as temp, ThreadPoolExecutor(3) as pool:
        rows = list(pool.map(lambda item: exercise(bins, Path(temp), item), cases()))
    tests, panics, changes, full = map(sum, zip(*rows))
    print(f"fold: {tests} VM comparisons including {panics} panics, {full} full-width counts, {changes} mutations rejected")


if __name__ == "__main__":
    main()
