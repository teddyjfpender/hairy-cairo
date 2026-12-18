"""Exercise guarded folds on the pinned VM, including their original panic exits."""

from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
import os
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
PRIME = 2**251 + 17*2**192 + 1


def binary_call(name, first, second, expr, direct):
    body = (f"fn {name}(n: felt252) -> felt252 {{\n"
            f"    if n == 0 {{ {first} }} else if n == 1 {{ {second} }} else {{ {expr} }}\n"
            "}\n")
    if direct:
        return body.replace(name + "(", "main(")
    return body + f"fn main(n: felt252) -> felt252 {{ {name}(n) }}\n"



def run(*cmd, expect=0):
    p = subprocess.run(cmd, capture_output=True, timeout=40)
    if p.returncode != expect:
        raise RuntimeError(f"expected {expect}, got {p.returncode} from {cmd} "
                           f"{(p.stdout + p.stderr).decode(errors='replace')[:480]}")
    return p.stdout


def cases():
    # All four coefficient layouts, both bias layouts, direct and
    # forwarding entries, negative weights and near-modulus constants.
    for i, (first, second, a, b, c, direct) in enumerate([
            (2, 1, 1, 1, 0, True), (6, 7, 1, 1, 19, False),
            (11, 8, 2, 1, 0, False), (13, 3, 1, 5, 0, True),
            (100, 5, 2, 3, 0, False), (17, 19, 1, 4, 5, False),
            (3, 9, 7, 1, 11, False), (PRIME-2, PRIME-9, 37, 243, 127, False),
            (13, 5, 0, 0, 23, True)]):
        helper = f"combine_{i}"
        expr = f"{b} * {helper}(n-2) + {helper}(n-1) * {a} + {c}"
        text = binary_call(helper, first, second, expr, direct)
        yield f"second_order{i}", text, [(n,) for n in (0, 1, 2, 3, 4, 8, 11)]
    yield "subtract", binary_call("lag", 13, 28, "3 * lag(n-2) - lag(n-1) - 11", False), [
        (n,) for n in (0, 1, 2, 3, 4, 8, 12)]
    rng = Random(2301)
    wide = (ROOT / "bench/parity/u256_arith/program.cairo").read_text()
    radix, count, factor = 2**128, 2**16, 2**104
    # Each guard independently misses, with both successful source
    # executions and panics on the first and later iterations.
    edges = [(0, radix-1, radix-1, radix-1), (1, radix-1, 127, factor-1),
             (2, radix-1, 0, 0), (3, radix-2, 0, 1), (1, 1, 128, 1),
             (1, 1, 0, factor), (1, radix-1, radix-1, 2),
             (2, 1, 2**127, 1), (count, radix-1, 1, 1),
             (radix-1, radix-1, 0, 0), (radix-1, 2, radix-1, 2)]
    edges += [(n, lo, hi, b) for n in (1, 2, 31)
              for lo in (0, radix-count, radix-count+1)
              for hi in (0, 127) for b in (0, factor-1)]
    randoms = [(rng.randrange(50), rng.randrange(radix-count), rng.randrange(128),
                rng.randrange(factor)) for _ in range(28)]
    yield "wide", wide, edges + randoms
    # Change the order of the ABI slots, parameter names and helper name.
    reordered = wide.replace("n: u128, a_low: u128, a_high: u128, b_low: u128",
                             "b_low: u128, n: u128, a_high: u128, a_low: u128")
    yield "reordered", reordered.replace("kernel", "combine").replace("a_low", "start"), [
        (b, n, hi, lo) for n, lo, hi, b in edges[:11] + randoms[:10]]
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


def wide_limits(vm, src, new):
    # Use unbounded Python integers as a second, independent oracle.
    # The largest allowed inputs put the quotient close to 2^120.
    radix = 2**128
    cases = [(n, lo, hi, b) for n in (2**14, 2**16-2, 2**16-1)
             for lo in (0, radix-2**16) for hi in (0, 127) for b in (1, 2**104-1)]
    for n, lo, hi, b in cases:
        value = sum(((hi << 128) + lo + i) * b for i in range(n))
        argv = [a for v in (n, lo, hi, b) for a in ("--arg", str(v))]
        got = json.loads(run(vm, "run", src, "--casm", new, "--standalone", *argv))
        if (got["status"] != "success" or got["values"] != [str(value % radix), str(value // radix)]
                or got["builtins"].get("range_check_builtin") != 7
                or got["memory_holes"] != 0 or got["steps"] > 40):
            raise RuntimeError(f"wide result or guard cost differs at {n, lo, hi, b}: {got}")
    return len(cases)


def dispatch_cases(check, loc, source, cert):
    """Hold the payloads fixed for legacy dispatch and reject other match layouts."""
    matches = {"enum_match", "enum_match_v2"}
    for name in (*sorted(matches), "Box", "Snapshot", "extra"):
        program = deepcopy(source)
        types = program["type_declarations"]
        fresh = max(t["id"]["id"] for t in types) + 1
        for item in program["libfunc_declarations"]:
            decl = item["long_id"]
            if decl["generic_id"] not in matches:
                continue
            if name in matches:
                decl["generic_id"] = name
            elif name == "extra":
                decl["generic_args"] *= 2
            else:
                # A boxed or borrowed match needs a different input and result
                # model, even when the payload cells happen to be the same.
                types.append({"id": {"id": fresh}, "long_id": {
                    "generic_id": name, "generic_args": decl["generic_args"]}})
                decl.update(generic_id="enum_match_v2", generic_args=[{"Type": {"id": fresh}}])
                fresh += 1
        path = loc / f"dispatch-{name}.json"
        path.write_text(json.dumps(program))
        if name in matches:
            if json.loads(run(check, "plan-fold", path)) != cert:
                raise ValueError("ordinary dispatch changed the fold plan")
        else:
            run(check, "plan-fold", path, expect=3)
            yield 0, program


def mutations(check, loc, docs):
    s, before, after, cert = [json.loads(p.read_bytes()) for p in docs]
    n = len(after["instructions"]) - len(before["instructions"])
    edits = []
    if cert["kind"] in ("wide", "merge", "ledger"):
        edits.extend(dispatch_cases(check, loc, s, cert))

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
        if item["long_id"]["generic_id"] in {
                "u64_overflowing_add", "u32_safe_divmod", "int_range_pop_front",
                "u128_overflowing_add", "u128_guarantee_mul", "u128_mul_guarantee_verify",
                "u128_overflowing_sub", "bool_not_impl"} or (
                    cert["kind"] == "second_order" and item["long_id"]["generic_id"] in {
                        "felt252_is_zero", "felt252_add", "felt252_mul", "function_call"}):
            edit(0, ["libfunc_declarations", k, "long_id", "generic_id"], "unrecognized")

    def reject(pair):
        k, (idx, obj) = pair
        paths = list(docs)
        paths[idx] = loc / f"edit-{k}"
        paths[idx].write_text(json.dumps(obj))
        run(check, "casm-fold", *paths, expect=1)
        paths[idx].unlink()

    with ThreadPoolExecutor(int(os.getenv("HC_CHECK_JOBS", "3"))) as pool:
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
    if name in ("opaque", "division", "recurrence", "wide") and not (panics and wins):
        raise RuntimeError("expected both fast and panic paths")
    checks = mutations(check, loc, docs) if name in ("opaque", "division", "recurrence", "wide") else 0
    # An altered transition or gas policy must never obtain the original plan.
    full = full_width(vm, s, new) if name == "recurrence" else 0
    if name == "wide":
        full += wide_limits(vm, s, new)
    if name.startswith("second_order") or name == "subtract":
        info = json.loads(proof.read_bytes())
        if info["kind"] != "second_order" or not wins or panics:
            raise RuntimeError(f"{name}: no successful second-order loop")
        # A count well beyond the recursive VM budget is checked against
        # independent arithmetic. Do not score it as a paired VM result.
        x, y, a, b, c = (int(info[k]) for k in ("first", "second", "recent", "older", "bias"))
        for _ in range(4097):
            x, y = y, (a*y + b*x + c) % PRIME
        got = json.loads(run(vm, "run", s, "--casm", new, "--arg", "4097"))
        if got["values"] != [str(x)] or got["steps"] > 25000:
            raise RuntimeError("incorrect long rolling recurrence")
        if name == "second_order7":
            checks += mutations(check, loc, docs)
            forbidden = [
                ("n-2", "n-3"), ("n-2", "n-1"), ("n == 1", "n == 2"),
                ("+ combine_7(n-1)", "* combine_7(n-1)"),
                ("+ 127", "+ n"), ("combine_7(n) }", "combine_7(n) + 1 }"),
                ("if n == 0", "if n == 2 { 99 } else if n == 0"),
            ]
            for flags, source in [([], text)] + [
                    (["--no-gas"], text.replace(a, b)) for a, b in forbidden]:
                src.write_text(source)
                run(oracle, "compile", src, "-o", s, *flags)
                run(check, "plan-fold", s, expect=3)
                run(fold, s, old, "-o", loc / "declined", "--cert", loc / "unused",
                    "--checker", check, expect=3)
                if (loc / "declined").exists() or (loc / "unused").exists():
                    raise RuntimeError("declined second-order fold wrote output")
                checks += 1
    if name in ("opaque", "wide"):
        alterations = [("x * x", "x * 2")] if name == "opaque" else [
            ("acc + a * b", "acc + a + b"), ("acc.low, acc.high", "acc.high, acc.low"),
            ("a_low + i", "a_low + i + 1"), ("b_low, high: 0", "b_low, high: 1"),
            ("acc: u256 = 0", "acc: u256 = 1"), ("0..n", "1..n")]
        for flags, source in [([], text)] + [
                (["--no-gas"], text.replace(a, b)) for a, b in alterations]:
            src.write_text(source)
            run(oracle, "compile", src, "-o", s, *flags)
            run(check, "plan-fold", s, expect=3)
            run(fold, s, old, "-o", loc / "declined", "--cert", loc / "unused", "--checker", check, expect=3)
            if (loc / "declined").exists() or (loc / "unused").exists():
                raise RuntimeError("declined fold wrote output")
    return len(samples), panics, checks, full


def main():
    if len(sys.argv) != 6:
        sys.exit("check_fold.py HC ORACLE O2_RUN CHECK FOLD")
    bins = [Path(p).resolve() for p in sys.argv[1:]]
    with tempfile.TemporaryDirectory() as temp, ThreadPoolExecutor(int(os.getenv("HC_CHECK_JOBS", "3"))) as pool:
        rows = list(pool.map(lambda item: exercise(bins, Path(temp), item), cases()))
    tests, panics, changes, full = map(sum, zip(*rows))
    print(f"fold: {tests} VM comparisons including {panics} panics, {full} full-width counts, {changes} mutations rejected")


if __name__ == "__main__":
    main()
