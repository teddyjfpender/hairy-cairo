"""Differential tests of unmetered CASM optimisations and independent checker replay."""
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
from _optimizer import empty_verdict, propose, rewrite  # noqa: E402

ROOT = Path(__file__).resolve().parents[1]
PRIME = (1 << 251) + 17 * (1 << 192) + 1
HOLDOUTS = {
    "range_pair": """
        fn main(n: u16) -> felt252 {
            let mut x: felt252 = 3;
            let mut y: felt252 = 7;
            for _ in 0..n {
                let t = x * 7 + y;
                x = y;
                y = t;
            }
            x
        }""",
    "range_wide": """
        fn main(n: u128) -> felt252 {
            let mut x: felt252 = 5;
            for _ in 0..n { x = x * 5 + 7; }
            x
        }""",
    "range_inputs": """
        fn main(a: felt252, b: felt252, n: u64) -> felt252 {
            let mut x = a;
            let mut y = b;
            for _ in 0..n {
                let t = x + y;
                x = y;
                y = t;
            }
            y
        }""",
    "biased": """
        fn main(n: felt252) -> felt252 {
            let mut i = 0;
            let mut x = 3;
            while i != n {
                x = x * 9 + 4;
                i += 1;
            }
            x
        }""",
    "coupled": """
        fn main(n: felt252) -> (felt252, felt252) {
            let mut a = 11;
            let mut b = 5;
            let mut i = n;
            while i != 0 {
                let t = a * 2 + b * 3;
                b = a + b * 5;
                a = t;
                i -= 1;
            }
            (a,b)
        }""",
    "shifted": """
        fn main(n: felt252) -> felt252 {
            let mut i = 0;
            let mut x = 13;
            while i != n {
                x = 7 * x + i;
                i += 1;
            }
            x
        }""",
    "tri": """
        fn main(n: u32) -> (felt252, felt252, felt252) {
            let mut a: felt252 = 2;
            let mut b: felt252 = 3;
            let mut c: felt252 = 5;
            for _ in 0..n {
                let t = a + b + c;
                a = b;
                b = c;
                c = t;
            }
            (a,b,c)
        }""",
    "nonlinear": """
        fn main(n: felt252) -> felt252 {
            let mut i = 0;
            let mut x = 2;
            while i != n {
                x = x * x + 42;
                i += 1;
            }
            x
        }""",
}


def run(*cmd, expect=0):
    p = subprocess.run(cmd, capture_output=True, timeout=45)
    if p.returncode != expect:
        raise RuntimeError(f"expected exit {expect} from {cmd}, got {p.returncode}: "
                           f"{(p.stdout + p.stderr).decode(errors='replace')[:1000]}")
    return p.stdout


def mutate(check, paths, temp):
    """Mutate one item per invocation, starting from a fresh accepted witness."""
    _, old, new, proof = [json.loads(p.read_bytes()) for p in paths]
    count = 0

    def reject(idx, *path):
        nonlocal count
        data = deepcopy([None, old, new, proof][idx])
        cur = data
        for key in path[:-2]:
            cur = cur[key]
        if cur[path[-2]] == path[-1]:
            raise ValueError(f"unchanged control {path}")
        cur[path[-2]] = path[-1]
        temp.write_text(json.dumps(data))
        xs = list(paths)
        xs[idx] = temp
        run(check, "casm-power", *xs, expect=1)
        count += 1

    for key, value in (("width", 3), ("counter", -2), ("live", [1]), ("stride", -1),
                       ("slots", [[0, 0]]), ("update_instructions", 1), ("function", "?")):
        reject(3, "loops", 0, key, value)
    reject(3, "loops", proof["loops"] * 2)
    reject(3, "loops", [])
    for side in (1, 2):
        reject(side, "functions", 1, "entry", 0)
        reject(side, "functions", 1, "returns", 0)
        reject(side, "instructions", 0, "pc", 1)
        reject(side, "instructions", 0, "body", "AssertEq", "b", "Immediate", "0x99")
        reject(side, "instructions", 0, "hints", [{"AllocSegment": {}}])
        reject(side, "code_size", 0)
        # The gas field is optional in documents emitted by hc-opt.
        obj = deepcopy(old if side == 1 else new)
        obj["gas"] = True
        temp.write_text(json.dumps(obj))
        xs = list(paths)
        xs[side] = temp
        run(check, "casm-power", *xs, expect=1)
        count += 1

    # Derive instruction indices from the document so these checks do not
    # depend on the order of matrix entries or instruction word sizes.
    ins = new["instructions"]
    call = next(i for i, v in enumerate(ins) if "Call" in v["body"])
    reject(2, "instructions", call, "body", "Call", "target", "Immediate", "0x1")
    digit = next(i for i, v in enumerate(ins) if v["hints"])
    hint = ("instructions", digit, "hints", 0, "DivMod")
    reject(2, *hint, "quotient", "offset", 0)
    reject(2, *hint, "remainder", "register", "FP")
    reject(2, *hint, "lhs", "Deref", "offset", -1)
    reject(2, *hint, "rhs", "Immediate", "0x3")
    reject(2, "instructions", digit, "hints", [])
    last = max(i for i, v in enumerate(ins) if "Jnz" in v["body"])
    reject(2, "instructions", last, "body", "Jnz", "condition", "offset", -1)
    reject(2, "instructions", last, "body", "Jnz", "jump_offset", "Immediate", "-0x1")
    for i in range(digit, last):
        reject(2, "instructions", i, "inc_ap", not ins[i]["inc_ap"])
    for i in range(digit - 8, last):
        rhs = ins[i]["body"].get("AssertEq", {}).get("b", {})
        if "Immediate" in rhs:
            reject(2, "instructions", i, "body", "AssertEq", "b", "Immediate", "0x123456")
        if "BinOp" in rhs:
            op = rhs["BinOp"]["op"]
            reject(2, "instructions", i, "body", "AssertEq", "b", "BinOp", "op",
                   "Add" if op == "Mul" else "Mul")
    return count


def range_controls(check, paths, temp):
    """Change each caller instruction, the typed endpoint, and the callee witness."""
    sierra, old, new, proof = docs = [json.loads(p.read_bytes()) for p in paths]
    changes = 0

    def reject(index, edit):
        nonlocal changes
        doc = deepcopy(docs[index])
        edit(doc)
        if doc == docs[index]:
            raise ValueError("empty range mutation")
        temp.write_text(json.dumps(doc))
        args = list(paths)
        args[index] = temp
        run(check, "casm-power", *args, expect=1)
        changes += 1

    for side, doc in [(1, old), (2, new)]:
        stop = doc["functions"][1]["entry"]
        for i, ins in enumerate(doc["instructions"]):
            if ins["pc"] < stop:
                reject(side, lambda d, k=i: d["instructions"][k].update(inc_ap=not ins["inc_ap"]))
    for ident in ("felt252", "i32", "GasBuiltin"):
        reject(0, lambda d: next(row["long_id"] for row in d["type_declarations"]
                                 if row["long_id"]["generic_id"] == "u32").update(generic_id=ident))
    reject(0, lambda d: d["funcs"][0]["signature"]["ret_types"].reverse())
    reject(1, lambda d: d["instructions"][3].update(hints=[]))
    reject(1, lambda d: d["instructions"][3]["hints"][0]["TestLessThan"]["rhs"].update(Immediate="0x2"))
    reject(1, lambda d: d["instructions"][7]["body"]["AssertEq"]["b"]["DoubleDeref"][0].update(offset=-3))
    reject(2, lambda d: d["instructions"][0]["body"]["AssertEq"]["b"].update(Immediate="0x1"))
    reject(2, lambda d: d["instructions"][1]["body"]["AssertEq"]["b"]["Deref"].update(offset=-4))
    call = next(i for i, v in enumerate(new["instructions"]) if "Call" in v["body"])
    reject(2, lambda d: d["instructions"][call]["body"]["Call"]["target"].update(Immediate="0x4"))
    for offset in (1, 2):
        reject(2, lambda d: d["instructions"][call + offset]["body"]["AssertEq"]["b"]["Deref"].update(offset=-2))
    reject(3, lambda d: d["loops"].pop())
    reject(3, lambda d: d["loops"].pop(0))
    reject(3, lambda d: d["loops"][0].update(kind="unrecognized"))
    reject(3, lambda d: d["loops"][0].update(width=0))
    return changes


def fib(n):
    if not n:
        return 0, 1
    a, b = fib(n // 2)
    c, d = a * (2 * b - a) % PRIME, (a * a + b * b) % PRIME
    return (d, (c + d) % PRIME) if n % 2 else (c, d)


def check_unroll(bins, here, base, s, old, new, proof):
    hc, _, vm, check, opt = bins
    empty_verdict(hc, opt, "unroll", s, old, new, proof)
    if not rewrite(hc, opt, check, "unroll", s, old, new, proof):
        raise RuntimeError("missing unroll")
    run(check, "casm-unroll", s, old, new, proof)
    ns = [*range(18), 21, 27, 31, 32, 33, 49, 50, 62, 63, 64, 65, 66, 67, 68, 127, 255, 256]
    for n in ns:
        def execute(path, *flags):
            return json.loads(run(vm, "run", path, "--arg", str(n), *flags))

        ref = execute(base)
        got = execute(s, "--casm", new)
        if (ref["status"] != "success" or got["gas"] or
                any(ref[k] != got[k] for k in ("status", "values", "builtins", "gas_consumed"))):
            raise ValueError(f"incorrect builtin result for {base}({n}): {got} vs {ref}")
        prior = execute(s, "--casm", old)
        # Every omitted increment saves one step. A short return advances
        # the pointer in place of the original pointer copy.
        if prior["steps"] - got["steps"] != n - n // 4:
            raise ValueError(f"unexpected step count for {base}({n})")

    count = 0
    bad = here / "forged"
    doc = json.loads(new.read_bytes())
    claim = json.loads(proof.read_bytes())
    # A loop helper may have an extra zero-cell result. Exercise the ABI
    # reader directly. Neither a debug name nor a declared flag determines size.
    layout = json.loads(s.read_bytes())
    new_id = {"id": max(d["id"]["id"] for d in layout["type_declarations"]) + 1, "debug_name": "Unit"}
    args = [{"UserType": {"id": [17], "debug_name": "Tuple"}}]
    layout["type_declarations"].append({
        "id": new_id, "long_id": {"generic_id": "Struct", "generic_args": args},
        "declared_type_info": {"zero_sized": True, "droppable": True, "duplicatable": True, "storable": True},
    })
    rets = layout["funcs"][-1]["signature"]["ret_types"]
    rets.append(new_id)
    bad.write_text(json.dumps(layout))
    run(check, "casm-unroll", bad, old, new, proof)
    args.append({"Type": rets[1]})
    bad.write_text(json.dumps(layout))
    run(check, "casm-unroll", bad, old, new, proof, expect=1)
    count += 1
    for key, val in (("factor", 1), ("factor", 5), ("width", 5), ("stride", 7)):
        changed = deepcopy(claim)
        changed["loops"][0][key] = val
        bad.write_text(json.dumps(changed))
        run(check, "casm-unroll", s, old, new, bad, expect=1)
        count += 1
    for i, ins in enumerate(doc["instructions"]):
        changed = deepcopy(doc)
        body = changed["instructions"][i]["body"]
        rhs = body.get("AssertEq", {}).get("b", {})
        if "Jnz" in body:
            body["Jnz"]["jump_offset"]["Immediate"] = "0x1"
        elif "DoubleDeref" in rhs:
            rhs["DoubleDeref"][1] += 1
        elif "BinOp" in rhs and "Immediate" in rhs["BinOp"]["b"]:
            rhs["BinOp"]["b"]["Immediate"] = "0x1f"
        elif "Deref" in rhs and rhs["Deref"]["register"] == "AP":
            rhs["Deref"]["offset"] -= 1
        else:
            continue
        bad.write_text(json.dumps(changed))
        run(check, "casm-unroll", s, old, bad, proof, expect=1)
        count += 1
    return len(ns), count


def check_layout(check, work):
    # A direct transfer to zero is well formed. Converting a negative target
    # with Int.toNat used to disguise it as the same instruction.
    old, candidate, proof = [work / k for k in ("jump", "candidate", "identity")]
    ins = {"pc": 0, "inc_ap": False, "hints": [], "text": "jmp rel 0",
           "body": {"Jump": {"relative": True, "target": {"Immediate": "0x0"}}}}
    fn = {"name": "test", "entry": 0, "params": 0, "returns": 0}
    doc = {"format": "o2-casm/v0", "producer": "test", "code_size": 2,
           "functions": [fn], "instructions": [ins]}
    old.write_text(json.dumps(doc))
    proof.write_text(json.dumps({"format": "hc-cert/casm-o2/v0", "pc_map": [], "loops": []}))
    run(check, "casm-o2", old, old, proof)
    short = deepcopy(doc)
    del short["instructions"][0]["pc"], short["instructions"][0]["text"]
    candidate.write_text(json.dumps(short))
    run(check, "casm-o2", old, candidate, proof)
    edits = [
        lambda d: d.update(code_size=3),
        lambda d: d["instructions"][0].update(pc=1),
        lambda d: d["instructions"][0].pop("pc"),
        lambda d: d["functions"][0].update(entry=1),
        lambda d: d["functions"].append(fn),
        lambda d: d["functions"][0].update(returns=1),
    ]
    for target in ("-0x1", "0x1", "0x2"):
        edits.append(lambda d, t=target: d["instructions"][0]["body"]["Jump"]["target"].update(Immediate=t))
    for edit in edits:
        changed = deepcopy(doc)
        edit(changed)
        candidate.write_text(json.dumps(changed))
        run(check, "casm-o2", old, candidate, proof, expect=1)

    case = work / "fib"
    first = json.loads((case / "o1").read_bytes())
    first["functions"][0]["params"] += 1
    candidate.write_text(json.dumps(first))
    run(check, "o1-loop", case / "orig", candidate, expect=1)
    cert = json.loads((case / "o2.cert").read_bytes())
    cert["loops"] += cert["loops"]
    candidate.write_text(json.dumps(cert))
    run(check, "casm-o2", case / "o1", case / "o2", candidate, expect=1)
    print(f"optimizer layout: {len(edits) + 2} mutations rejected")


def check_outputs(bins, here, s, old, proof):
    """A failed run must leave every declared and neighboring file alone."""
    hc, _, _, check, opt = bins
    out, cert = here / "keep", here / "keep.cert"
    alias = here / "source-alias"
    alias.hardlink_to(s)
    for f in (out, cert):
        f.write_text("keep")
    files = [s, old, proof, out, cert, alias]
    saved = [p.read_bytes() for p in files]
    empty_verdict(hc, opt, "o2", s, old, out, cert)
    env = dict(os.environ, HC_OPT=str(opt), HC_CHECK=str(check))
    for target in (s, alias, out):
        p = subprocess.run([hc, "optimize", s, "--sierra", "--ir", old, "--no-gas", "--rules", "power",
                            "-o", target], capture_output=True, timeout=120, env=env)
        if p.returncode == 0:
            raise RuntimeError(f"replaced the file {target}")
    if saved != [p.read_bytes() for p in files]:
        raise RuntimeError("a failed run overwrote an existing file")


def evaluate(bins, tmp, name):
    hc, oracle, vm, check, opt = bins
    here = tmp / name
    here.mkdir()
    src = ROOT / f"bench/o1/workloads/{name}.cairo"
    if name in HOLDOUTS:
        src = here / f"{name}.cairo"
        src.write_text(HOLDOUTS[name])
    base, s, orig, first, old, new, proof = [
        here / k for k in ("base", "s", "orig", "o1", "o2", "new", "proof")]
    run(oracle, "compile", "--no-gas", src, "-o", base)
    if propose(opt, "loop", base, s) is None:
        raise RuntimeError(f"no loop to rotate in {name}")
    run(vm, "casm", base, "-o", orig)
    run(vm, "casm", s, "-o", first)
    run(check, "o1-loop", orig, first)
    if not rewrite(hc, opt, check, "o2", s, first, old, here / "o2.cert"):
        raise RuntimeError(f"no o2 rewrite of {name}")
    run(check, "casm-o2", first, old, here / "o2.cert")
    if name in ("nonlinear", "pedersen_chain", "poseidon_chain"):
        if rewrite(hc, opt, check, "power", s, old, new, proof) or new.exists() or proof.exists():
            raise RuntimeError("unsupported candidate escaped")
        if name != "nonlinear":
            tests, mutations = check_unroll(bins, here, base, s, old, new, proof)
            return 0, 0, 0, tests, mutations
        if rewrite(hc, opt, check, "unroll", s, old, new, proof):
            raise RuntimeError("unsupported candidate escaped")
        return 0, 0, 0, 0, 0
    empty_verdict(hc, opt, "power", s, old, new, proof)
    if not rewrite(hc, opt, check, "power", s, old, new, proof):
        raise RuntimeError(f"no power rewrite of {name}")
    run(check, "casm-power", s, old, new, proof)
    if name == "biased":
        check_outputs(bins, here, s, old, proof)

    def execute(n, optimized):
        args = ["--casm", new] if optimized else []
        inputs = ["--arg", "29", "--arg", "31"] if name == "range_inputs" else []
        result = json.loads(run(vm, "run", s if optimized else base, *inputs, "--arg", str(n), *args))
        if optimized and (name.startswith("range_") or name == "fib"):
            if result["builtins"].get("range_check_builtin", 0) != 0:
                raise ValueError(f"{name}: did not remove typed zero-range comparison")
        if result["status"] != "success" or result["gas"]:
            raise ValueError(f"bad result on {name}({n}): {result}")
        return [int(v) for v in result["values"]], result["steps"]

    small = [0, 1, 2, 3, 4, 7, 9, 11, 15, 24, 25, 32, 49, 51, 63, 64, 99, 100, 101,
             200, 255, 256, 500, 1000, 1001, 1024, 5000, 12001]
    for n in small:
        ref, a = execute(n, False)
        got, b = execute(n, True)
        if ref != got:
            raise ValueError(f"{name}({n}): {ref} != {got}")
        if n == 1000 and name in ("fib", "felt_loop") and b * 4 >= a:
            raise ValueError(f"lost expected speedup on {name}: {b} vs {a}")
    big = []
    if name in ("felt_loop", "fib"):
        rng = Random(211023)
        big = [(1 << i) + j for i in (16, 31, 32, 55, 192, 196, 250, 251) for j in (-1, 0, 1)]
        big.extend([PRIME - (1 << 192), PRIME - (1 << 192) - 1, PRIME - (1 << 196), PRIME - 1,
                    PRIME - 2, PRIME - 5, PRIME - 10, (1 << 251) + (1 << 196), (1 << 251) + (1 << 196) + 100])
        big.extend(rng.randrange(PRIME) for _ in range(20))
        if name == "fib":
            big = [x for x in big if x < (1 << 32)]
        for n in big:
            ref = fib(n)[0] if name == "fib" else ((pow(3, n, PRIME) - 1 - 2 * n) * pow(4, -1, PRIME)) % PRIME
            got, _ = execute(n, True)
            if got != [ref]:
                raise ValueError(f"{name}({n}): expected {ref}, got {got}")
    if name.startswith("range_"):
        width = {"range_pair": 16, "range_wide": 128, "range_inputs": 64}[name]
        big = [(1 << (width - 1)) + d for d in (-1, 0, 1)] + [(1 << width) - 1]
        for n in big:
            if name == "range_pair":
                x, y = 3, 7
                for _ in range(n):
                    x, y = y, (7 * x + y) % PRIME
                expected = x
            elif name == "range_wide":
                p = pow(5, n, PRIME)
                expected = (5 * p + 7 * (p - 1) * pow(4, -1, PRIME)) % PRIME
            else:
                x, y = fib(n)
                expected = (29 * x + 31 * y) % PRIME
            if execute(n, True)[0] != [expected]:
                raise ValueError(f"wrong range result for {name}({n})")
    count = mutate(check, (s, old, new, proof), here / "edit") if name == "biased" else 0
    if name == "fib":
        count += range_controls(check, (s, old, new, proof), here / "edit")
    if rewrite(hc, opt, check, "unroll", s, old, here / "u", here / "u.cert"):
        raise RuntimeError("unrolled a loop without builtin calls")
    return len(small), len(big), count, 0, 0


def main():
    if len(sys.argv) != 6:
        sys.exit("check_power.py HC ORACLE O2_RUN CHECK OPT")
    bins = [Path(s).resolve() for s in sys.argv[1:]]
    names = [*HOLDOUTS, "fib", "felt_loop", "pedersen_chain", "poseidon_chain"]
    with tempfile.TemporaryDirectory(prefix="hc-power-") as tmp, ThreadPoolExecutor(int(os.getenv("HC_CHECK_JOBS", "4"))) as pool:
        counts = [sum(xs) for xs in zip(*pool.map(lambda name: evaluate(bins, Path(tmp), name), names))]
        check_layout(bins[3], Path(tmp))
        print(f"power: {counts[0]} differential VM runs, {counts[1]} full-width checks, "
              f"{counts[2]} mutations rejected, 3 unsupported loops refused")
        print(f"unroll: {counts[3]} VM comparisons including builtin counts, "
              f"{counts[4]} mutations rejected, 7 unsupported loops refused")


if __name__ == "__main__":
    main()
