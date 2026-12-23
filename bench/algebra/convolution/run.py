"""Generate and test all callable cyclic multiplication plans. Standard library only."""
from copy import deepcopy
import hashlib
import json
import os
from pathlib import Path
from random import Random
from statistics import median
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import perf_counter

P = 2**251 + 17 * 2**192 + 1
SIZES = (4, 8, 16, 32, 64, 128)
PLANS = ("direct", "kar2", "kar4", "kar8", "ntt")
TARGETS = ("2.22.0",)
OTHER = "2.21.0"  # A release that nothing here supports.
CHECK = os.getenv("HC_CHECK", "hc-check")
GEN = os.getenv("HC_CONVOLUTION", "hc-convolution")
HS = os.getenv("HC_HS", "hc-hs")
VM = os.getenv("O2_RUN", "o2-run")


def run(*cmd, expect=0):
    result = subprocess.run(cmd, capture_output=True, text=True, timeout=120)
    if result.returncode != expect:
        raise RuntimeError(f"{cmd[:6]}: wanted {expect}, got {result.returncode}: {result.stderr}")
    return result.stdout


def elapsed(t):
    return round((perf_counter() - t) * 1000, 3)


def validate(n, x, y):
    if n not in SIZES or any(type(v) is not list or len(v) != n for v in (x, y)):
        raise ValueError("expected two dense equal-length vectors")
    if any(type(i) is not int or not 0 <= i < P for i in x + y):
        raise ValueError("noncanonical felt")


def oracle(n, x, y):
    """Multiply over the integers first. Fold high coefficients only at the end."""
    validate(n, x, y)
    linear = [0] * (2*n)
    for i, xi in enumerate(x):
        for j, yj in enumerate(y):
            linear[i+j] += xi * yj
    return [(a + b) % P for a, b in zip(linear[:n], linear[n:])]


def cases(n):
    rng = Random(3900 + n)

    def random_vector():
        return [rng.randrange(P) for _ in range(n)]

    zero = [0] * n
    ones = [P - 1] * n
    wrap = (zero[1:] + [1], [0, 1] + zero[2:])
    if oracle(n, *wrap) != [1] + zero[1:]:
        raise RuntimeError("expected X^(n-1) X = 1")
    for x, y in [(random_vector(), random_vector()), (zero, zero), (random_vector(), zero),
                 (ones, ones), ([1] + zero[1:], random_vector()), wrap,
                 ([1, P - 1] * (n//2), [0, 1, P//2, P - 2] * (n//4)),
                 (random_vector(), random_vector()), (random_vector(), random_vector())]:
        yield x, y, oracle(n, x, y)


def abi(folder, n, target):
    # Supply the runner with only an ABI. The generated CASM replaces this body.
    args = ", ".join(f"x{i}: felt252" for i in range(2*n))
    vals = ", ".join(f"x{i}" for i in range(n))
    typ = ", ".join(["felt252"] * n)
    src = folder / "program.cairo"
    src.write_text(f"fn main({args}) -> ({typ}) {{ ({vals}) }}\n")
    run(HS, "compile-cairo", src, "-o", folder / "abi", "--frontend", "native",
        "--no-gas", "--target-cairo", target)


def frame(doc, n):
    expected = dict(name="program::program::main", entry=0, entry_statement=0, params=2*n, returns=n)
    if doc["format"] != "o2-casm/v0" or doc["functions"] != [expected]:
        raise ValueError("entry or frame mismatch")


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def certificate(target, n, artifact):
    r = pow(3, (P - 1) // n, P)
    return dict(format="hc-cyclic/v1", target=target, gas=False, field=str(P), length=n, entry=0,
                inputs=[n, n], outputs=n, root=str(r), inverse=str(pow(r, -1, P)),
                scale=str(pow(n, -1, P)), artifact=digest(artifact))


def mutations(folder, target, n, artifact, cert, ir):
    bad = folder / "bad"
    proof = folder / "bad.proof"
    bad.write_bytes(artifact.read_bytes())
    count = 0

    def reject(c, profile=target, size=n):
        nonlocal count
        proof.write_text(json.dumps(c))
        run(CHECK, "cyclic-convolution", profile, str(size), bad, proof, expect=1)
        count += 1

    for k, v in (("field", "998244353"), ("length", n*2), ("gas", True), ("entry", 1),
                 ("root", "1"), ("scale", "1"), ("inverse", cert["root"]), ("inputs", [2*n]),
                 ("outputs", 1), ("artifact", ""), ("format", "linear")):
        reject({**cert, k: v})
    reject(cert, OTHER)
    reject(cert, size=n*2)
    original = json.loads(artifact.read_bytes())
    ins = original["instructions"]
    scales = [i["pc"]+1 for i in ins if i["size"] == 2]
    copies = [i["pc"] for i in ins[-1-n:-1]]
    # Fresh digest for each corrupted executable. These must fail inside replay.
    for changes in [
        {0: 1 << 16},                      # change one input of a butterfly
        {0: -(1 << 16)},                   # access before the FP frame
        {scales[0]: 1},                    # forward twiddle
        {scales[-n-1]: 1},                 # inverse twiddle
        {pc: 1-int(original["bytecode"][pc]) for pc in scales[-n:]},
        {copies[0]: 1 << 32, copies[1]: -(1 << 32)},  # exchange returned values
        {copies[0]: n << 32},              # read AP before the write
        {copies[-1]: 1},                   # write outside AP
        {len(original["bytecode"])-1: 1},  # malformed ret
        "hint", "trailing", "pc", "size",
    ]:
        d = deepcopy(original)
        if isinstance(changes, dict):
            for pc, delta in changes.items():
                d["bytecode"][pc] = str(int(d["bytecode"][pc]) + delta)
        elif changes == "hint":
            d["instructions"][0]["hints"] = [{}]
        elif changes == "trailing":
            d["bytecode"].append("0")
        else:
            d["instructions"][0][changes] += 1
        bad.write_text(json.dumps(d))
        reject({**cert, "artifact": digest(bad)})
    for key in ("entry", "params", "returns"):
        doc = json.loads(ir.read_bytes())
        doc["functions"][0][key] += 1
        try:
            frame(doc, n)
        except ValueError:
            count += 1
        else:
            raise RuntimeError("invalid frame accepted")
    return count


def measure(folder, n, target):
    start = perf_counter()
    abi(folder, n, target)
    abi_ms = elapsed(start)
    rows, calls = {}, list(cases(n))
    for plan in PLANS:
        ir, artifact, proof = [folder / (plan + ext) for ext in (".ir", ".json", ".cert")]
        start = perf_counter()
        ir.write_text(run(GEN, plan, str(n)))
        doc = json.loads(ir.read_bytes())
        frame(doc, n)
        run(VM, "artifact", ir, "-o", artifact)
        generate_ms = elapsed(start)
        words = len(json.loads(artifact.read_bytes())["bytecode"])
        if words != doc["code_size"]:
            raise RuntimeError("declared program length differs from assembly")
        row = dict(target=target, n=n, plan=plan, abi_ms=abi_ms, generate_assemble_ms=generate_ms,
                   bytecode_len=words, artifact=digest(artifact), cert_bytes=None, cert_ms=None, replay_ms=None, runs_ms=[])
        if plan == "ntt":
            start = perf_counter()
            cert = certificate(target, n, artifact)
            proof.write_text(json.dumps(cert, sort_keys=True))
            row.update(cert_bytes=proof.stat().st_size, cert_ms=elapsed(start))
            start = perf_counter()
            run(CHECK, "cyclic-convolution", target, str(n), artifact, proof)
            row["replay_ms"] = elapsed(start)
            # Independent control. Excluded from the normal compact path timings.
            start = perf_counter()
            run(CHECK, "cyclic-convolution", "--full", target, str(n), artifact, proof)
            row["full_replay_ms"] = elapsed(start)
            if n == 8:
                row["rejections"] = mutations(folder, target, n, artifact, cert, ir)
        rows[plan] = row
    for idx, (x, y, expected) in enumerate(calls):
        # Rotate execution order. Every plan sees the very same inputs.
        k = idx % len(PLANS)
        validate(n, x, y)
        args = [s for v in x+y for s in ("--arg", str(v))]
        for plan in PLANS[k:] + PLANS[:k]:
            row = rows[plan]
            start = perf_counter()
            result = json.loads(run(VM, "run", folder / "abi", "--casm", folder / (plan+".ir"), *args))
            row["runs_ms"].append(elapsed(start))
            if result["gas"] or result["status"] != "success" or list(map(int, result["values"])) != expected:
                raise RuntimeError(f"incorrect output {target} {n} {plan} {idx}")
            for key in ("steps", "memory_holes", "builtins", "bytecode_len"):
                if row.setdefault(key, result[key]) != result[key]:
                    raise RuntimeError(f"unstable cost {key}")
    incumbent = min(PLANS[:-1], key=lambda p: (rows[p]["steps"], rows[p]["bytecode_len"]))
    for row in rows.values():
        times = row["runs_ms"]
        setup = abi_ms + row["generate_assemble_ms"] + (row["cert_ms"] or 0) + (row["replay_ms"] or 0)
        row.update(incumbent=incumbent, vm_cli_median_ms=median(times), cold_ms=round(setup+times[0], 3),
                   amortized_ms=round((setup+sum(times))/len(times), 3))
        print(json.dumps(row), flush=True)


def negatives():
    for plan, size in [("linear", "4"), ("ntt", "1"), ("ntt", "12"), ("ntt", "256")]:
        run(GEN, plan, size, expect=1)
    v = [0] * 4
    for x in (v[1:], v + [0], [-1]*4, [P]*4, [False]*4, [v]*4, tuple(v)):
        try:
            oracle(4, x, v)
        except ValueError:
            continue
        raise RuntimeError("invalid argument accepted")
    print("11 generator and input rejections", file=sys.stderr)


if __name__ == "__main__":
    negatives()
    with TemporaryDirectory() as tmp:
        for target in TARGETS:
            for n in SIZES:
                measure(Path(tmp), n, target)
