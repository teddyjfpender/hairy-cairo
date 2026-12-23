"""Default-path cyclic convolution regression and Ekubo trace correlation on 2.22.0 (--legacy adds 2.19.6)."""
import argparse
import hashlib
import json
import os
import shlex
from pathlib import Path
from random import Random
from statistics import median
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import perf_counter

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _optimizer import rewrite  # noqa: E402

ROOT = Path(__file__).resolve().parents[1]
P = 2**251 + 17 * 2**192 + 1
HC = os.getenv("HC", "hc")
HS = os.getenv("HC_HS", "hc-hs")
OPT = os.getenv("HC_OPT", "hc-opt")
CHECK = os.getenv("HC_CHECK", "hc-check")
RUNNER = os.getenv("O2_RUN", "o2-run")
# The release profile comes first. A proof for one name must be rejected for the other.
TARGETS = ("2.22.0", "2.19.6")


def call(*args, env=None, reject=False):
    start = perf_counter()
    p = subprocess.run(args, capture_output=True, env=env, timeout=180)
    if p.returncode != (1 if reject else 0):
        raise RuntimeError(f"{args[:6]} exited {p.returncode}: {p.stderr.decode()[-800:]}")
    return p.stdout, round((perf_counter() - start)*1000, 3)


def source(n, kind):
    # Ordinary Cairo. No intrinsic, NTT-specific flag or replacement body.
    # Report both window sums and each lag score for centered covariance.
    x = [f"x{i}" for i in range(n)]
    y = [f"y{i}" for i in range(n)]
    args = [v for pair in zip(x, y) for v in pair] if kind == "interleaved" else x+y
    params = ", ".join(f"{v}: felt252" for v in args)
    typ = ", ".join(["felt252"]*(n+2))
    lines = [f"fn main({params}) -> ({typ}) {{", "    let total = " + " + ".join(x) + ";"]
    for k in range(n):
        terms = []
        for i in range(n):
            index = i-k if kind == "correlation" else k-i
            if kind == "linear" and index < 0:
                continue
            if kind == "duplicate" and k == i == 0:
                index += 1
            term = f"{x[i]} * {y[index % n]}"
            if kind == "negacyclic" and index < 0:
                term = f"(0 - {term})"
            terms.append(term)
        lines.append(f"    let z{k} = " + " + ".join(terms) + ";")
    lines.append("    let other = " + " + ".join(y) + ";")
    lines.append("    (total, " + ", ".join(f"z{i}" for i in range(n)) + ", other)")
    return "\n".join(lines+["}", ""])


def windows(n, kind):
    if kind == "correlation":
        data = json.loads((ROOT/"bench/contracts/ekubo-repriced.json").read_bytes())
        calls = data["contracts"]["ekubo"]["calls"]
        for start in range(0, len(calls)-n+1, n):
            chunk = calls[start:start+n]
            yield [c["steps"][0] for c in chunk], [c["gas_consumed"][0] for c in chunk]
    else:
        rng = Random(4200+n)
        yield [rng.randrange(P) for _ in range(n)], [rng.randrange(P) for _ in range(n)]
        yield [0]*(n-1)+[1], [0, 1]+[0]*(n-2)
        yield [P-1]*n, [1, 0]*(n//2)


def expected(x, y, kind):
    n = len(x)
    z = [0] * n
    for i, a in enumerate(x):
        for j, b in enumerate(y):
            if kind == "linear" and i+j >= n:
                continue
            z[(i-j if kind == "correlation" else i+j) % n] += (-1 if kind == "negacyclic" and i+j >= n else 1)*a*b
    if kind == "duplicate":
        z[0] += x[0]*(y[1]-y[0])
    return [v % P for v in [sum(x), *z, sum(y)]]


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def negative(bundle, target):
    cert = json.loads((bundle/"power.cert.json").read_bytes())
    s, old, new = [bundle/k for k in ["base.sierra.json", "base.ir.json", "power.ir.json"]]
    bad, claim = bundle.parent/"bad", bundle.parent/"claim"
    count = 0

    def reject(c, a=old, b=new, t=target):
        nonlocal count
        claim.write_text(json.dumps(c))
        call(CHECK, "casm-power", s, a, b, claim, "--target-cairo", t, reject=True)
        count += 1

    reject(cert, t=TARGETS[1-TARGETS.index(target)])
    for field, value in [("field", "m31"), ("source", ""), ("gas", True)]:
        reject({**cert, field: value})
    for edit in ("inputs", "roots", "pushes", "n"):
        c = json.loads(json.dumps(cert))
        loop = c["witness"]["loops"][0]
        if edit in ("inputs", "roots"):
            loop[edit][0] = loop[edit][1]
        else:
            loop[edit] -= 1
        reject(c)
    for edit in ("input", "twiddle", "output", "hint", "layout", "length"):
        src = old if edit == "input" else new
        d = json.loads(src.read_bytes())
        ins = d["instructions"]
        if edit == "input":
            op = next(v["body"]["AssertEq"]["b"]["BinOp"] for v in ins if
                      v["body"].get("AssertEq", {}).get("b", {}).get("BinOp", {}).get("op") == "Mul")
            op["a"]["offset"] = op["b"]["Deref"]["offset"]
        elif edit == "twiddle":
            arg = next(op["b"] for v in ins if
                       (op := v["body"].get("AssertEq", {}).get("b", {}).get("BinOp", {}))
                       .get("op") == "Mul" and "Immediate" in op["b"])
            arg["Immediate"] = "0x1"
        elif edit == "hint":
            ins[0]["hints"] = [{"AllocSegment": {}}]
        elif edit == "layout":
            d["functions"][0]["returns"] -= 1
        elif edit == "length":
            d["code_size"] += 1
        else:
            left, right = [v["body"]["AssertEq"]["b"]["Deref"] for v in ins[-4:-2]]
            left["offset"], right["offset"] = right["offset"]+1, left["offset"]-1
        if d == json.loads(src.read_bytes()):
            raise ValueError("ineffective mutation")
        bad.write_text(json.dumps(d))
        if src == old:
            reject({**cert, "old": digest(bad)}, a=bad)
        else:
            reject({**cert, "new": digest(bad)}, b=bad)
    return count


def fallback(root, src, flags):
    # Simulate a rejection of the canonicalized rewrite. Only reject the
    # second, profile-bound check, after the proposer has emitted its proof.
    stub = root/"refuse"
    stub.write_text(
        "#!/bin/sh\n"
        'if [ "$1" = casm-power ] && [ "$6" = --target-cairo ]; then\n'
        '  touch "$0.called"\n  echo "$5: rejected: test" >&2\n  exit 1\nfi\n'
        + 'exec ' + shlex.quote(CHECK) + ' "$@"\n'
    )
    stub.chmod(0o700)
    out = root/"fallback"
    call(HC, "optimize", src, "-o", out, *flags, env=dict(os.environ, HC_CHECK=str(stub)))
    call(HC, "verify", out, "--against", src, *flags)
    if (not (root/"refuse.called").is_file() or (out/"power.cert.json").exists() or
            digest(out/"base.ir.json") != digest(out/"output.ir.json")):
        raise RuntimeError("failed replay did not retain the incumbent")


def evaluate(root, target, n, kind):
    src = root/"program.cairo"
    src.write_text(source(n, kind))
    flags = ["--target-cairo", target, "--no-gas"]
    report = dict(target=target, n=n, kind=kind, source=digest(src))
    bundles = []
    for name in ("before", "after"):
        bundle = root/name
        environment = os.environ.copy()
        if name == "before":
            if not os.getenv("BEFORE_HC"):
                continue
            environment.update(HC_CHECK=os.environ["BEFORE_CHECK"], HC_OPT=os.environ["BEFORE_OPT"])
        driver = os.environ["BEFORE_HC"] if name == "before" else HC
        data, compile_ms = call(driver, "optimize", src, "-o", bundle, *flags, env=environment)
        built = json.loads(data)
        replay, verify_ms = call(driver, "verify", bundle, "--against", src, *flags,
                                 env=dict(environment, HC_OPT="/disabled/on-replay"))
        if json.loads(replay) != built or built["lowering"]["base"] != "complete":
            raise RuntimeError("incomplete or mismatched bundle")
        report[name] = dict(compile_ms=compile_ms, verify_ms=verify_ms, passes=built["rewrites"],
                            output=digest(bundle/"output.casm.json"), execution_ms=[])
        bundles.append((name, bundle))
    result = root/"after"
    selected = n >= 16 and kind not in ("linear", "duplicate", "negacyclic")
    proof = result/"power.cert.json"
    if proof.exists() != selected:
        raise RuntimeError(f"wrong selection {target} {kind} {n}")
    if selected:
        witness = json.loads(proof.read_bytes())["witness"]["loops"][0]
        report["search"] = witness["search"]
        if witness["algorithm"] != "ntt":
            raise RuntimeError("missing transform")
        if kind == "interleaved":
            report["rejections"] = negative(result, target)
            fallback(root, src, flags)
            # Exercise the independent native Haskell lowering and named checker.
            s, ir = root/"hs.s", root/"hs.ir"
            call(HS, "compile-cairo", src, "-o", s, "--frontend", "native", *flags)
            call(HS, "compile-sierra", s, "-o", root/"hs.c", "--o2-ir", ir, *flags)
            if not rewrite(HC, OPT, CHECK, "power", s, ir, root/"hs.out", root/"hs.proof", target):
                raise RuntimeError("missing transform on the Haskell lowering")
            call(CHECK, "casm-power", s, ir, root/"hs.out", root/"hs.proof", "--target-cairo", target)
            if json.loads((root/"hs.out").read_bytes())["instructions"] != json.loads(
                    (result/"power.ir.json").read_bytes())["instructions"]:
                raise ValueError("Haskell and Rust schedules differ")
    elif digest(result/"base.ir.json") != digest(result/"output.ir.json"):
        raise RuntimeError("unexpected fallback change")

    for i, (x, y) in enumerate(windows(n, kind)):
        values = expected(x, y, kind)
        data = [z for pair in zip(x, y) for z in pair] if kind == "interleaved" else x+y
        args = [v for item in data for v in ("--arg", str(item))]
        for name, bundle in (bundles if i % 2 == 0 else reversed(bundles)):
            # Only the compiler's published, independently replayed output is executed.
            raw, ms = call(RUNNER, "run", bundle/"base.sierra.json", "--casm", bundle/"output.ir.json", *args)
            row = json.loads(raw)
            if row["status"] != "success" or list(map(int, row["values"])) != values:
                raise ValueError(f"incorrect {target} {name} {n} {kind} {i}")
            report[name]["execution_ms"].append(ms)
            for key in ("steps", "bytecode_len", "memory_holes", "builtins"):
                if report[name].setdefault(key, row[key]) != row[key]:
                    raise ValueError("inconsistent static cost")
    for name, _ in bundles:
        r = report[name]
        r["median_ms"] = median(r["execution_ms"])
        r["batch_ms"] = round(r["compile_ms"] + r["verify_ms"] + sum(r["execution_ms"]), 3)
    if "before" in report:
        if selected and report["after"]["steps"] >= report["before"]["steps"]:
            raise ValueError("no saving")
        if not selected and report["before"]["output"] != report["after"]["output"]:
            raise ValueError("changed incumbent")
    print(json.dumps(report), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--legacy", action="store_true", help="also run the legacy 2.19.6 profile (not a release check)")
    for target in TARGETS if parser.parse_args().legacy else TARGETS[:1]:
        for n, kind in ((4, "cyclic"), (8, "cyclic"), (16, "interleaved"), (16, "linear"),
                        (16, "duplicate"), (16, "negacyclic"), (16, "correlation"), (32, "correlation")):
            with TemporaryDirectory() as root:
                evaluate(Path(root), target, n, kind)
