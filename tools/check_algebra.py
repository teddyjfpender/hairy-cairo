"""Compile held-out Cairo on both targets and replay the exact optimized CASM."""
import hashlib
import json
import os
from pathlib import Path
from random import Random
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
P = 2**251 + 17 * 2**192 + 1
CHECK = os.getenv("HC_CHECK", "hc-check")
OPT = os.getenv("HC_POWER", "hc-power")
VM = os.getenv("O2_RUN", "o2-run")
STOCK = os.getenv("STOCK_POWER")
TARGETS = ("2.19.6", "2.22.0")


def run(*cmd, expect=0):
    p = subprocess.run(cmd, capture_output=True, text=True, timeout=45)
    if p.returncode != expect:
        raise RuntimeError(f"{cmd}: expected {expect}, got {p.returncode}\n{p.stdout}{p.stderr}")
    return p.stdout


def vm(s, ir, args):
    args = [z for x in args for z in ("--arg", str(x))]
    return json.loads(run(VM, "run", s, "--casm", ir, *args))


def digest(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()


def mutation_tests(files, profile, loop):
    s, old, new, proof = files
    bad = proof.with_suffix(".bad")
    altered = proof.with_suffix(".altered")
    flags = ["--target-cairo", profile]
    cert = json.loads(proof.read_bytes())

    def reject(c, code=new):
        bad.write_text(json.dumps(c))
        run(CHECK, "casm-power", s, old, code, bad, *flags, expect=1)

    for k, v in (("field", "m31"), ("gas", True), ("source", ""), ("old", ""), ("new", "")):
        reject({**cert, k: v})
    run(CHECK, "casm-power", *files, "--target-cairo", TARGETS[1-TARGETS.index(profile)], expect=1)
    altered.write_bytes(new.read_bytes() + b" ")
    reject(cert, altered)
    if loop:
        changes = [
            lambda d: d["functions"][1].update(entry=0),
            lambda d: next(b["BinOp"] for i in d["instructions"] if
                (b := i["body"].get("AssertEq", {}).get("b", {})).get("BinOp", {})
                .get("b", {}).get("Immediate") == "0x2")["b"].update(Immediate="0x3"),
            lambda d: next(i for i in d["instructions"] if i["hints"]).update(hints=[]),
        ]
    else:
        changes = [
            lambda d: d["instructions"][0]["body"]["AssertEq"]["b"]["BinOp"]["a"].update(
                register="AP", offset=-1),
            lambda d: d["instructions"][0]["body"]["AssertEq"]["b"]["BinOp"].update(op="Mul"),
            lambda d: d["instructions"][0]["body"]["AssertEq"]["b"]["BinOp"]["a"].update(
                offset=-3),
            lambda d: d["instructions"][0]["body"]["AssertEq"]["a"].update(offset=1),
            lambda d: d["instructions"][0].update(hints=[{}]),
        ]
    # Rebind the digest so the algebra and frame checks must reject independently.
    for change in changes:
        doc = json.loads(new.read_bytes())
        change(doc)
        assert doc != json.loads(new.read_bytes())
        altered.write_text(json.dumps(doc))
        reject({**cert, "new": digest(altered)}, altered)


def evaluate(tmp, name, target):
    path = tmp / name
    path.mkdir()
    loop = name in ("fib", "felt_loop")
    source = ROOT / f"bench/o1/workloads/{name}.cairo"
    if not loop:
        expr = {"shared": "a*b + a*c", "heldout": "b*a + c*a + d*a + a*17",
                "incumbent": "a*b+c", "cancel": "a*b+a*c+a*b+a*c"}[name]
        source = path / "program.cairo"
        args = "a: felt252, b: felt252, c: felt252" + (", d: felt252" if name == "heldout" else "")
        source.write_text(f"fn main({args}) -> felt252 {{ {expr} }}\n")
    base, s, ir, old, new, proof = [path / x for x in ("base", "s", "ir", "old", "new", "proof")]
    flags = ["--target-cairo", target]
    hs = os.getenv("HC_HS", "hc-hs")
    run(hs, "compile-cairo", source, "-o", base, "--frontend", "native", "--no-gas", *flags)
    if loop:
        run(os.getenv("HC_OPT", "hc-opt"), base, "-o", s, "--cert", path / "o1", "--loop", "stores", "--range", "off", "--no-gas")
    else:
        s.write_bytes(base.read_bytes())
    run(hs, "compile-sierra", s, "-o", path / "casm", "--o2-ir", ir, "--no-gas", *flags)
    if loop:
        run(os.getenv("HC_O2", "hc-o2"), ir, "-o", old, "--cert", path / "o2", "--sierra", s, "--checker", CHECK)
    else:
        old.write_bytes(ir.read_bytes())
    cmd = [OPT, s, old, "-o", new, "--cert", proof, "--checker", CHECK]
    if name == "incumbent":
        for file in (new, proof):
            file.write_bytes(b"keep")
        run(*cmd, *flags, expect=3)
        assert new.read_bytes() == proof.read_bytes() == b"keep"
        print(json.dumps(dict(target=target, case=name, refused=True)))
        return
    if name == "shared":
        run(*cmd[:-1], "true", *flags, expect=3)
        assert not new.exists() and not proof.exists()
        prev = old.read_bytes()
        old.write_text(json.dumps({**json.loads(prev), "gas": True}))
        run(*cmd, *flags, expect=3)
        assert not new.exists() and not proof.exists()
        old.write_bytes(prev)
    start = time.perf_counter()
    run(*cmd, *flags)
    mid = time.perf_counter()
    files = [s, old, new, proof]
    run(CHECK, "casm-power", *files, *flags)
    stop = time.perf_counter()
    plans = json.loads(proof.read_bytes())["witness"]["loops"]
    search = next(x["search"] for x in plans if "search" in x)
    assert search["selected"] != "incumbent"
    if name in ("shared", "fib") and target == TARGETS[0]:
        mutation_tests(files, target, loop)
    stock = old
    if loop and STOCK:
        stock = path / "stock"
        run(STOCK, s, old, "-o", stock, "--cert", path / "stock-proof", "--checker", CHECK)
    rng = Random(38)
    width = 4 if name == "heldout" else 3
    inputs = [[i] for i in (0, 1, 2, 3, 7, 8, 255, 256, 1000)] if loop else (
        [[0]*width, [P-1]*width] + [[rng.randrange(P) for _ in range(width)] for _ in range(10)])
    for args in inputs:
        before, after = vm(s, old, args), vm(s, new, args)
        assert before["status"] == "success" and before["values"] == after["values"]
        assert after["status"] == "success" and not after["gas"]
    baseline = vm(s, stock, inputs[-1])
    assert baseline["values"] == after["values"]
    assert baseline["steps"] > after["steps"]
    if stock != old or not loop:
        assert baseline["bytecode_len"] >= after["bytecode_len"]
        assert baseline["memory_holes"] >= after["memory_holes"]
        assert baseline["builtins"] == after["builtins"]
    keys = ("steps", "memory_holes", "builtins", "bytecode_len")
    resources = [{k: row[k] for k in keys} for row in (before, baseline, after)]
    print(json.dumps(dict(target=target, case=name, runs=len(inputs), search=search,
                          stock_available=bool(STOCK) or not loop, resources=resources,
                          proposal_and_replay_ms=round(1000*(mid-start), 2),
                          replay_ms=round(1000*(stop-mid), 2))), flush=True)


if __name__ == "__main__":
    for profile in TARGETS:
        with tempfile.TemporaryDirectory() as root:
            for case in ("shared", "heldout", "cancel", "incumbent", "fib", "felt_loop"):
                evaluate(Path(root), case, profile)
