"""Compile held-out Cairo and replay the exact optimized CASM on 2.22.0 (--legacy adds 2.19.6)."""
import argparse
import hashlib
import json
import os
from pathlib import Path
from random import Random
import subprocess
import sys
import tempfile
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _optimizer import empty_verdict, propose, rewrite  # noqa: E402

ROOT = Path(__file__).resolve().parents[1]
P = 2**251 + 17 * 2**192 + 1
CHECK = os.getenv("HC_CHECK", "hc-check")
HC = os.getenv("HC", "hc")
OPT = os.getenv("HC_OPT", "hc-opt")
VM = os.getenv("O2_RUN", "o2-run")
STOCK = os.getenv("STOCK_POWER")
# The release profile comes first. A proof for one name must be rejected for the other.
TARGETS = ("2.22.0", "2.19.6")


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
        def swap_outputs(doc):
            ins = doc["instructions"]
            end = max(i for i, v in enumerate(ins) if "Jnz" in v["body"])
            x, y = [v["body"]["AssertEq"]["b"]["Deref"] for v in ins[end-2:end]]
            # Offsets refer to different AP positions.
            x["offset"], y["offset"] = y["offset"] + 1, x["offset"] - 1

        changes = [
            swap_outputs,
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
    changes.append(lambda d: d.update(code_size=d["code_size"]+1))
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
    compile_start = time.perf_counter()
    run(hs, "compile-cairo", source, "-o", base, "--frontend", "native", "--no-gas", *flags)
    if loop:
        assert propose(OPT, "loop", base, s)
    else:
        s.write_bytes(base.read_bytes())
    run(hs, "compile-sierra", s, "-o", path / "casm", "--o2-ir", ir, "--no-gas", *flags)
    if loop:
        assert rewrite(HC, OPT, CHECK, "o2", s, ir, old, path / "o2", target)
    else:
        old.write_bytes(ir.read_bytes())
    input_ms = round(1000 * (time.perf_counter()-compile_start), 2)
    power = (HC, OPT, CHECK, "power", s, old, new, proof, target)
    if name == "incumbent":
        for file in (new, proof):
            file.write_bytes(b"keep")
        start = time.perf_counter()
        assert not rewrite(*power)
        refusal_ms = round(1000 * (time.perf_counter()-start), 2)
        assert new.read_bytes() == proof.read_bytes() == b"keep"
        retained = vm(s, old, [11, 12, 13])
        assert retained["status"] == "success" and retained["values"] == ["145"]
        print(json.dumps(dict(target=target, case=name, refused=True, input_ms=input_ms,
                              refusal_ms=refusal_ms, steps=retained["steps"],
                              words=retained["bytecode_len"])))
        return
    if name == "shared":
        empty_verdict(HC, OPT, "power", s, old, new, proof, target)
        prev = old.read_bytes()
        old.write_text(json.dumps({**json.loads(prev), "gas": True}))
        try:
            rewrite(*power)
        except RuntimeError as why:
            assert "the gas flag of --ir differs" in str(why)
        else:
            raise RuntimeError("took metered code for unmetered code")
        run(OPT, "make", "power", s, old, "--no-gas", expect=3)
        assert not new.exists() and not proof.exists()
        old.write_bytes(prev)
    start = time.perf_counter()
    assert rewrite(*power)
    mid = time.perf_counter()
    files = [s, old, new, proof]
    raw = json.loads(proof.read_bytes())
    if raw["format"] != "hc-cert/algebra/v1":
        # The engine binds only transforms to their inputs. The checker takes the bound form for all.
        proof.write_text(json.dumps({"format": "hc-cert/algebra/v1", "field": "felt252", "gas": False,
                                     "target": target, "source": digest(s), "old": digest(old),
                                     "new": digest(new), "witness": raw}))
    run(CHECK, "casm-power", *files, *flags)
    stop = time.perf_counter()
    plans = json.loads(proof.read_bytes())["witness"]["loops"]
    plan = next(x for x in plans if "search" in x)
    frame = {k: plan[k] for k in ("width", "counter", "slots", "live") if k in plan}
    search = plan["search"]
    for row in search["candidates"]:
        assert row["adds"] + row["products"] == row["field_ops"]
        assert row["cell_writes"] == row["steps"]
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
    comparisons = []
    for args in inputs:
        before, after = vm(s, old, args), vm(s, new, args)
        assert before["status"] == "success" and before["values"] == after["values"]
        assert after["status"] == "success" and not after["gas"]
        if loop and STOCK:
            prior = vm(s, stock, args)
            assert prior["status"] == "success" and prior["values"] == after["values"]
            assert prior["steps"] >= after["steps"]
            comparisons.append([args[0], prior["steps"], after["steps"]])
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
                          frame=frame, input_ms=input_ms, per_count=comparisons,
                          stock_available=bool(STOCK) or not loop, resources=resources,
                          proposal_and_replay_ms=round(1000*(mid-start), 2),
                          replay_ms=round(1000*(stop-mid), 2))), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--legacy", action="store_true", help="also run the legacy 2.19.6 profile (not a release check)")
    for profile in TARGETS if parser.parse_args().legacy else TARGETS[:1]:
        with tempfile.TemporaryDirectory() as root:
            for case in ("shared", "heldout", "cancel", "incumbent", "fib", "felt_loop"):
                evaluate(Path(root), case, profile)
