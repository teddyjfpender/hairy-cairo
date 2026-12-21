"""Generate fresh Cairo units after freezing hc-check, then replay the 2.22.0 profile (--legacy adds 2.19.6)."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import random
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def invoke(*cmd, cwd=ROOT, refusal=None, metrics=None):
    # Measure this child, independently of the compiler's larger high water mark.
    with tempfile.TemporaryFile() as out, tempfile.TemporaryFile() as err:
        start = time.perf_counter_ns()
        with subprocess.Popen(cmd, stdout=out, stderr=err, cwd=cwd) as child:
            _, status, usage = os.wait4(child.pid, 0)
            child.returncode = os.waitstatus_to_exitcode(status)
        if metrics is not None:
            metrics.update(elapsed_ns=time.perf_counter_ns() - start,
                           peak_bytes=usage.ru_maxrss * (1 if sys.platform == "darwin" else 1024))
        err.seek(0)
        out.seek(0)
        reason = err.read().decode()
        if refusal is not None:
            require(child.returncode == 1 and refusal in reason, (cmd, child.returncode, reason))
            return reason
        require(child.returncode == 0, (cmd, child.returncode, reason))
        return out.read()


def generate(rng, index):
    helper = f"scale{rng.randrange(1 << 30)}"
    wrapper = f"compose{rng.randrange(1 << 30)}"
    op = "+" if index == 0 else "-"
    left, right = rng.sample(["x", "y"], 2)
    constant = rng.randrange(2, 100000)
    body = (f"if {left} == 0 {{ {helper}({right}) + {constant} }} "
            f"else {{ {wrapper}({left}) {op} {right} }}")
    if index == 2:
        body = (f"if {left} == 0 {{ {wrapper}({right}) }} else {{ "
                f"if {right} == 0 {{ {wrapper}({left}) }} else {{ {helper}({left}) + {right} }} }}")
    elif index == 3:
        body = (f"let t = {left} - {right}; "
                f"if t == 0 {{ {wrapper}({right}) }} else {{ {helper}(t) + {right} }}")
    return f"""#[inline(never)]
fn {helper}(z: felt252) -> felt252 {{ z * z }}
#[inline(never)]
fn {wrapper}(z: felt252) -> felt252 {{ {helper}(z) {op} z }}
fn main(x: felt252, y: felt252) -> felt252 {{
    {body}
}}
"""


def check(tools, work, version, oracle, src):
    work.mkdir()
    source = work / "input.cairo"
    source.write_text(src)
    s, c, t, proof = [work / n for n in ("s.json", "c.json", "t.json", "proof.json")]
    lir, wit = work / "lir.json", work / "witness.json"
    flags = ["--no-gas", "--json"]
    placed = []
    if oracle:
        invoke(oracle, "compile", source, "--no-gas", "-o", s)
        invoke(oracle, "casm", s, "--no-gas", "-o", c)
        invoke(oracle, "cert", s, "--claims", "registry", "-o", t)
        # Only the test harness looks up debug names. Replay takes the consumer's id.
        fid, = [str(f["id"]["id"]) for f in json.loads(s.read_bytes())["funcs"]
                if f["id"]["debug_name"].endswith("::main")]
    else:
        fid = "2"
        placed = ["--lir", lir, wit]
        compiler = [tools.rust, "compile-cairo", source, "--target-cairo", version, "--frontend",
                    "native", "-o", s, "--casm", c, "--no-gas", "--require-complete", "--cert-v1", t,
                    "--require-typed", "--receipt", work / "typed.json", "--require-lir", "--lir",
                    lir, "--lir-cert", wit, "--lir-receipt", work / "placed.json",
                    "--proof-receipt", proof, "--proof-id", fid, "--prove-entry"]
        invoke(*compiler, "missing", refusal="unknown entry")
        require(not any(p.exists() for p in (s, c, t, proof, lir, wit)), "failed proof published outputs")
        invoke(*compiler, "main")
    row = {"profile": version, "route": "reference" if oracle else "native"}
    request = [tools.checker, "source-prove", version, source, "main", fid, s, c, t, *placed, *flags]
    raw = invoke(*request, metrics=row)
    if oracle:
        proof.write_bytes(raw)
    require(proof.read_bytes() == raw, "receipt replay changed")
    receipt = json.loads(raw)
    require(receipt["scope"] == "all-source-field-inputs" and not receipt["production"]
            and receipt["function_id"] == int(fid) and receipt["entry"] == "main"
            and receipt["upstream"] == "cairo-lang-" + version and receipt["source_sha256"] == digest(source)
            and receipt["execution"] == "constructed-through-ret" and receipt["backend"]["kernel"],
            receipt)
    for key, path in [("sierra", s), ("casm", c), ("certificate", t)]:
        require(receipt["backend"][key + "_sha256"] == digest(path), key)
    if placed:
        require(receipt["lir_sha256"] == digest(lir) and receipt["lir_certificate_sha256"] == digest(wit),
                "unbound LIR")
    sierra = json.loads(invoke(tools.checker, "sierra-casm-prove", version, fid, s, c, t, *flags))
    require(sierra["scope"] == "all-admissible-sierra-inputs" and "source_sha256" not in sierra,
            "source claim at Sierra boundary")
    # Both producers still agree on the entire stale output after changing the source.
    source.write_text(src.replace("z * z", "z + z"))
    invoke(*request, refusal="source result disagrees")
    source.write_text(src + "\nmod unresolved;\n")
    invoke(*request, refusal="expected fn")
    # A consumer can select a different method with identical ABI.
    source.write_text(src + "\nfn other(x: felt252, y: felt252) -> felt252 { x }\n")
    peer = request.copy()
    peer[4] = "other"
    invoke(*peer, refusal="source result disagrees")
    source.write_text(src)
    wrong = request.copy()
    wrong[4] = src.split("fn ")[1].split("(")[0]
    invoke(*wrong, refusal="source parameter domains")
    wrong = request.copy()
    wrong[2] = "2.22.0" if version == "2.19.6" else "2.19.6"
    invoke(*wrong, refusal="profile mismatch")
    if placed:
        program = lir.read_bytes()
        lir.write_bytes(program + b" ")
        invoke(*request, refusal='"scope":"refused"')
        lir.write_bytes(program)
    original = c.read_bytes()
    bad = json.loads(original)
    branch = next(i for i in bad["instructions"] if "if" in i.get("text", ""))
    pc = branch["pc"] + 1
    bad["bytecode"][pc] = str(int(bad["bytecode"][pc]) + 1)
    c.write_text(json.dumps(bad))
    invoke(*request, refusal='"scope":"refused"')
    bad = json.loads(original)
    bad["instructions"][0]["hints"] = ["unsupported hint"]
    c.write_text(json.dumps(bad))
    invoke(*request, refusal='"scope":"refused"')
    c.write_bytes(original)
    require(invoke(*request) == raw, "replay after mutation")
    row["receipt"] = receipt
    row["sierra_receipt"] = sierra
    return row


PANIC_SOURCES = {
    # Direct panic in the entry.
    "panic": lambda payload: ("fn main(x: felt252) -> felt252 { if x == 0 { "
                              f"panic_with_felt252({payload}) }} else {{ x * x }} }}"),
    # `assert` in a non-inlined callee: the PanicResult reaches the entry through a direct call.
    "assert": lambda payload: ("#[inline(never)]\nfn guard(x: felt252) -> felt252 { "
                               f"assert(x != {payload}, 'guard'); x * x }}\n"
                               "fn main(x: felt252) -> felt252 { guard(x) + 1 }\n"),
}


def panic_control(tools, work, version, oracle, payload, form="panic"):
    """Both routes must refuse each unsupported panic form, even with complete CASM.

    The source fragment has no PanicResult outcome yet: Automatic.outputDomains
    has no domain for it, so the refusal is the Sierra typing obligation."""
    work.mkdir()
    source, s, c, t = [work / n for n in ("failed.cairo", "s", "c", "t")]
    source.write_text(PANIC_SOURCES[form](payload))
    if oracle:
        invoke(oracle, "compile", source, "--no-gas", "-o", s)
        invoke(oracle, "casm", s, "--no-gas", "-o", c)
        invoke(oracle, "cert", s, "--claims", "registry", "-o", t)
        fid, = [str(f["id"]["id"]) for f in json.loads(s.read_bytes())["funcs"]
                if f["id"]["debug_name"].endswith("::main")]
    else:
        fid = "0"
        invoke(tools.rust, "compile-cairo", source, "--target-cairo", version, "--frontend", "native",
               "-o", s, "--casm", c, "--no-gas", "--require-complete", "--cert-v1", t)
    failure = json.loads(invoke(tools.checker, "source-prove", version, source, "main", fid,
                                s, c, t, "--no-gas", "--json", refusal="callee return type"))
    require(failure["scope"] == "refused" and failure["entry"] == "main" and
            failure["function"] == fid and "statement " in failure["obligation"], failure)
    return dict(profile=version, route="reference" if oracle else "native", form=form,
                source_sha256=digest(source), diagnostic=failure)


def main():
    parser = argparse.ArgumentParser()
    for name in ("checker", "hs", "rust", "current"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--legacy", type=Path, help="also prove on the legacy 2.19.6 profile (not a release check)")
    parser.add_argument("--seed", type=int, default=3517)
    parser.add_argument("--report", type=Path)
    tools = parser.parse_args()
    profiles = [("2.22.0", tools.current)]
    if tools.legacy:
        profiles.insert(0, ("2.19.6", tools.legacy))
    os.environ.update(HC_HS=str(tools.hs.resolve()), HC_CHECK=str(tools.checker.resolve()))
    frozen = digest(tools.checker)
    rng = random.Random(tools.seed)
    rows, paths = [], []
    with tempfile.TemporaryDirectory() as tmp:
        for i in range(4):
            src = generate(rng, i)
            for version, reference in profiles:
                for oracle in (None, reference):
                    p = Path(tmp) / str(len(rows))
                    rows.append(check(tools, p, version, oracle, src))
                    paths.append(p)
        payload = rng.randrange(2, 100000)
        refused = [panic_control(tools, Path(tmp) / (form + version + str(bool(oracle))), version, oracle,
                                 payload, form)
                   for form in PANIC_SOURCES
                   for version, ref in profiles
                   for oracle in (None, ref)]
        lines = invoke("lake", "env", "lean", "-DwarningAsError=true", "--run",
                       "../tools/check_derived.lean", *paths, cwd=ROOT / "checker").splitlines()
        for row, result in zip(rows, lines, strict=True):
            row["search_and_replay"] = json.loads(result)
            require(row["search_and_replay"]["nodes"] == row["receipt"]["search_nodes"], row)
    require(frozen == digest(tools.checker), "checker changed during test")
    if tools.report:
        tools.report.parent.mkdir(parents=True, exist_ok=True)
        tools.report.write_text(json.dumps(dict(checker=frozen, seed=tools.seed, rows=rows, refused=refused), indent=2) + "\n")
    print(f"{len(rows)} source proofs, {len(rows)} Sierra proofs, {6*len(rows)} rejected covers, "
          f"{len(rows)} missing-rule refusals and successful retries, {len(refused)} panic refusals")


if __name__ == "__main__":
    main()
