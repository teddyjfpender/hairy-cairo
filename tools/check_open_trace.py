"""Open VM execution checks on compiler output and independently run Sierra."""
import argparse
from copy import deepcopy
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import tempfile

PRIME = 2**251 + 17 * 2**192 + 1
CALL = """#[inline(never)]
fn square(x: felt252) -> felt252 { x * x }
fn main(x: felt252) -> felt252 { square(x) }
"""


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def run(*command, env=None, refusal=None):
    p = subprocess.run(command, text=True, capture_output=True, timeout=90, env=env)
    if refusal is not None:
        require(p.returncode == 1 and not p.stdout and refusal in p.stderr,
                f"expected {refusal}, got {p.returncode} {p.stderr or p.stdout}")
        return None
    require(p.returncode == 0, f"{command[1]} failed with {p.stderr or p.stdout}")
    return json.loads(p.stdout)


def compile_case(args, root, name, text):
    source = root / f"{name}.cairo"
    source.write_text(text)
    directory = root / name
    env = {k: v for k, v in os.environ.items() if k not in ("HC_CORELIB", "HC_SCARB_METADATA")}
    env.update(HC_HS=str(args.hs), HC_ORACLE=str(args.oracle), HC_CHECK=str(args.checker))
    run(args.hc, "certify", source, "--no-gas", "--require", "typed", "-o", directory,
        "--json", env=env)
    return tuple(directory / f"{stem}.json" for stem in ("sierra", "casm", "cert"))


def oracle(args, files, inputs):
    params = [item for n in inputs for item in ("--arg", str(n))]
    raw = run(args.oracle, "run", files[0], "--trace", "--no-gas", *params)
    require(raw["status"] == "success", "reference run failed")
    return raw


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def execution(files, fid, inputs, steps, frame):
    code = [int(n) % PRIME for n in json.loads(files[1].read_text())["bytecode"]]
    return dict(format="hc-execution/open/v1", sierra_sha256=digest(files[0]),
                casm_sha256=digest(files[1]), certificate_sha256=digest(files[2]),
                function_id=fid, steps=steps, args=[[str(n)] for n in inputs],
                memory=list(map(str, [0, *code, *inputs, *frame])))


def replay(args, files, witness, *, refusal=None):
    path = files[0].parent / "execution.json"
    path.write_text(json.dumps(witness))
    receipt = run(args.checker, "sierra-casm-run", *files, path, "--no-gas", "--json",
                  refusal=refusal)
    if refusal is None:
        require(receipt["format"] == "hc-check/sierra-casm-run-open/v1" and
                receipt["function_id"] == witness["function_id"] and
                receipt["arguments"] == witness["args"] and receipt["production"] is False and
                receipt["execution_sha256"] == digest(path) and receipt["backend"]["kernel"] is True,
                "wrong receipt identity")
        for label, file in zip(("sierra", "casm", "certificate"), files, strict=True):
            require(receipt["backend"][label+"_sha256"] == digest(file), f"wrong {label} digest")
    return receipt


def signed_call(args, root):
    files = compile_case(args, root, "call", CALL)
    code = json.loads(files[1].read_text())
    require(code["bytecode"][4] == "-3", "compiler no longer emits call rel -3")
    reference = oracle(args, files, [7])
    w = execution(files, 1, [7], 4, [14, 14, 7, 10, 6, 49])
    result = replay(args, files, w)
    require(result["values"] == reference["values"] == ["49"] and
            result["steps_including_ret"] == reference["resources"]["steps"] == 5 and
            reference["pcs"] == [2, 3, 0, 1, 5], "relative call differs from reference")
    for field in ("sierra_sha256", "certificate_sha256", "casm_sha256"):
        replay(args, files, dict(w, **{field: "0"*64}), refusal="OBL-AUTO-RUN")
    replay(args, files, dict(w, args=[["8"]]), refusal="argument mismatch")
    replay(args, files, dict(w, steps=5), refusal="step count")
    wrong = deepcopy(w)
    wrong["memory"][5] = str(PRIME - 4)
    replay(args, files, wrong, refusal="pc 3, signed immediate -3 at word 4")
    wrong["memory"][5] = "-3"
    replay(args, files, wrong, refusal="OBL-AUTO-RUN: invalid memory word")
    edited = files[1].with_name("edited.json")
    for k, n, reason in [(3, "-1", "negative opcode at pc 3: -1"),
                         (4, str(-PRIME), "noncanonical word at pc 4"),
                         (4, str(PRIME), "noncanonical word at pc 4"),
                         (4, "-03", "noncanonical word at pc 4"),
                         (4, str(PRIME-3), "OBL-GLUE-INSTANCE")]:
        changed = deepcopy(code)
        changed["bytecode"][k] = n
        edited.write_text(json.dumps(changed))
        replay(args, (files[0], edited, files[2]), dict(w, casm_sha256=digest(edited)), refusal=reason)
    require(digest(files[1]) == w["casm_sha256"], "original signed bytes changed")
    print("Open VM call rel -3 matched the reference through RET and rejected altered witnesses.")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    for name in ("hs", "checker", "hc", "oracle"):
        cli.add_argument(name, type=Path)
    args = cli.parse_args()
    with tempfile.TemporaryDirectory(prefix="hc-open-trace-") as tmp:
        signed_call(args, Path(tmp))


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, subprocess.TimeoutExpired) as exc:
        raise SystemExit(f"[OBL-AUTO-RUN] {__file__}: {exc}") from exc
