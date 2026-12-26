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
HOLE = """fn main(f: felt252, x: felt252) -> felt252 {
    if f == 0 { x } else { x * x + x }
}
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


def replay(args, files, witness, *, refusal=None, trace=False, claim=None):
    path = files[0].parent / "execution.json"
    path.write_text(json.dumps(witness))
    flags = ["--trace"] if trace else []
    if claim is not None:
        expected = path.with_name("expected-trace.json")
        expected.write_text(json.dumps(claim))
        flags = ["--expect-trace", expected]
    receipt = run(args.checker, "sierra-casm-run", *files, path, *flags, "--no-gas", "--json",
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
    expected = observation(w, reference["pcs"], [
        (10, 10, 10, 9, 7), (11, 10, 11, 12, 5), (13, 13, 13, 10, 10),
        (14, 13, 11, 12, 12), (14, 10, 8, 9, 9)], 14)
    check_trace(args, files, w, expected)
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


def observation(witness, pcs, stack, end):
    """Independently expected pre-step registers and operand addresses.

    The oracle supplies the ordered zero-based PCs. The stack values and
    operand addresses below follow the individual compiled instructions.
    """
    rows = []
    used = set()
    for pc, (ap, fp, dst, op0, op1) in zip(pcs, stack, strict=True):
        used.update([1 + pc, dst, op0, op1])
        rows.append(dict(pc=str(pc+1), ap=str(ap), fp=str(fp), dst=str(dst), op0=str(op0), op1=str(op1)))
    return dict(format="hc-cpu-trace/v1", image_words=str(len(witness["memory"])), rows=rows,
                terminal=dict(pc=str(end), ap=str(end), fp=str(end)),
                cells=[dict(address=str(k), value=witness["memory"][k]) for k in sorted(used)])


def check_trace(args, files, witness, expected):
    basic = replay(args, files, witness)
    require("trace" not in basic, "changed default receipt")
    traced = replay(args, files, witness, trace=True)
    require(traced == dict(basic, trace=expected), "wrong sparse projection or changed execution")
    checked = replay(args, files, witness, claim=expected)
    require(checked == traced, "independent expectation changed the trace")
    return traced


def holes(args, root):
    files = compile_case(args, root, "hole", HOLE)
    zero = oracle(args, files, [0, 7])
    require(zero["pcs"] == [0, 2, 4, 5] and zero["values"] == ["7"], "wrong zero branch")
    empty = execution(files, 0, [0, 7], 3, [16, 16, 0, 7])
    filled = execution(files, 0, [0, 7], 3, [16, 16, 999, 7])
    sparse = observation(empty, zero["pcs"], [
        (14, 14, 10, 13, 2), (14, 14, 13, 13, 4),
        (15, 14, 15, 13, 11), (16, 14, 12, 13, 13)], 16)
    closed = dict(format="hc-execution/closed/v1", casm_sha256=empty["casm_sha256"],
                  memory=empty["memory"], steps=empty["steps"])
    replay(args, files, closed, trace=True, refusal="OBL-AUTO-TRACE: expected an open execution")
    left = check_trace(args, files, empty, sparse)
    right = check_trace(args, files, filled, sparse)
    require(left["execution_sha256"] != right["execution_sha256"] and
            left["values"] == right["values"] == zero["values"] and
            left["steps_including_ret"] == zero["resources"]["steps"] == 4,
            "changed skipped cell must change only the witness digest")
    require("14" not in {cell["address"] for cell in sparse["cells"]}, "read the skipped cell")
    for x in (0, 7):
        taken = oracle(args, files, [1, x])
        require(taken["pcs"] == [0, 6, 7, 8], "wrong taken branch")
        used = execution(files, 0, [1, x], 3, [16, 16, x*x, x*x+x])
        actual = observation(used, taken["pcs"], [
            (14, 14, 10, 13, 2), (14, 14, 14, 11, 11),
            (15, 14, 15, 14, 11), (16, 14, 12, 13, 13)], 16)
        result = check_trace(args, files, used, actual)
        require(result["values"] == taken["values"] == [str(x*x+x)] and
                dict(address="14", value=str(x*x)) in result["trace"]["cells"],
                "a touched zero must remain in the table")
        replay(args, files, used, claim=sparse, refusal="rows[1].pc")

    def reject(candidate, where):
        replay(args, files, filled, claim=candidate, refusal="OBL-AUTO-TRACE: " + where)

    for field in ("pc", "ap", "fp", "dst", "op0", "op1"):
        changed = deepcopy(sparse)
        changed["rows"][2][field] = "123"
        reject(changed, f"rows[2].{field}")
    reject(dict(sparse, terminal=dict(sparse["terminal"], pc="6")), "terminal.pc")
    reject(dict(sparse, rows=sparse["rows"][:-1]), "rows.length")
    reject(dict(sparse, image_words="17"), "image_words")
    changed = deepcopy(sparse)
    changed["cells"].insert(-1, dict(address="14", value="999"))
    reject(changed, "cells[10].address")
    reject(dict(sparse, cells=sparse["cells"][:-1]), "cells.length")
    changed = deepcopy(sparse)
    changed["cells"][-1]["value"] = "8"
    reject(changed, "cells[10].value at 15, first used by rows[2]")
    changed = deepcopy(sparse)
    changed["rows"][1]["ap"] = "014"
    reject(changed, "rows[1]: ap is noncanonical")
    changed = deepcopy(sparse)
    changed["cells"][0]["value"] = str(PRIME)
    reject(changed, "cells[0]: value outside the field")
    reject(dict(sparse, format="hc-cpu-trace/v2"), "unsupported trace format")
    reject(dict(sparse, cells=sparse["cells"] + sparse["cells"][-1:]), "cells.length")
    reject(dict(sparse, invented=[]), "unexpected or missing trace field")
    missing = deepcopy(sparse)
    del missing["rows"][0]["op0"]
    reject(missing, "rows[0]: unexpected or missing row field")
    wrong = deepcopy(filled)
    wrong["memory"][15] = "8"
    replay(args, files, wrong, claim=sparse, refusal="OBL-AUTO-RUN")
    print("Sparse CPU observations matched both branches, the skipped cell and a touched zero.")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    for name in ("hs", "checker", "hc", "oracle"):
        cli.add_argument(name, type=lambda path: Path(path).resolve())
    args = cli.parse_args()
    with tempfile.TemporaryDirectory(prefix="hc-open-trace-") as tmp:
        signed_call(args, Path(tmp))
        holes(args, Path(tmp))


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, subprocess.TimeoutExpired) as exc:
        raise SystemExit(f"[OBL-AUTO-RUN] {__file__}: {exc}") from exc
