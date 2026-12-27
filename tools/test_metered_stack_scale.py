"""Check the two stack operand positions in the pinned multisig release."""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

TOOLS = Path(__file__).resolve().parent
sys.path.insert(0, str(TOOLS))
from check_class_binding import canonical, decode, digest, require, same  # noqa: E402
from check_contract_vm import ROOTS, VM_PIN, prepare  # noqa: E402
from oz_multisig import IDENTITY  # noqa: E402
from test_metered_payment import AXIOMS, FLAGS, lean_run  # noqa: E402

DEPENDENCIES = ("ABI", "Trace", "Price", "Guard", "Exit", "PaymentEquation", "PaymentFlow")
AUDIT = ("MeteredPayment.stackScaled", "MeteredPayment.Flow.stackScale", "MeteredPayment.Flow.stackScale_sound")


def paired(source, casm):
    """Freeze and check the exact bytes that supply the local test instructions."""
    raw = casm.read_bytes()
    same(digest(source.read_bytes()), IDENTITY["sierra_class_sha256"], "unexpected multisig Sierra")
    same(digest(raw), IDENTITY["compiled_class_sha256"], "unexpected multisig CASM")
    return [str(int(word, 16)) for word in decode(raw)["bytecode"]]


def audit(text):
    names = {}
    pattern = r"'(MeteredPayment\.[\w.]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
    for name, raw in re.findall(pattern, text):
        require(name not in names, "duplicate audit of " + name)
        used = {item.strip() for item in raw.split(",")} if raw else set()
        require(used <= AXIOMS, "unexpected assumption for " + name)
        names[name] = sorted(used)
    same(sorted(names), sorted(AUDIT), "missing or unexpected scale audit")
    return names


def build(lean, env, work, suffix):
    module = "Metered" + suffix
    return lean_run([lean, *FLAGS, "-o", work / (module + ".olean"), module + ".lean"], env, TOOLS)


def run(lean, env, work, words):
    """Use a private VM preparation with the payment flow dependencies already built."""
    proof = audit(build(lean, env, work, "StackScale").decode())
    path = work / "multisig-stack-words.json"
    path.write_bytes(canonical(words))
    output = decode(lean_run([lean, *FLAGS, "--run", TOOLS / "MeteredStackScaleCheck.lean", path], env, work))
    same(output, dict(stack_pcs=[4533, 7790, 5935, 5936], immediate_pc=20), "incomplete instruction checks")
    return dict(output, assumptions=proof)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--class", type=Path, dest="source", required=True)
    parser.add_argument("--casm", type=Path, required=True)
    parser.add_argument("--vm-root", type=Path, required=True)
    args = parser.parse_args()
    os.environ["LEAN_NUM_THREADS"] = "1"
    try:
        words = paired(args.source, args.casm)
        with tempfile.TemporaryDirectory(prefix="hc-stack-scale-") as directory:
            work = Path(directory).resolve()
            lean, env = prepare(args.vm_root.resolve(), work, ROOTS, VM_PIN)
            for suffix in DEPENDENCIES:
                build(lean, env, work, suffix)
            result = run(lean, env, work, words)
    except (ValueError, KeyError, IndexError, TypeError, OSError, subprocess.SubprocessError) as error:
        print("[OBL-STACK-SCALE] " + " ".join(str(error).split()), file=sys.stderr)
        return 1
    print(json.dumps(dict(result, vm_source_sha256=VM_PIN,
                          sierra_class_sha256=IDENTITY["sierra_class_sha256"],
                          compiled_class_sha256=IDENTITY["compiled_class_sha256"]), sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
