"""Verify the exact Payment class and exercise interleaved reads and payments.

Run from the Hairy Cairo root. See tools/MeteredPaymentClass.md for the
distinction between the kernel theorem, the three static computations
and the byte-to-Class projection. No supplied witness is assumed honest.
"""
from __future__ import annotations

import argparse
import copy
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

TOOLS = Path(__file__).resolve().parent
sys.path.insert(0, str(TOOLS))
import test_metered_payment as payment  # noqa: E402
from check_class_binding import Rejected, canonical, decode, digest, require, same  # noqa: E402

FORMAT = "hc-metered-payment-class/v1"
MODULES = ("Image", "Call", "Progress", "History", "Program", "Deploy", "")
EXPORTED = ("Original.ordered", "Original.signatures", "Original.dispatch", "Original.verified",
            "API.Safe.denied", "API.Safe.agree", "API.Each.after_prefix", "API.requested")
RULES = ("safe", "progress", "successful_iff", "denial", "erase_reads", "audit", "same_state",
         "schedule_ok", "installed", "final_unique", "deploy")
SUBJECT = {"words", "dispatch", "slots", "sites"}


def _audit(outputs):
    pattern = (r"'([.\w]+)' (?:depends on axioms:\s*\[([^\]]*)\]|"
               r"does not depend on any axioms)")
    observed = {}
    for log in outputs:
        for name, items in re.findall(pattern, log.decode()):
            used = {item.strip() for item in items.split(",") if item.strip()}
            require(used <= payment.AXIOMS, f"unexpected transitive assumptions of {name}")
            observed[name] = sorted(used)
    expected = {"MeteredPayment." + name for name in EXPORTED}
    expected.update("MeteredPayment.API.Rules." + name for name in RULES)
    expected.add("PaymentClassTest.readback")
    require(expected <= observed.keys(), f"missing class proof audits: {sorted(expected - observed.keys())}")
    return {name: observed[name] for name in sorted(expected)}


def _match(view, projected):
    """No projection extensions, class entries or unvisited words are ignored."""
    require(set(view) == SUBJECT, "invalid theorem subject")
    require(SUBJECT <= set(projected) <= SUBJECT | {"controls", "payment_case"},
            "incomplete or extended class projection")
    for field in sorted(SUBJECT):
        left, right = view[field], projected[field]
        require(type(left) is list and type(right) is list, f"invalid {field}")
        same(len(left), len(right), f"Payment {field} length differs")
        for i, (actual, expected) in enumerate(zip(left, right, strict=True)):
            same(actual, expected, f"Payment theorem subject differs at {field}[{i}]")


def _controls(view, projected):
    for field, index, key in (("words", -1, None), ("slots", 0, None), ("sites", 0, "delta"),
                              ("dispatch", 0, "signature"), ("dispatch", -1, "selector")):
        changed = copy.deepcopy(projected)
        if key is None:
            changed[field][index] = None
        else:
            changed[field][index][key] = None
        try:
            _match(view, changed)
        except Rejected:
            continue
        raise ValueError(f"accepted altered {field} in the control")


def verify_class(lean, env, work, projected):
    """After build_payment, check the aggregate against an independently pinned projection.

    Pass payment.projection(plan, slots, controls) from the authenticated compiler
    readback. As for build_payment, work and its imported oleans must be private
    to this invocation. This function does not read or authenticate raw files.
    """
    logs = []
    for suffix in MODULES:
        name = "MeteredPaymentClass" + suffix
        logs.append(payment.lean_run(
            [lean, *payment.FLAGS, "-o", work / f"{name}.olean", f"{name}.lean"], env, TOOLS))
    result = payment.lean_run([lean, *payment.FLAGS, "--run", "MeteredPaymentClassTest.lean"], env, TOOLS)
    audit, _, data = result.rstrip().rpartition(b"\n")
    audited = _audit([*logs, audit])
    view = decode(data)
    _match(view, projected)
    _controls(view, projected)
    return {
        "format": FORMAT, "status": "proved_for_original_payment_profile",
        "theorem": "MeteredPayment.Original.verified", "axioms": audited,
        "executable_projection_sha256": digest(canonical(view)),
        "code_words": len(view["words"]), "system_sites": len(view["sites"]),
        "dispatch": [{k: row[k] for k in ("kind", "selector", "offset", "builtins")}
                     for row in view["dispatch"]],
        "kernel": "Original.verified is conditional on Original.checked",
        "evaluated_static_checks": ["Progress.supported", "recognized", "Entries.covered"],
        "scope": "cairoTesting222, single owner, typed public messages, no nested calls",
        "safety": "Every accepted success has exact state and words. Each panic rolls back.",
        "progress": "Healthy state and funded bounds imply an accepted execution of the policy.",
        "denial": "Funded business denial has a checked panic. All accepted replies roll back.",
        "history": "Successful constructor on blank state, arbitrary interleaving of reads and transfers",
        "uniqueness": "Same messages and tags fix the committed state, successful replies fix words.",
        "limits": ["No universal success on authorized requests or universal panic payload or cost",
                   "No funded claim below the published bounds", "No deployment or source equivalence"],
    }


def verify_pair(args, lean, env, work):
    """Recompile the frozen pair after a caller has run build_payment in work."""
    pair, pins = payment.frozen(args.source, args.casm)
    oracle = args.oracle.resolve(strict=True)
    identity = payment.sha256_file(oracle)
    with tempfile.TemporaryDirectory(dir=work) as directory:
        folder = Path(directory)
        source, casm = folder / "class.json", folder / "casm.json"
        source.write_bytes(pair[0])
        casm.write_bytes(pair[1])
        raw, _, _, _ = payment.setup(oracle, folder, source, casm, payment.scenario(payment.request))
        plan = decode(raw.read_bytes())
        slots = payment.layout(oracle, folder)
    same(slots, pins["spending_layout"], "unexpected selector layout")
    same(payment.sha256_file(oracle), identity, "compiler changed during proof preparation")
    report = verify_class(lean, env, work, payment.projection(plan, slots, False))
    return dict(report, class_sha256=digest(pair[0]), casm_sha256=digest(pair[1]),
                oracle_sha256=identity, vm_source_sha256=payment.VM_PIN)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--class", type=Path, dest="source", required=True)
    for flag in ("casm", "vm-root", "oracle"):
        parser.add_argument("--" + flag, type=Path, required=True)
    args = parser.parse_args()
    try:
        payment.frozen(args.source, args.casm)
        with tempfile.TemporaryDirectory() as directory:
            work = Path(directory).resolve()
            lean, env = payment.prepare(args.vm_root.resolve(), work, payment.ROOTS, payment.VM_PIN)
            payment.build_abi(lean, env, work)
            payment.build_payment(lean, env, work)
            result = verify_pair(args, lean, env, work)
    except (ValueError, KeyError, IndexError, OSError, subprocess.SubprocessError) as exc:
        print("[OBL-PAYMENT-CLASS]", " ".join(str(exc).split()), file=sys.stderr)
        return 1
    print(json.dumps(result, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
