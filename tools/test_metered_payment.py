"""Prove the pinned Payment transfer law on every accepted VM witness.

The static proof runs without private cells or traces. A separate replay
exercises the theorem's premises on successful and panicking calls. The
proof is about this entry, not whole-class totality or a deployed contract.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

TOOLS = Path(__file__).resolve().parent
sys.path.insert(0, str(TOOLS))
from _common import UPSTREAM_VERSION, sha256_file  # noqa: E402
from allowance_scenario import RECORD, layout, scenario  # noqa: E402
from check_class_binding import canonical, decode, digest, require, same  # noqa: E402
from check_contract_case import setup  # noqa: E402
from check_contract_vm import BRIDGE, ROOTS, VM_PIN, build_abi, prepare, request  # noqa: E402

FORMAT = "hc-metered-payment/v1"
MODULES = ("MeteredPaymentEquation", "MeteredPaymentFlow", "MeteredPaymentFacts",
           "MeteredPaymentArithmetic", "MeteredPaymentPackets", "MeteredPaymentTranscript",
           "MeteredPayment")
THEOREMS = ("success", "monitor", "denied", "all_witnesses", "paired", "successive")
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FLAGS = ("-j1", "-s65536", "-DwarningAsError=true", "-DautoImplicit=false")
DRIVER = TOOLS / "MeteredPaymentCheck.lean"


def frozen(source, casm):
    """Check both original files before calling the compiler or Lean."""
    pins = decode(RECORD.read_bytes())["variants"]["reference"]
    pair = source.read_bytes(), casm.read_bytes()
    for data, key in zip(pair, ("class_sha256", "casm_sha256"), strict=True):
        same(digest(data), pins[key], f"unsupported Payment artifact ({key})")
    return pair, pins


def lean_run(command, env, cwd):
    result = subprocess.run(command, cwd=cwd, env=env, capture_output=True, timeout=420)
    require(result.returncode == 0, (result.stdout + result.stderr)[-1500:].decode(errors="replace"))
    return result.stdout


def build_payment(lean, env, work):
    """Use a prepared check_contract_vm.build_abi directory and the same toolchain."""
    spec = Path("HairyCairoSpec/Host/Payment.lean")
    lean_run([lean, *FLAGS, "-o", work / spec.with_suffix(".olean"), spec], env, TOOLS.parent / "spec")
    audited = {}
    for module in MODULES:
        printed = lean_run([lean, *FLAGS, "-o", work / f"{module}.olean", f"{module}.lean"], env, TOOLS)
        if module == "MeteredPayment":
            for name, items in re.findall(r"'(MeteredPayment\.\w+)' depends on axioms: \[([^\]]*)\]",
                                          printed.decode()):
                used = set(items.split(", "))
                require(used <= AXIOMS, f"unexpected transitive assumptions of {name}")
                audited[name] = sorted(used)
    same(sorted(audited), sorted("MeteredPayment." + n for n in THEOREMS), "missing proof audit")
    return audited


def projection(plan, slots, controls):
    sites = [{"pc": pc, "reg": hint["base"]["register"], "offset": hint["base"]["offset"],
              "delta": hint["add"]} for pc, hint in plan["hints"] if hint["kind"] == "SystemCall"]
    return {"words": plan["words"], "dispatch": plan["dispatch"], "sites": sites,
            "slots": slots, "controls": controls}


def exercise(lean, env, work, raw, pins):
    """Non-vacuity check. Build accepted witnesses without requesting Spending.check."""
    plan = decode(raw.read_bytes())
    require(all("spending" not in row for row in plan["calls"]), "unexpected monitor requirement")
    rows = decode(lean_run([lean, *FLAGS, "--run", BRIDGE, raw], env, work))
    fields = ("status", "values", "steps", "effects", "gas_counter", "range_check")
    for got, expected in zip(rows, pins["observations"], strict=True):
        require("spending_ok" not in got, "application monitor leaked into the replay")
        same({k: got[k] for k in fields}, {k: expected[k] for k in fields}, "changed accepted evidence")
    same([r["status"] for r in rows], ["success", "success", "success", "panic", "success",
                                       "panic", "success"], "missing branch coverage")
    same(rows[2]["values"], rows[6]["values"], "failed transfer changed the readback")
    return {"scope": "one checked history", "accepted_calls": len(rows),
            "monitor_requested": False, "final_readback": rows[6]["values"],
            "transfers": [{"caller": plan["calls"][i]["caller"],
                           "amount": plan["calls"][i]["calldata"][0], "status": rows[i]["status"],
                           "steps": rows[i]["steps"], "requests": len(rows[i]["effects"])}
                          for i in (1, 3, 5)]}


def prove(args, lean, env, work):
    """Run after prepare and build_abi. The work directory must be private to this invocation."""
    pair, pins = frozen(args.source, args.casm)
    oracle = args.oracle.resolve(strict=True)
    identity = sha256_file(oracle)
    work = work.resolve()
    with tempfile.TemporaryDirectory(dir=work) as directory:
        folder = Path(directory)
        source, casm = folder / "class.json", folder / "casm.json"
        for submitted, data in zip((source, casm), pair, strict=True):
            submitted.write_bytes(data)
        raw, _, _, _ = setup(oracle, folder, source, casm, scenario(request))
        plan = decode(raw.read_bytes())
        slots = layout(oracle, folder)
        same(slots, pins["spending_layout"], "layout differs from the reviewed selectors")
        projected = projection(plan, slots, bool(getattr(args, "controls", False)))
        job = folder / "public.json"
        job.write_bytes(canonical(projected))
        audited = build_payment(lean, env, work)
        checked = decode(lean_run([lean, *FLAGS, "--run", DRIVER, job], env, work))
        same(checked["status"], "recognized", "payment obligation check failed")
        same(checked["selector"], plan["calls"][1]["selector"], "incorrect selected entry")
        same(checked["rejected_mutations"], 5 if projected["controls"] else 0, "missing control")
        reached = exercise(lean, env, work, raw, pins)
        same([digest(x.read_bytes()) for x in (source, casm, args.source, args.casm)],
             [digest(x) for x in pair] * 2, "artifact changed during verification")
        same(identity, sha256_file(oracle), "oracle changed during verification")
    return {
        "format": FORMAT, "status": "proved_for_accepted_transfers", "artifact_status": "pinned",
        "class_sha256": digest(pair[0]), "casm_sha256": digest(pair[1]),
        "vm_source_sha256": VM_PIN, "oracle_sha256": identity, "cairo": UPSTREAM_VERSION,
        "scope": "Every accepted Payment.transfer_from witness with one calldata felt",
        "bindings": {
            "kind": "EXTERNAL", "entry": "transfer_from", "selector": checked["selector"],
            "offset": checked["offset"], "builtins": ["range_check"],
            "code_words": checked["words"], "system_sites": checked["sites"],
            "dispatch_entries": checked["entries"],
            "layout": dict(zip(("payer", "recipient", "remaining", "spender", "PaymentSent"),
                               slots, strict=True)),
            "caller": "immediate caller in [0,2^251)",
            "argument": "one felt, successful transfers require amount < 2^128",
            "prestate": "arbitrary valid sparse storage and prior events",
            "gas": "cairoTesting222, admitted budget < 2^64, caller-supplied step limit"},
        "theorems": list(audited), "axioms": audited,
        "assumptions": ["Reviewed file pins, compiler oracle, projection reader and Lean toolchain",
                        "MeteredABI.accepts for the exact public request, receipt and witness",
                        "Metered.pair for nested settlement, linked same-account state for two charges"],
        "controls": {"rejected_code_changes": checked["rejected_mutations"]},
        "reachability": reached, "totality_proved": False, "whole_class_proved": False,
        "source_correctness_proved": False, "deployment_covered": False,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--class", type=Path, dest="source", required=True)
    for flag in ("casm", "vm-root", "oracle"):
        parser.add_argument("--" + flag, type=Path, required=True)
    parser.add_argument("--controls", action="store_true", help="also challenge the static reader with corrupt code")
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args()
    try:
        frozen(args.source, args.casm)
        with tempfile.TemporaryDirectory() as directory:
            work = Path(directory).resolve()
            lean, env = prepare(args.vm_root.resolve(), work, ROOTS, VM_PIN)
            build_abi(lean, env, work)
            report = prove(args, lean, env, work)
    except (ValueError, KeyError, IndexError, OSError, subprocess.SubprocessError) as error:
        reason = " ".join(str(error).split())
        if args.json:
            print(json.dumps({"format": FORMAT, "status": "refused", "reason": reason}))
        print("[OBL-PAYMENT]", reason, file=sys.stderr)
        return 1
    if args.json:
        print(json.dumps(report, sort_keys=True))
    else:
        print(report["scope"])
        print("Proved authorization, allowance debit, conservation, publication, frame and rollback.")
        print("No proof of totality, source compilation, other entry points or deployment.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
