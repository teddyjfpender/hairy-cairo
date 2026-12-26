"""Prove the pinned Payment transfer law on every accepted VM witness.

The static proof runs without private cells or traces. A constructive proof
covers sufficiently funded typed Payment calls. A separate
replay exercises accepted histories. See tools/MeteredPayment.md for scope.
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
PROGRESS = tuple("MeteredPayment" + name for name in (
    "Values", "Calculation", "Step", "CPU", "Routes", "Template", "Memory", "Range",
    "Receipt", "IO", "Reply", "Records", "Visits", "Frame", "Progress", "Case",
    "EntryFacts", "Constructor", "Balances", "Ledger", "History", "Lifecycle"))
FUNDED = ("constructor_progress", "transfer_progress", "getter_progress")
OTHER_LAWS = ("constructor_all", "balances_all")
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
    for module in MODULES + PROGRESS:
        printed = lean_run([lean, *FLAGS, "-o", work / f"{module}.olean", f"{module}.lean"], env, TOOLS)
        for name, items in re.findall(r"'(MeteredPayment\.[.\w]+)' depends on axioms:\s*\[([^\]]*)\]",
                                      printed.decode()):
            used = {item.strip() for item in items.split(",")}
            require(used <= AXIOMS, f"unexpected transitive assumptions of {name}")
            audited[name] = sorted(used)
    def collect(prefix, names):
        result = {}
        for name in names:
            require(prefix + name in audited, "missing proof audit for " + name)
            result[prefix + name] = audited[prefix + name]
        return result
    return (collect("MeteredPayment.", THEOREMS), collect("MeteredPayment.Progress.", FUNDED),
            collect("MeteredPayment.Entries.", OTHER_LAWS),
            collect("MeteredPayment.History.", ("Settled.bounds", "all_histories", "preserved",
                                                "healthy_after", "funded_history", "lifecycle")))


def payment_case(raw):
    """A strict wire format. Preserve repeated keys and the entire event sequence."""
    data = decode(raw)
    require(type(data) is dict, "expected a payment case object")
    common = {"entry", "caller", "address", "budget", "step_limit", "cells", "events"}
    entry = data.get("entry")
    domains = {"constructor": (("spender", "payer", "grant"), 52620, 73),
               "transfer_from": (("amount",), 145500, 176), "balances": ((), 53920, 70)}
    require(type(entry) is str and entry in domains, "expected constructor, transfer_from or balances")
    names, minimum, steps = domains[entry]
    require(set(data) == common | set(names), "unexpected or missing payment case fields")

    def natural(s, label, bound):
        require(type(s) is str and len(s) <= 76 and re.fullmatch(r"0|[1-9][0-9]*", s)
                and int(s) < bound, f"invalid or noncanonical {label}")
        return int(s)

    for name in ("caller", "address", *names):
        bits = 251 if name in ("caller", "address", "spender") else 128
        natural(data[name], name, 2**bits)
    require(natural(data["budget"], "budget", 2**64) >= minimum, "outside funded gas profile")
    require(type(data["step_limit"]) is int and data["step_limit"] >= steps,
            "unsupported payment step limit")
    prime = 2**251 + 17 * 2**192 + 1
    for name in ("cells", "events"):
        require(type(data[name]) is list, name + " must be an array")
        for pair in data[name]:
            require(type(pair) is list and len(pair) == 2, "expected a pair in " + name)
            if name == "cells":
                natural(pair[0], "storage key", 2**251)
                natural(pair[1], "storage value", prime)
            else:
                for row in pair:
                    require(type(row) is list, "expected event keys and data")
                    for word in row:
                        natural(word, "event word", prime)
    return {**{k: data[k] for k in common}, "calldata": [data[name] for name in names]}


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
    supplied = getattr(args, "payment_case", None)
    raw_case = Path(supplied).read_bytes() if supplied is not None else None
    case = payment_case(raw_case) if raw_case is not None else None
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
        projected["payment_case"] = case
        job = folder / "public.json"
        job.write_bytes(canonical(projected))
        audited, funded, entry_laws, history = build_payment(lean, env, work)
        checked = decode(lean_run([lean, *FLAGS, "--run", DRIVER, job], env, work))
        same(checked["status"], "recognized", "payment obligation check failed")
        same(checked["selector"], plan["calls"][1]["selector"], "incorrect selected entry")
        same(checked["rejected_mutations"], 5 if projected["controls"] else 0, "missing control")
        same(checked["funded"], True, "missing funded progress")
        same(checked["getter"], plan["calls"][2]["selector"], "incorrect balances entry")
        same([p["name"] for p in checked["paths"]],
             ["constructor", "success", "wrong_spender", "insufficient_balance", "overflow",
              "allowance", "balances"], "missing funded path")
        same(checked["paths"][-1], {"name": "balances", "steps": 70, "used": 4, "spent": 52300,
                                   "requests": 3, "return_words": None}, "incorrect balances path")
        same(checked["entry_laws"], True, "constructor and getter obligations missing")
        same(checked["entry_controls"], 4 if projected["controls"] else 0, "missing entry control")
        same(checked["progress_controls"], 9 if projected["controls"] else 0, "missing funded control")
        same(checked["history_controls"], 5 if projected["controls"] else 0, "missing history control")
        same(checked["lifecycle_controls"], 7 if projected["controls"] else 0, "missing lifecycle control")
        result = checked["payment_case"]
        if case is not None:
            for key in ("caller", "address", "budget", "step_limit", "entry", "calldata"):
                same(result[key], case[key], "payment request mismatch: " + key)
            for key in ("cells", "events"):
                same(result["before"][key], case[key], "payment prestate mismatch: " + key)
            for key in ("typed_frame_accepted", "closed_frame_accepted"):
                same(result[key], True, "unverified payment case")
            result["input_sha256"] = digest(raw_case)
        else:
            same(result, None, "unexpected payment case")
        reached = exercise(lean, env, work, raw, pins)
        if case is not None:
            same(sha256_file(Path(supplied)), digest(raw_case), "payment case changed during check")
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
        "controls": {"rejected_code_changes": checked["rejected_mutations"],
                     "constructed_cases": checked["progress_controls"],
                     "rejected_entry_changes": checked["entry_controls"]},
        "history_laws": {
            "status": "proved_for_finite_transfer_histories",
            "theorems": list(history), "axioms": history, "control_calls": checked["history_controls"],
            "scope": "One class, typed table and owner, ordered transfer_from calls only",
            "settlement": "Every MeteredHistory.run success with one calldata felt per call",
            "progress": "Existence under the funded transfer profile with a common healthy start",
            "published": "Prior events followed by one PaymentSent per success in order",
            "lifecycle": {
                "scope": "Empty storage and events, constructor, any finite transfers, then balances",
                "assumptions": "One owner and typed dispatch, funded bounds for each call",
                "readback": ["initial payer - committed", "committed", "initial grant - committed"],
                "control_calls": checked["lifecycle_controls"]}},
        "entry_laws": {
            "status": "proved_for_accepted_witnesses",
            "theorems": list(entry_laws), "axioms": entry_laws,
            "constructor": {"selector": checked["constructor"], "offset": 183,
                            "scope": "Any three calldata felts, exact typed initialization or rollback"},
            "balances": {"selector": checked["getter"], "offset": 116,
                         "scope": "Unchanged state and exact successful u128 readback in order"}},
        "payment_case": result,
        "funded_progress": {
            "status": "proved_for_typed_funded_calls",
            "theorems": list(funded), "axioms": funded,
            "scope": "Constructed witness passes Metered.check and MeteredABI.accepts",
            "assumptions": ["Same pinned class, CASM and compiler projection",
                            "cairoTesting222, budget < 2^64, caller/address/storage keys < 2^251",
                            "Valid felt storage, most recent binding first, arbitrary prior events"],
            "constructor": {"selector": checked["constructor"], "offset": 183,
                            "arguments": "spender < 2^251, payer and grant < 2^128",
                            "minimum_budget": 52620, "minimum_step_limit": 73},
            "transfer_from": {"argument": "one u128", "minimum_budget": 145500,
                              "minimum_step_limit": 176,
                              "prestate": "spender < 2^251 and payer, recipient and grant < 2^128"},
            "balances": {"selector": checked["getter"], "offset": 116, "argument": "empty",
                         "minimum_budget": 53920, "minimum_step_limit": 70,
                         "prestate": "spender < 2^251 and payer, recipient and grant < 2^128"},
            "paths": checked["paths"], "all_witnesses_unique": False},
        "reachability": reached, "totality_proved": False, "whole_class_proved": False,
        "source_correctness_proved": False, "deployment_covered": False,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--class", type=Path, dest="source", required=True)
    for flag in ("casm", "vm-root", "oracle"):
        parser.add_argument("--" + flag, type=Path, required=True)
    parser.add_argument("--payment-case", type=Path, metavar="FILE",
                        help="check a funded call from JSON (tools/MeteredPayment.md)")
    parser.add_argument("--controls", action="store_true",
                        help="challenge class, funded cases, inputs and receipts")
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args()
    try:
        frozen(args.source, args.casm)
        if args.payment_case is not None:
            payment_case(args.payment_case.read_bytes())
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
        print("Proved funded typed progress on all three entries.")
        print("Unrestricted totality, compiler correctness and deployment remain outside scope.")
        if report["payment_case"] is not None:
            print(json.dumps(report["payment_case"], indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
