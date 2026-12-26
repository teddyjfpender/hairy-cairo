"""Compare an original metered Payment class with its Rust and Lean executions.

This driver reports observations and optional independent class proofs.
A successful invocation can include a counterexample on a different pair.
"""
from __future__ import annotations

import argparse
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import UPSTREAM_VERSION, sha256_file  # noqa: E402
from allowance_scenario import RECORD, layout  # noqa: E402
from check_class_binding import canonical, decode, digest, require, same  # noqa: E402
from check_contract_case import integer, setup  # noqa: E402
from check_contract_vm import (BRIDGE, GAS, ROOTS, VM_PIN, build_abi, compare, prepare,  # noqa: E402
                               reference, request)

FORMAT = "hc-payment-execution/v1"
DEFAULT = {"spender": 33, "balance": 100, "grant": 20,
           "transfers": [{"caller": 33, "amount": 5}, {"caller": 44, "amount": 1},
                         {"caller": 33, "amount": 16}]}
U128 = "core::integer::u128"
ADDRESS = "core::starknet::contract_address::ContractAddress"


def history(doc):
    require(type(doc) is dict and doc.keys() == DEFAULT.keys(), "invalid Payment history fields")
    require(integer(doc["spender"], 2**251) and integer(doc["balance"], 2**128)
            and integer(doc["grant"], 2**128), "invalid Payment constructor")
    transfers = doc["transfers"]
    require(type(transfers) is list and 1 <= len(transfers) <= 32, "expected 1 to 32 transfers")

    def action(name, argv, caller):
        call = request(name, argv, gas=GAS)
        del call["expect"]
        return dict(call, caller=caller, probe_status=True)

    calls = [action("constructor", [doc["spender"], doc["balance"], doc["grant"]], 11)]
    for item in transfers:
        require(type(item) is dict and set(item) == {"caller", "amount"} and
                integer(item["caller"], 2**251) and integer(item["amount"], 2**128),
                "invalid transfer")
        calls.append(action("transfer_from", [item["amount"]], item["caller"]))
        calls.append(action("balances", [], 9))
    return calls


def check_abi(abi):
    methods = {}
    for part in abi:
        for row in part["items"] if part["type"] == "interface" else [part]:
            if row["type"] not in ("constructor", "function", "l1_handler"):
                continue
            key = row["name"]
            require(key not in methods, "duplicate Payment entry")
            methods[key] = (row["type"], [v["type"] for v in row["inputs"]],
                            [v["type"] for v in row.get("outputs", [])])
    same(methods, {
        "constructor": ("constructor", [ADDRESS, U128, U128], []),
        "transfer_from": ("function", [U128], []),
        "balances": ("function", [], [f"({U128}, {U128}, {U128})"]),
    }, "unsupported Payment ABI")


def prepare_pair(args, work, pair, calls):
    work.mkdir()
    src, image = work / "class.json", work / "image.json"
    for supplied, copy in zip(pair, (src, image), strict=True):
        copy.write_bytes(supplied.read_bytes())
    check_abi(decode(src.read_bytes())["abi"])
    path, _, inputs, stock = setup(args.oracle, work, src, image, calls)
    # The generic pair checker ignores legacy pythonic hints. This profile binds every field.
    same(decode(stock.read_bytes()), decode(image.read_bytes()), "full metered image mismatch")
    plan = decode(path.read_bytes())
    slots = layout(args.oracle, work)
    require(len(set(slots[:4])) == 4, "aliased storage slots")
    for q in plan["calls"]:
        q.update(include_trace=True, step_limit=4096)
        if q["name"] == "transfer_from":
            q["spending"] = slots
    path.write_bytes(canonical(plan))
    return path, src, inputs, image, slots


def receipt(args, calls, job, vm):
    path, src, inputs, image, slots = job
    rust = reference(args, calls, path, src, inputs, image)
    compare(calls, rust, vm, fixture_rules=False)
    plan = decode(path.read_bytes())
    rows = []
    state = {"cells": [], "events": []}
    for q, r, v in zip(plan["calls"], rust, vm, strict=True):
        trace = v["trace"]
        same(trace["before"], state, "state changed between calls")
        if v["status"] == "panic":
            same(trace["after"], state, "failed application state was committed")
        state = trace["after"]
        require(len(trace["registers"]) == v["steps"] + 1, "incomplete CPU trace")
        rows.append({"request": q, "rust": r, "lean": v})
    return {"class_sha256": sha256_file(src), "casm_sha256": sha256_file(image),
            "dispatch": plan["dispatch"], "layout": slots, "calls": rows}


def proof_subject(execution):
    return {k: execution[k] for k in ("class_sha256", "casm_sha256")}


def prove_pairs(args, work, lean, env, jobs, results):
    """Only instantiate the checked theorem on the exact supported pair.

    Unknown bytecode still has useful history results. A proof tool failure
    on a known pair is an error and cannot turn into a successful check.
    """
    import test_metered_payment as theorem
    import test_metered_payment_class as aggregate

    expected = proof_subject(decode(RECORD.read_bytes())["variants"]["reference"])
    proved = None
    rows = []
    for job, result in zip(jobs, results, strict=True):
        subject = proof_subject(result)
        if subject != expected:
            rows.append(dict(subject, status="unsupported_artifact", theorems=[]))
            continue
        if proved is None:
            path, source, _, casm, slots = job
            inputs = argparse.Namespace(source=source, casm=casm, oracle=args.oracle, controls=True)
            proved = theorem.prove(inputs, lean, env, work)
            same(proof_subject(proved), subject, "theorem subject changed")
            same(proved["vm_source_sha256"], VM_PIN, "different proof VM")
            same(proved["oracle_sha256"], sha256_file(args.oracle), "different proof compiler")
            same(proved["status"], "proved_for_accepted_transfers", "unproved Payment subject")
            projected = theorem.projection(decode(path.read_bytes()), slots, False)
            proved["class_profile"] = aggregate.verify_class(lean, env, work, projected)
            if args.kernel_proof:
                from test_metered_payment_kernel import verify_kernel
                closed = verify_kernel(lean, env, work)
                same(closed["theorem"], "MeteredPayment.Original.closed", "wrong class theorem")
                same(closed["conditional_on_static_checks"], False, "undischarged static checks")
                proved["kernel_proof"] = closed
        rows.append(proved)
    return rows


def exercise(args, work, pairs, doc):
    calls = history(doc)
    fingerprints = [[sha256_file(x) for x in pair] for pair in pairs]
    jobs = [prepare_pair(args, work / str(i), pair, calls) for i, pair in enumerate(pairs)]
    lean, env = prepare(args.vm_root.resolve(), work, ROOTS, VM_PIN)
    build_abi(lean, env, work)
    replay = subprocess.run([lean, "-DwarningAsError=true", "-DautoImplicit=false", "--run",
                             BRIDGE, *(job[0] for job in jobs)], env=env,
                            stdout=subprocess.PIPE, timeout=1800)
    require(replay.returncode == 0, replay.stdout[-1500:])
    results = [receipt(args, calls, job, decode(line))
               for job, line in zip(jobs, replay.stdout.splitlines(), strict=True)]
    proofs = prove_pairs(args, work, lean, env, jobs, results) if args.proof_output else None
    same([[r["class_sha256"], r["casm_sha256"]] for r in results], fingerprints,
         "input changed during capture")
    same([[sha256_file(x) for x in pair] for pair in pairs], fingerprints, "input changed during replay")
    report = {"format": FORMAT, "scope": "finite history", "cairo": UPSTREAM_VERSION,
              "vm_source_sha256": VM_PIN, "bridge_sha256": sha256_file(BRIDGE),
              "runner_sha256": sha256_file(args.runner), "oracle_sha256": sha256_file(args.oracle),
              "history": doc, "executions": results, "claims": [], "deployment_covered": False}
    return report, proofs


def replay_matches(actual, recorded):
    """Rebuilds may differ in native code layout. All semantic evidence must match."""
    for side in (actual, recorded):
        for key in ("runner_sha256", "oracle_sha256"):
            h = side[key]
            require(type(h) is str and len(h) == 64 and all(c in "0123456789abcdef" for c in h),
                    "missing native binary identity")
    def observations(x):
        return {k: v for k, v in x.items() if k not in ("runner_sha256", "oracle_sha256")}

    same(observations(actual), observations(recorded), "different payment observations")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("vm-root", "oracle", "runner"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--pair", type=Path, nargs=2, action="append", required=True, metavar=("CLASS", "CASM"))
    parser.add_argument("--history", type=Path, help="JSON constructor and transfers")
    parser.add_argument("--proof-output", type=Path, help="also attempt the accepted-transfer proof for each pair")
    parser.add_argument("--kernel-proof", action="store_true",
                        help="also discharge the original class's static checks in the Lean kernel")
    parser.add_argument("--check", type=Path, help="repeat the comparison with a pinned prior report")
    parser.add_argument("--expect-sha256", help="independently saved SHA-256 of the canonical report")
    args = parser.parse_args()
    if args.kernel_proof and not args.proof_output:
        parser.error("--kernel-proof needs --proof-output")
    try:
        require(1 <= len(args.pair) <= 2, "give one or two class pairs")
        require((args.check is None) == (args.expect_sha256 is None), "--check needs --expect-sha256")
        prior = None
        if args.check:
            data = args.check.read_bytes()
            require(digest(data) == args.expect_sha256, "different report digest")
            prior = decode(data)
            require(type(prior) is dict and prior.get("format") == FORMAT, "unexpected report format")
        doc = decode(args.history.read_bytes()) if args.history else prior["history"] if prior else DEFAULT
        with tempfile.TemporaryDirectory(prefix="hc-payment-") as scratch:
            result, proofs = exercise(args, Path(scratch), args.pair, doc)
        if prior is not None:
            replay_matches(result, prior)
        data = canonical(result) + b"\n"
        if args.proof_output:
            proof = dict(format="hc-payment-proofs/v1", execution_sha256=digest(data), pairs=proofs)
            with args.proof_output.open("xb") as stream:
                stream.write(canonical(proof) + b"\n")
        sys.stdout.buffer.write(data)
    except (OSError, subprocess.SubprocessError, AttributeError, TypeError, IndexError,
            ValueError, KeyError, RecursionError, OverflowError) as error:
        sys.exit(f"Payment comparison unavailable: {error}")


if __name__ == "__main__":
    main()
