"""Check full u256 direct and delegated payments on the original metered OpenZeppelin ERC20."""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

TOOLS = Path(__file__).resolve().parent
sys.path.insert(0, str(TOOLS))
from _common import sha256_file  # noqa: E402
from check_class_binding import canonical, decode, digest, require, same  # noqa: E402
from check_contract_vm import ROOTS, VM_PIN, build_abi, prepare  # noqa: E402
from test_metered_oz import bind, frozen  # noqa: E402
from test_metered_oz_spend import PROJECTION, audit, build, driver_sha256, natural  # noqa: E402
from test_metered_oz_reuse import build_modules  # noqa: E402
from test_metered_oz_approval import SUPPORT, MODULES as APPROVAL, approval_sha256  # noqa: E402
from test_metered_oz_pay import MODULES as PAY, actors, payment_sha256  # noqa: E402
from test_metered_payment import FLAGS, lean_run  # noqa: E402

FORMAT = "hc-metered-oz-wide/v1"
PREFIX = "MeteredOZ.Wide."
MODULES = tuple("MeteredOZWide" + suffix for suffix in (
    "Affine", "Domain", "Selection", "Words", "Ranges", "Facts", "Tape", "Step", "CPU",
    "Memory", "Ports", "Records", "Replay", "Receipt", "IO", "Frame", "Policy", "Progress",
    "", "Live", "History", "Pilot", "Client"))
CLIENTS = ("MeteredOZWideCheck", "MeteredOZWideEdges")
AUDITS = tuple("Plan." + name for name in (
    "admission_ok", "atCell", "attempt", "bound", "boundary_ok", "cached_eq", "closed", "complete",
    "cpu_sound", "hashes_ok", "header", "height", "input", "install", "order", "output", "ports",
    "program", "range_ok", "returned", "settlement_ok", "shape_ok", "stop_eq"
)) + ("Form.run_atom", "Form.run_const", "Form.run_minus", "Form.run_plus", "Live.log", "Live.store",
      "Packet.checked_ok", "Packet.size_eq", "Part.small", "Part.word_eq", "after_payment", "any_success",
      "available", "credit_eval", "cut_ok", "debit_eval", "direct", "encode_ok", "facts", "failed_word",
      "finite_spec", "funded_iff", "grant_eval", "history", "history_progress", "initial_read", "issued_ok",
      "ledger", "listed", "narrow_ok", "nonzero", "payable_iff", "prepare", "progress", "refusal",
      "request_eq", "rise_ok", "spend_eval", "static", "step", "success", "unlimited_spec", "valid")
DENIALS = {
    "insufficient_allowance": b"ERC20: insufficient allowance",
    "insufficient_balance": b"ERC20: insufficient balance",
    "recipient_overflow": b"u256_add Overflow",
}
EDGES = ("zero", "direct_max", "direct_overflow", "high_exact", "allowance_before_balance",
         "high_balance_short", "high_overflow", "last_carry_overflow", "two_carries_overflow",
         "unlimited_max", "two_borrows_and_carry", "maximum_finite", "low_balance_short",
         "finite_low_ones", "unlimited_short", "delegated_zero")


def wide_sha256():
    """Only this new driver and its modules. All prerequisite digests are separate."""
    paths = [TOOLS / (name + ".lean") for name in MODULES + CLIENTS]
    paths.append(Path(__file__).resolve())
    return digest("".join(f"{sha256_file(path)}  tools/{path.name}\n" for path in sorted(paths)).encode())


def check_edge(row):
    """Recalculate approval, failure priority, six storage values and tentative effect counts."""
    name = row["name"]
    payer, recipient, grant, amount = [natural(row[k], 2**256, k)
                                       for k in ("balance", "recipient_balance", "grant", "amount")]
    delegated = row["delegated"]
    require(type(delegated) is bool, name + " invalid mode")
    status = "success"
    if delegated and amount > grant:
        status = "insufficient_allowance"
    elif amount > payer:
        status = "insufficient_balance"
    elif amount + recipient >= 2**256:
        status = "recipient_overflow"
    paid = status == "success"
    finite = delegated and grant != 2**256 - 1
    charged = finite and status != "insufficient_allowance"
    debited = paid or status == "recipient_overflow"
    same(row["panic"], not paid, name + " status")
    expected = 1 if paid else int.from_bytes(DENIALS[status], "big")
    same(row["words"], [str(expected)], name + " panic data")
    same(row["attempted_writes"], 2 * (charged + debited + paid), name + " provisional writes")
    same(row["attempted_events"], charged + paid, name + " provisional events")
    same(row["balance_after"], str(payer - amount if paid else payer), name + " payer")
    same(row["recipient_after"], str(recipient + amount if paid else recipient), name + " recipient")
    same(row["grant_after"], str(grant - amount if finite and paid else grant), name + " grant")
    return dict(row, status=status)


def combine(plan, client, names):
    """Keep the symbolic acceptance and separate test vectors distinguishable."""
    for name, value in names.items():
        same(plan[name], str(value), "actor changed")
    same(plan["certified"], True, "symbolic payment check failed")
    same(plan["branch_count"], 122, "incomplete payment coverage")
    slots = [natural(x, 2**251 - 1, "storage key") for x in plan["slots"]]
    require(len(slots) == 3 and len({k + i for k in slots for i in (0, 1)}) == 6, "overlapping storage")
    same(plan["first_failure"], list(DENIALS), "failure order")
    same(plan["controls"], ["missing_instruction", "out_of_range", "wrong_carry", "missing_syscall"],
         "missing symbolic control")
    for field in ("amount_bits", "balance_bits", "allowance_bits"):
        same(plan[field], 256, "incomplete u256 coverage")
    same(plan["budget"], 1000000, "unexpected public gas budget")
    same(plan["minimum_steps"], 1024, "unexpected fuel bound")
    same([r["name"] for r in client["edges"]], list(EDGES), "missing edge case")
    rows = [check_edge(r) for r in client["edges"]]
    same(sorted({r["status"] for r in rows}), sorted(["success", *DENIALS]), "untested outcome")
    same(client["history"], dict(panics=[False, True, False, True, False], paid=str(2**128), charged="1"),
         "history accounting")
    result = dict(plan, edges=rows, history=client["history"])
    result["minimum_step_limit"] = result.pop("minimum_steps")
    return result


def prove_ready(args, lean, env, work):
    """Reuse a private freshly audited test_metered_oz_pay.prove directory."""
    names = actors(args)
    pair, pins = frozen(args.source, args.casm)
    oracle = args.oracle.resolve(strict=True)
    compiler = sha256_file(oracle)
    with tempfile.TemporaryDirectory(dir=work) as directory:
        job = Path(directory)
        _, dispatch, projection = bind(oracle, job, pair, pins, None, False)
        same(projection, PROJECTION, "changed class projection")
        path = job / "plan.json"
        doc = decode(path.read_bytes())
        path.write_bytes(canonical(dict(doc, **names, send=dispatch["transfer"], spend=dispatch["transfer_from"])))
        identity = sha256_file(path)
        proof = build_modules(lean, env, work, MODULES, PREFIX, AUDITS)
        sealed = dict(env, HC_OZ_WIDE_PLAN=str(path))
        plans, cases = [decode(lean_run([lean, *FLAGS, TOOLS / (name + ".lean")], sealed, work))
                        for name in CLIENTS]
        report = combine(plans, cases, names)
        same(identity, sha256_file(path), "changed plan")
        same(compiler, sha256_file(oracle), "changed compiler oracle")
        require(frozen(args.source, args.casm)[0] == pair, "changed original class")
    return dict(format=FORMAT, status="checked", axioms=proof, class_sha256=digest(pair[0]),
                casm_sha256=digest(pair[1]), projection_sha256=projection, oracle_sha256=compiler,
                vm_source_sha256=VM_PIN, spend_driver_sha256=driver_sha256(), plan=report,
                approval_driver_sha256=approval_sha256(), payment_driver_sha256=payment_sha256(),
                wide_driver_sha256=wide_sha256(), theorem=PREFIX + "payable_iff", profile="cairoTesting222",
                scope="For this checked deployment and valid sparse storage, success exists exactly when "
                      "allowance and balance suffice and recipient addition fits u256. First failures "
                      "are insufficient allowance, insufficient balance, then recipient_overflow. "
                      "All three have a constructed panic and force rollback on any accepted witness. "
                      "Other witnesses may panic on funded inputs. No unique gas or panic reason. "
                      "Transfer histories use the same actors, all three pairs open, limit 1024.")


def prove(args, lean, env, work):
    """Use after build_abi and test_metered_oz_spend.audit(build(...)) in a private directory."""
    actors(args)
    frozen(args.source, args.casm)
    for name in SUPPORT + APPROVAL + PAY:
        lean_run([lean, *FLAGS, "-o", work / (name + ".olean"), name + ".lean"], env, TOOLS)
    return prove_ready(args, lean, env, work)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--class", type=Path, dest="source", required=True)
    for key in ("casm", "oracle", "vm-root"):
        parser.add_argument("--" + key, type=Path, required=True)
    for name, default in (("token", 77), ("payer", 11), ("recipient", 22), ("spender", 33)):
        parser.add_argument("--" + name, default=str(default), help=name + " as a decimal u251")
    args = parser.parse_args()
    os.environ["LEAN_NUM_THREADS"] = "1"
    try:
        actors(args)
        frozen(args.source, args.casm)
        with tempfile.TemporaryDirectory(prefix="hc-oz-wide-") as directory:
            work = Path(directory).resolve()
            lean, env = prepare(args.vm_root.resolve(), work, ROOTS, VM_PIN)
            build_abi(lean, env, work)
            audit(build(lean, env, work))
            result = prove(args, lean, env, work)
    except (ValueError, TypeError, IndexError, KeyError, OSError, subprocess.SubprocessError) as error:
        print("[OZ wide] " + " ".join(str(error).split()), file=sys.stderr)
        return 1
    print(json.dumps(result, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
