"""Check funded direct and delegated payments on the original OpenZeppelin ERC20."""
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
from test_metered_payment import FLAGS, lean_run  # noqa: E402

FORMAT = "hc-metered-oz-pay/v1"
MODULES = tuple("MeteredOZPay" + suffix for suffix in (
    "Domain", "Tape", "Words", "Step", "CPU", "Memory", "Ports", "Packets", "Records",
    "Replay", "Receipt", "IO", "Frame", "Selection", "Progress", ""))
AUDITS = tuple("Plan." + x for x in (
    "cached_eq", "cpu_sound", "boundary_ok", "complete", "program", "input", "output",
    "returned", "ports", "install", "bound", "atCell", "range_ok", "hashes_ok", "order",
    "stop_eq", "height", "admission_ok", "shape_ok", "header", "settlement_ok", "closed"
)) + ("Part.small", "Part.word_eq", "Packet.size_eq", "Packet.checked_ok", "issued_ok",
      "initial_read", "available", "Query.selected", "Query.listed", "Query.prepare",
      "grant_test", "narrow_ok", "static", "request_eq", "progress", "alternatives", "success",
      "payable_iff", "late_rollback", "positions", "ledger", "any_success", "cannot_pay", "refusal")


def payment_sha256():
    """Additional sources on top of the approval and spending drivers."""
    paths = [TOOLS / (name + ".lean") for name in MODULES + ("MeteredOZPayCheck",)]
    paths.append(Path(__file__).resolve())
    return digest("".join(f"{sha256_file(path)}  tools/{path.name}\n" for path in sorted(paths)).encode())


def actors(args):
    result = {k: natural(getattr(args, k), 2**251, k) for k in ("token", "payer", "recipient", "spender")}
    require(all(result[k] for k in ("payer", "recipient", "spender")), "nonzero payment actors required")
    require(result["payer"] != result["recipient"], "payer and recipient balances must be separate")
    return result


def check_report(report, names):
    for name, value in names.items():
        same(report[name], str(value), "actor changed")
    same(report["certified"], True, "symbolic payment check failed")
    slots = [natural(x, 2**251 - 1, "storage key") for x in report["slots"]]
    require(len(slots) == 3 and len({k + i for k in slots for i in (0, 1)}) == 6,
            "payment coordinates overlap")
    rows = report["branches"]
    same(len(rows), 13, "missing payment branch")
    # Independently check both refusal priorities and success on every boundary vector.
    for row in rows + report["outside_progress_domain"]:
        payer, grant, amount = [natural(row[k], 2**256, k) for k in ("balance", "grant", "amount")]
        delegated = row.get("entry", "transfer_from") == "transfer_from"
        status = None
        if delegated and amount > grant:
            status = b"ERC20: insufficient allowance"
        elif amount > payer:
            status = b"ERC20: insufficient balance"
        same(row["panic"], status is not None, "wrong payment status")
        expected = int.from_bytes(status, "big") if status else 1
        same(row["words"], [str(expected)], "wrong amount or denial priority")
    n = 2**128
    same([[r[k] for k in ("balance", "grant", "amount")] for r in report["outside_progress_domain"]],
         [[str(p), str(g), str(n)] for p, g in [(n, n), (n, n-1), (n-1, n)]], "missing wide control")


def prove(args, lean, env, work):
    """Call after build_abi and audit(build(...)) from test_metered_oz_spend in a private directory."""
    names = actors(args)
    pair, pins = frozen(args.source, args.casm)
    oracle = args.oracle.resolve(strict=True)
    compiler = sha256_file(oracle)
    with tempfile.TemporaryDirectory(dir=work) as directory:
        job = Path(directory)
        _, dispatch, projection = bind(oracle, job, pair, pins, None, False)
        same(projection, PROJECTION, "changed class projection")
        plan = job / "plan.json"
        doc = decode(plan.read_bytes())
        plan.write_bytes(canonical(dict(doc, **names, send=dispatch["transfer"], spend=dispatch["transfer_from"])))
        identity = sha256_file(plan)
        for name in SUPPORT + APPROVAL:
            lean_run([lean, *FLAGS, "-o", work / (name + ".olean"), name + ".lean"], env, TOOLS)
        proof = build_modules(lean, env, work, MODULES, "MeteredOZ.Pay.", AUDITS)
        sealed = dict(env, HC_OZ_PAY_PLAN=str(plan))
        report = decode(lean_run([lean, *FLAGS, TOOLS / "MeteredOZPayCheck.lean"], sealed, work))
        check_report(report, names)
        same(identity, sha256_file(plan), "execution plan changed")
        same(compiler, sha256_file(oracle), "changed compiler oracle")
        require(frozen(args.source, args.casm)[0] == pair, "changed original class")
    return dict(format=FORMAT, status="checked", axioms=proof, class_sha256=digest(pair[0]),
                casm_sha256=digest(pair[1]), projection_sha256=projection, oracle_sha256=compiler,
                vm_source_sha256=VM_PIN, spend_driver_sha256=driver_sha256(), plan=report,
                approval_driver_sha256=approval_sha256(), payment_driver_sha256=payment_sha256(),
                theorem="MeteredOZ.Pay.payable_iff", profile="cairoTesting222",
                scope="Conditional on certified paths and a valid world at the indicated deployment. "
                      "Budget 1000000, step limit >=1024, u128 starting balances and amount, delegated "
                      "grant u128 or u256 maximum. Every refusal has a checked witness and forces rollback. "
                      "All successes agree on the state. No uniqueness of gas or every panic reason. "
                      "Wider examples are individual executions only.")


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
        with tempfile.TemporaryDirectory(prefix="hc-oz-pay-") as directory:
            work = Path(directory).resolve()
            lean, env = prepare(args.vm_root.resolve(), work, ROOTS, VM_PIN)
            build_abi(lean, env, work)
            audit(build(lean, env, work))
            result = prove(args, lean, env, work)
    except (ValueError, TypeError, IndexError, KeyError, OSError, subprocess.SubprocessError) as error:
        print("[OZ payment] " + " ".join(str(error).split()), file=sys.stderr)
        return 1
    print(json.dumps(result, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
