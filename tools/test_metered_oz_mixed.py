"""Prove mixed ERC20 histories and check reapproval on the original OpenZeppelin testing image."""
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
from test_metered_oz_wide import MODULES as WIDE, DENIALS, wide_sha256  # noqa: E402
from test_metered_payment import FLAGS, lean_run  # noqa: E402

FORMAT = "hc-metered-oz-mixed/v1"
PREFIX = "MeteredOZ.Mixed."
MODULES = ("MeteredOZMixed", "MeteredOZMixedProgress", "MeteredOZMixedPrefix")
CLIENT = "MeteredOZMixedCheck"
AUDITS = ("replacement", "debit", "step", "authorized", "conserved", "history",
          "static", "denied", "single", "progress", "at_debit", "covered", "exhausted")
CONTROLS = ["wrong_caller", "changed_budget", "tentative_grant", "stale_debit", "false_success",
            "reordered_cut", "impossible_fold", "missing_status", "under_budget", "over_budget"]
LIMB = 2**128
UNLIMITED = 2**256 - 1
PAYMENT = 1_000_000
APPROVAL_THRESHOLD = 76_440
SCHEDULE = (
    ("approve", 15, APPROVAL_THRESHOLD), ("transfer_from", 10, PAYMENT),
    ("approve", 1, APPROVAL_THRESHOLD - 1), ("transfer_from", 5, PAYMENT),
    ("approve", 1, APPROVAL_THRESHOLD), ("transfer_from", 2, PAYMENT),
    ("approve", UNLIMITED, 2**63), ("transfer_from", 2, PAYMENT),
    ("transfer", 1, PAYMENT), ("approve", LIMB - 1, APPROVAL_THRESHOLD),
    ("transfer_from", 1, PAYMENT), ("approve", LIMB + 1, APPROVAL_THRESHOLD),
    ("transfer_from", LIMB, PAYMENT), ("approve", 0, 75_440),
    ("transfer_from", 1, PAYMENT), ("transfer_from", 1, PAYMENT),
    ("transfer_from", 0, PAYMENT),
)


def mixed_sha256():
    """Hash only the additional proof modules, consumer and driver."""
    paths = [TOOLS / (name + ".lean") for name in MODULES + (CLIENT,)]
    paths.append(Path(__file__).resolve())
    return digest("".join(f"{sha256_file(path)}  tools/{path.name}\n" for path in sorted(paths)).encode())


def check_edges(rows):
    """Replay the example in ordinary integers without reading a proposed grant or outcome."""
    payer, recipient, grant, events = 2 * LIMB + 100, LIMB - 1, 7, 1
    same(len(rows), len(SCHEDULE), "wrong schedule length")
    checked = []
    for i, (row, (method, amount, budget)) in enumerate(zip(rows, SCHEDULE, strict=True)):
        label = f"call {i} {method}"
        message = None
        status = "success"
        if method == "approve":
            writes, emits = 2, 1
            if budget < APPROVAL_THRESHOLD:
                status, message = "approval_event_out_of_gas", b"Syscall out of gas"
            else:
                grant = amount
        elif method == "transfer_from" and grant < amount:
            status = "insufficient_allowance"
            message = DENIALS[status]
            writes, emits = 0, 0
        else:
            require(amount <= payer and recipient + amount <= UNLIMITED, label + " invalid test funds")
            charge = method == "transfer_from" and grant != UNLIMITED
            writes, emits = 4 + 2 * charge, 1 + charge
            payer -= amount
            recipient += amount
            if charge:
                grant -= amount
        if message is None:
            events += emits
        word = 1 if message is None else int.from_bytes(message, "big")
        require(type(row["steps"]) is int and 0 < row["steps"] <= 1024, label + " invalid steps")
        natural(row["remaining"], budget + 1, label + " remaining gas")
        same(row, dict(method=method, amount=str(amount), budget=str(budget), committed=message is None,
                       attempted_writes=writes, attempted_events=emits, words=[str(word)],
                       events_after=events, balance_after=str(payer), recipient_after=str(recipient),
                       grant_after=str(grant), steps=row["steps"], remaining=row["remaining"]), label)
        checked.append(dict(row, status=status))
    return checked


def check_plan(plan, names):
    """Validate the actor bindings and combined certificate before returning any rows."""
    for name, value in names.items():
        same(plan[name], str(value), "changed " + name)
    same(plan["certified"], True, "unsupported joint plan")
    same(plan["branch_count"], 122, "missing full-width path")
    slots = [natural(x, 2**251 - 1, "storage key") for x in plan["slots"]]
    require(len(slots) == 3 and len({k + i for k in slots for i in (0, 1)}) == 6, "overlapping storage")
    same(plan["controls"], CONTROLS, "missing negative control")
    same(plan["approval_min"], 75440, "approval floor")
    same(plan["approval_max"], str(2**63), "approval ceiling")
    same(plan["approval_threshold"], APPROVAL_THRESHOLD, "approval threshold")
    same(plan["payment_budget"], PAYMENT, "payment funding")
    same(plan["minimum_step_limit"], 1024, "fixed step limit")
    initial = dict(balance=str(2 * LIMB + 100), recipient_balance=str(LIMB - 1), grant="7", events=1)
    return dict(plan, initial=initial, edges=check_edges(plan["edges"]))


def prove_ready(args, lean, env, work):
    """Reuse a private, freshly audited test_metered_oz_wide.prove directory."""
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
        path.write_bytes(canonical(dict(doc, **names, send=dispatch["transfer"], spend=dispatch["transfer_from"],
                                        approval=dispatch["approve"])))
        identity = sha256_file(path)
        proof = build_modules(lean, env, work, MODULES, PREFIX, AUDITS)
        sealed = dict(env, HC_OZ_WIDE_PLAN=str(path))
        # This one invocation checks both symbolic plans, constructs a history
        # and runs the ordinary host again on every call in that history.
        result = subprocess.run([lean, *FLAGS, TOOLS / (CLIENT + ".lean")], env=sealed, cwd=work,
                                capture_output=True, timeout=900)
        require(result.returncode == 0, (result.stdout + result.stderr)[-1500:].decode(errors="replace"))
        plan = check_plan(decode(result.stdout), names)
        same(identity, sha256_file(path), "changed plan")
        same(compiler, sha256_file(oracle), "changed compiler oracle")
        require(frozen(args.source, args.casm)[0] == pair, "changed original class")
    return dict(format=FORMAT, status="checked", axioms=proof, class_sha256=digest(pair[0]),
                casm_sha256=digest(pair[1]), projection_sha256=projection, oracle_sha256=compiler,
                vm_source_sha256=VM_PIN, spend_driver_sha256=driver_sha256(), plan=plan,
                approval_driver_sha256=approval_sha256(), payment_driver_sha256=payment_sha256(),
                wide_driver_sha256=wide_sha256(), mixed_driver_sha256=mixed_sha256(),
                theorem=PREFIX + "history", progress=PREFIX + "progress", profile="cairoTesting222",
                scope="Fixed token and actors, three separated u256 pairs in a valid sparse world, "
                      "supplied callers, step limit exactly 1024. Every accepted mixed history follows "
                      "the public fold for its own statuses and rolls back every panic. For the joint "
                      "certificate and supported budgets there exists a checked history matching the "
                      "forecast. No uniqueness of statuses, traces, gas or panic reasons. No account "
                      "authentication, deployment identity or general compilation claim.")


def prove(args, lean, env, work):
    """Use after build_abi and test_metered_oz_spend.audit(build(...)) in a private directory."""
    actors(args)
    frozen(args.source, args.casm)
    for name in SUPPORT + APPROVAL + PAY + WIDE:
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
        with tempfile.TemporaryDirectory(prefix="hc-oz-mixed-") as directory:
            work = Path(directory).resolve()
            lean, env = prepare(args.vm_root.resolve(), work, ROOTS, VM_PIN)
            build_abi(lean, env, work)
            audit(build(lean, env, work))
            result = prove(args, lean, env, work)
    except (ValueError, TypeError, IndexError, KeyError, OSError, subprocess.SubprocessError) as error:
        print("[OZ mixed] " + " ".join(str(error).split()), file=sys.stderr)
        return 1
    print(json.dumps(result, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
