"""Audit constructive metered approval for one pair of actors and all u256 amounts."""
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
from test_metered_payment import FLAGS, lean_run  # noqa: E402

SUPPORT = tuple("MeteredPayment" + x for x in (
    "", "Values", "Calculation", "Step", "CPU", "Routes", "Template", "Memory", "Receipt", "Reply"))
MODULES = tuple("MeteredOZApproval" + x for x in (
    "Tape", "CPU", "Memory", "Receipt", "Ports", "IO", "Journal", "Frame", ""))
AUDITS = tuple("Plan." + x for x in (
    "key_eq", "row_count", "store_eq", "cpu_sound", "install", "bound", "closed", "stop_eq",
    "height", "shape_ok", "range_ok", "pedersen_stop", "pedersen_ok", "ports", "program",
    "input", "output", "header", "seen", "visits_ok", "admission_ok", "boundary_ok", "complete"
)) + ("static", "progress", "funded_outcomes", "event_failure")
FORMAT = "hc-metered-oz-approval/v1"


def approval_sha256():
    """Additional proof and driver sources, on top of the spending layer."""
    paths = [TOOLS / (name + ".lean") for name in SUPPORT + MODULES + ("MeteredOZApprovalCheck",)]
    paths += [TOOLS / "test_metered_oz_reuse.py", Path(__file__).resolve()]
    return digest("".join(f"{sha256_file(path)}  tools/{path.name}\n" for path in sorted(paths)).encode())


def actors(args):
    result = {k: natural(getattr(args, k), 2**251, k) for k in ("payer", "spender")}
    require(all(result.values()), "approval progress requires nonzero actors")
    return result


def prove(args, lean, env, work):
    """Use after build_abi and audit(build(...)) from test_metered_oz_spend in a private directory."""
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
        plan.write_bytes(canonical(dict(doc, **names, approval=dispatch["approve"])))
        identity = sha256_file(plan)
        for name in SUPPORT:
            lean_run([lean, *FLAGS, "-o", work / (name + ".olean"), name + ".lean"], env, TOOLS)
        proof = build_modules(lean, env, work, MODULES, "MeteredOZ.Approval.", AUDITS)
        sealed = dict(env, HC_OZ_APPROVAL_PLAN=str(plan))
        report = decode(lean_run([lean, *FLAGS, TOOLS / "MeteredOZApprovalCheck.lean"], sealed, work))
        for name, value in names.items():
            same(report[name], str(value), "actor changed")
        same(report["certified"], True, "approval plan failed")
        same(report["approval_cases"], 5, "missing boundary control")
        same(identity, sha256_file(plan), "execution plan changed")
        same(compiler, sha256_file(oracle), "changed compiler oracle")
        require(frozen(args.source, args.casm)[0] == pair, "changed original class")
    return dict(format=FORMAT, status="checked", axioms=proof, class_sha256=digest(pair[0]),
                casm_sha256=digest(pair[1]), projection_sha256=projection, oracle_sha256=compiler,
                vm_source_sha256=VM_PIN, spend_driver_sha256=driver_sha256(), plan=report,
                approval_driver_sha256=approval_sha256(),
                theorem="MeteredOZ.Approval.progress", profile="cairoTesting222",
                scope="Constructive approval for the reported actors and class, every u256 amount, "
                      "valid sparse world, u251 token address, step limit >=158 and budget 75440..2^63. "
                      "Event failure below 76440. No uniqueness or other-entry progress claim.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--class", type=Path, dest="source", required=True)
    for key in ("casm", "oracle", "vm-root"):
        parser.add_argument("--" + key, type=Path, required=True)
    parser.add_argument("--payer", default="11", help="approval caller as a nonzero decimal u251")
    parser.add_argument("--spender", default="33", help="authorized party as a nonzero decimal u251")
    args = parser.parse_args()
    os.environ["LEAN_NUM_THREADS"] = "1"
    try:
        actors(args)
        frozen(args.source, args.casm)
        with tempfile.TemporaryDirectory(prefix="hc-oz-approval-") as directory:
            work = Path(directory).resolve()
            lean, env = prepare(args.vm_root.resolve(), work, ROOTS, VM_PIN)
            build_abi(lean, env, work)
            audit(build(lean, env, work))
            result = prove(args, lean, env, work)
    except (ValueError, TypeError, IndexError, KeyError, OSError, subprocess.SubprocessError) as error:
        print("[OZ approval] " + " ".join(str(error).split()), file=sys.stderr)
        return 1
    print(json.dumps(result, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
