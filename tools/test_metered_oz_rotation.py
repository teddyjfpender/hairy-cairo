"""Check ownership transfer on the metered ERC20Upgradeable release pair.

Use the same compiler projection, class pins and prepared VM as the getter
client. The direct command builds its own private Lean modules.
"""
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
from _common import UPSTREAM_VERSION, sha256_file  # noqa: E402
from check_class_binding import Rejected, decode, require, same  # noqa: E402
from check_contract_vm import ROOTS, VM_PIN, build_abi, prepare  # noqa: E402
from test_metered_oz import bind, build_proofs, frozen  # noqa: E402
from test_metered_payment import AXIOMS, FLAGS, lean_run  # noqa: E402

FORMAT = "hc-metered-oz-rotation/v1"
NAME = "transfer_ownership"
DRIVER = TOOLS / "MeteredOZRotationCheck.lean"
MODULES = tuple("MeteredOZRotation" + suffix for suffix in (
    "Flow", "Packets", "", "Tape", "CPU", "Memory", "Receipt", "Range", "IO",
    "Visits", "Journal", "Frame", "Progress"))
LAWS = ("rotation_all", "isolation", "preserves_supply", "revoked", "rotation_progress")
AUDITED = {"MeteredOZ.Rotation." + name for name in LAWS + (
    "enforced", "permission", "readPacket", "writePacket", "publication", "rowCount")}
AUDITED.update("MeteredOZ.Rotation.Track." + name for name in (
    "cpu_sound", "install", "bound", "closed", "stop_eq", "top", "shape_ok", "rangePort",
    "program", "input", "output", "header", "ports", "seen", "paid", "visits_ok",
    "admission_ok", "boundary_ok", "complete"))


def audit(text):
    pattern = r"'(MeteredOZ\.Rotation\.[\w.]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
    proofs = {}
    for name, raw in re.findall(pattern, text):
        require(name not in proofs, "duplicate proof audit")
        used = {item.strip() for item in raw.split(",")} if raw else set()
        require(used <= AXIOMS, "unexpected assumptions for " + name)
        proofs[name] = sorted(used)
    same(sorted(proofs), sorted(AUDITED), "incomplete rotation proof audit")
    return proofs


def build(lean, env, work):
    logs = []
    for module in MODULES:
        command = [lean, *FLAGS, "-o", work / (module + ".olean"), module + ".lean"]
        logs.append(lean_run(command, env, TOOLS).decode())
    text = "\n".join(logs)
    checked = audit(text)
    for damaged in (text.replace(".revoked'", ".absent'"), text.replace("propext", "unreviewed")):
        try:
            audit(damaged)
        except Rejected:
            continue
        raise Rejected("accepted a damaged rotation proof audit")
    return checked


def prove(args, lean, env, work):
    """After prepare, build_abi and test_metered_oz.build_proofs in this private work directory."""
    pair, pins = frozen(args.source, args.casm)
    oracle = args.oracle.resolve(strict=True)
    identity = sha256_file(oracle)
    work = work.resolve()
    with tempfile.TemporaryDirectory(dir=work) as folder:
        job, dispatch, projection = bind(oracle, Path(folder), pair, pins, None, True)
        projected = job.read_bytes()
        audited = build(lean, env, work)
        result = decode(lean_run([lean, *FLAGS, "--run", DRIVER, job], env, work))
        require(job.read_bytes() == projected, "compiler projection changed")
        require(frozen(args.source, args.casm)[0] == pair, "artifact changed during check")
        same(sha256_file(oracle), identity, "compiler oracle changed during check")
    expected = dict(status="checked", entry=NAME, offset=dispatch[NAME]["offset"],
                    selector=dispatch[NAME]["selector"], rejected_frames=9,
                    owner_key=pins["layout"]["Ownable_owner"],
                    pending_key=pins["layout"]["Ownable_pending_owner"],
                    topic=pins["layout"]["OwnershipTransferred"])
    same({k: result[k] for k in expected}, expected, "unexpected ABI, layout or control result")
    observed = [[row[k] for k in ("owner", "pending", "events", "steps", "remaining", "panic")]
                for row in result["examples"]]
    same(observed, [[33, 65, 2, 155, 999, True], [44, 0, 3, 156, 10, False],
                    [44, 0, 3, 76, 15710, True], [55, 0, 4, 156, 10, False]], "wrong lifecycle")
    return {
        "format": FORMAT, "status": "proved_for_metered_transfer_ownership",
        "class_sha256": pins["source"], "casm_sha256": pins["compiled"], "oracle_sha256": identity,
        "vm_source_sha256": VM_PIN, "projection_sha256": projection, "cairo": UPSTREAM_VERSION,
        "profile": "cairoTesting222", "witness_checks": result, "axioms": audited,
        "theorems": ["MeteredOZ.Rotation." + name for name in LAWS],
        "scope": "One-argument transfer_ownership. Every accepted success checks the live owner, "
                 "clears pending, updates owner and appends one event. Panic restores the full old world.",
        "construction": "Specialized public replacement, valid state and addresses, each route's "
                        "budget and step bounds as in MeteredOZRotation.md. No universal gas uniqueness.",
        "assumptions": ["Pinned class pair and VM, compiler oracle, projection reader and Lean",
                        "Safety uses MeteredABI.accepts for the exact selected entry",
                        "The generated examples use public storage fixtures, without deployment evidence"],
        "compiler_correctness_proved": False, "whole_class_proved": False, "deployment_covered": False,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--class", type=Path, dest="source", required=True)
    for flag in ("casm", "vm-root", "oracle"):
        parser.add_argument("--" + flag, type=Path, required=True)
    args = parser.parse_args()
    try:
        frozen(args.source, args.casm)
        os.environ["LEAN_NUM_THREADS"] = "1"
        with tempfile.TemporaryDirectory(prefix="hc-oz-rotation-") as directory:
            work = Path(directory).resolve()
            lean, env = prepare(args.vm_root.resolve(), work, ROOTS, VM_PIN)
            build_abi(lean, env, work)
            build_proofs(lean, env, work, False)
            report = prove(args, lean, env, work)
    except (ValueError, KeyError, IndexError, TypeError, OSError, subprocess.SubprocessError) as error:
        print(json.dumps(dict(format=FORMAT, status="refused", reason=" ".join(str(error).split()))))
        return 1
    print(json.dumps(report, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
