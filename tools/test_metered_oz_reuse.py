"""Audit metered ERC20 replay proofs and check a history on the pinned class."""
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
from _common import sha256_file  # noqa: E402
from check_class_binding import canonical, decode, digest, require, same  # noqa: E402
from check_contract_vm import ROOTS, VM_PIN, build_abi, prepare  # noqa: E402
from test_metered_oz import bind, frozen  # noqa: E402
from test_metered_oz_spend import PROJECTION, audit, build, driver_sha256  # noqa: E402
from test_metered_payment import AXIOMS, FLAGS, lean_run  # noqa: E402

MODULES = ("MeteredOZReuse", "MeteredOZReusePayment", "MeteredOZReuseHistory")
AUDITS = ("replay_iff", "same_execution", "frame_iff", "balance_reads", "delegated_reads",
          "same_success", "success_iff", "approval_anywhere", "conserved",
          "overlay", "committed_cells", "one_iff", "history_iff")
FORMAT = "hc-metered-oz-reuse/v1"


def build_modules(lean, env, work, modules, prefix, expected):
    audited = {}
    for name in modules:
        output = lean_run([lean, *FLAGS, "-o", work / (name + ".olean"), name + ".lean"], env, TOOLS)
        for title, raw in re.findall(r"'([\w.]+)' depends on axioms:\s*\[([^\]]*)\]", output.decode()):
            if title.startswith(prefix):
                uses = {a.strip() for a in raw.split(",") if a.strip()}
                require(uses <= AXIOMS and title not in audited, "unexpected assumptions or duplicate " + title)
                audited[title] = sorted(uses)
    same(sorted(audited), sorted(prefix + name for name in expected), "missing proof audit")
    return audited


def cases(dispatch):
    def call(name, caller, *words):
        return dict(dispatch[name], caller=caller, address=77, gas=1000000,
                    controls=False, calldata=list(map(str, words)))

    def pay(n):
        return call("transfer_from", 33, 11, 22, n, 0)

    def approve(n):
        return call("approve", 11, 33, n, 0)

    return [approve(6), pay(4), pay(4), call("transfer", 11, 22, 1, 0), approve(99), pay(42), pay(5)]


def prove(args, lean, env, work):
    """Use after build_abi and the audited spending modules in the same private directory."""
    pair, pins = frozen(args.source, args.casm)
    oracle = args.oracle.resolve(strict=True)
    compiler = sha256_file(oracle)
    with tempfile.TemporaryDirectory(dir=work) as directory:
        job = Path(directory)
        _, dispatch, projection = bind(oracle, job, pair, pins, None, False)
        same(projection, PROJECTION, "changed class projection")
        plan = job / "plan.json"
        doc = decode(plan.read_bytes())
        plan.write_bytes(canonical(dict(doc, examples=cases(dispatch))))
        identity = sha256_file(plan)
        proof = build_modules(lean, env, work, MODULES, "MeteredOZ.Reuse.", AUDITS)
        sealed = dict(env, HC_OZ_REUSE_PLAN=str(plan))
        report = decode(lean_run([lean, *FLAGS, TOOLS / "MeteredOZReuseCheck.lean"], sealed, work))
        keys = [str(int(pins["layout"][name]) + i) for name in ("balance_11", "balance_22") for i in (0, 1)]
        same(report, dict(accepted=True, calls=7, needed=keys, committed_events=7), "wrong storage footprint")
        same(identity, sha256_file(plan), "execution plan changed")
        same(compiler, sha256_file(oracle), "changed compiler oracle")
        require(frozen(args.source, args.casm)[0] == pair, "changed original class")
    return dict(format=FORMAT, status="checked", axioms=proof, class_sha256=digest(pair[0]),
                casm_sha256=digest(pair[1]), projection_sha256=projection, oracle_sha256=compiler,
                vm_source_sha256=VM_PIN, spend_driver_sha256=driver_sha256(), example=report,
                scope="Reuse of fixed accepted private witnesses on valid replacement worlds. "
                      "Storage and event logs are recomputed. No universal liveness claim.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--class", type=Path, dest="source", required=True)
    for key in ("casm", "oracle", "vm-root"):
        parser.add_argument("--" + key, type=Path, required=True)
    args = parser.parse_args()
    os.environ["LEAN_NUM_THREADS"] = "1"
    try:
        frozen(args.source, args.casm)
        with tempfile.TemporaryDirectory(prefix="hc-oz-reuse-") as directory:
            work = Path(directory).resolve()
            lean, env = prepare(args.vm_root.resolve(), work, ROOTS, VM_PIN)
            build_abi(lean, env, work)
            audit(build(lean, env, work))
            result = prove(args, lean, env, work)
    except (ValueError, TypeError, IndexError, KeyError, OSError, subprocess.SubprocessError) as error:
        print("[OZ reuse] " + " ".join(str(error).split()), file=sys.stderr)
        return 1
    print(json.dumps(result, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
