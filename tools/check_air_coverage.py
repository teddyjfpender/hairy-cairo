#!/usr/bin/env python3
"""Count the Cairo 2.22.0 corpus programs whose code `Air.Layout.check` accepts.

For these programs `Air.Layout.covers` applies: every run that the model of the AIR allows is a run of
`Casm.Step`. The class of each program is pinned, so a change of the check or of the corpus is visible.
This is a measurement about code. It is no end-to-end claim about any of these programs, and no release
gate reads it.
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_open_add import require, run  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
CLASSES = {
    "covered": "no premise beyond the placement and the trace length",
    "high frame": "the same, but `fp` must be higher than `Placement.Legal` ensures",
    "tail": "also needs the return word behind the code (starknet_os.program_tail)",
    "extended": "Blake2s or packed instructions: also needs `Fits`, a bound on the trace length",
    "extended and tail": "needs `Fits` and the return word",
    "pointer": "needs `Deep`: a pointer from memory is used at a negative offset",
    "pointer and tail": "needs both",
    "refused": "a jump target is read from memory",
}
# Every program that is not listed is in the class "covered".
EXPECTED = {name: kind for kind, names in {
    "high frame": "u256_muldiv",
    "tail": "bitwise_u256 boxes_spans gas_with_builtins hash_mix keccak_u256 "
            "merkle_claim pedersen_hash poseidon_hash shifts_pow2 sn_secp256k1 sn_secp256r1 u256_checked_math",
    "extended": "qm31_ops",
    "extended and tail": "blake_blocks blake_guarantees",
    "pointer": "dict_entries dict_entry dict_felt erc20_transfer",
    "pointer and tail": "account_multisig erc20_allowance tx_nonce_hash",
    "refused": "boxed_enum_gas",
}.items() for name in names.split()}
# Bit 50 and bit 51: two sources for the second operand. No word with both is an instruction.
MALFORMED = 3 << 50


def classify(size, result):
    """The first class whose premises suffice. `low` is compared for a function without arguments."""
    for name, extra in (("code", ""), ("tail", "tail")):
        verdict = result[name]
        if not verdict["accepted"]:
            continue
        if not verdict["plain"]:
            require(not verdict["deep"] and verdict["low"] <= size + 2, "unexpected class")
            return "extended and tail" if extra else "extended"
        if verdict["deep"]:
            return "pointer and tail" if extra else "pointer"
        if verdict["low"] > size + 2:
            require(not extra, "unexpected class")
            return "high frame"
        return extra or "covered"
    return "refused"


def measure(oracle, corpus):
    programs = sorted(p.parent for p in corpus.glob("*/program.casm.json"))
    require(programs, f"no programs in {corpus}")
    jobs = []
    with tempfile.TemporaryDirectory(prefix="hc-air-") as tmp:
        cert = Path(tmp) / "cert.json"
        for program in programs:
            run(oracle, "cert", program / "program.sierra.json", "--claims", "registry", "-o", cert)
            functions = json.loads(cert.read_bytes())["functions"]
            words = json.loads((program / "program.casm.json").read_bytes())["bytecode"]
            jobs.append({"words": [str(int(w)) for w in words],
                         "entries": [f["entry_pc"] for f in functions
                                     if f.get("entry_pc") is not None]})
        # A control: the first program with a malformed word at its first entry point.
        first = jobs[0]
        broken = list(first["words"])
        broken[first["entries"][0]] = str(MALFORMED)
        jobs.append({**first, "words": broken})
        path = Path(tmp) / "programs.json"
        path.write_text(json.dumps(jobs))
        results = json.loads(run("lake", "env", "lean", "--run",
                                 str(ROOT / "tools/check_air_coverage.lean"), str(path),
                                 cwd=ROOT / "checker", timeout=1800))
    require(len(results) == len(programs) + 1, "missing results")
    require(classify(len(broken), results.pop()) == "refused", "a malformed word was accepted")
    jobs.pop()
    return {p.name: (classify(len(j["words"]), r), r) for p, j, r in zip(programs, jobs, results)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("oracle", type=Path)
    parser.add_argument("corpus", type=Path)
    parser.add_argument("--report", type=Path, help="write the raw results")
    args = parser.parse_args()
    measured = measure(args.oracle.resolve(), args.corpus.resolve())
    if args.report:
        args.report.write_text(json.dumps(measured, indent=1))
    found = {name: kind for name, (kind, _) in measured.items()}
    for kind, meaning in CLASSES.items():
        members = [n for n, k in found.items() if k == kind]
        print(f"{len(members):4} {kind}: {meaning}")
        if kind != "covered":
            print("     " + ", ".join(members))
    wrong = {n: k for n, k in found.items() if k != EXPECTED.get(n, "covered")}
    require(not wrong and EXPECTED.keys() <= found.keys(), f"classes changed: {wrong}")
    print(f"{len(found)} programs classified")


if __name__ == "__main__":
    main()
