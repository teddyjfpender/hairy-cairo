"""Replay the pinned Falcon-1024 record and the first-word squeeze variant on public cases."""

import argparse
import hashlib
import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path

BASE = "bf7fd8785a189164d638e7f7c11d261c9e864d56"
PATCH = "917415bb9408b8345ac6552a6c97be7d55dd5ea81848d2b56fef9d564a8bc6a5"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("baseline", type=Path)
    parser.add_argument("record", type=Path)
    parser.add_argument(
        "season", type=Path, help="trusted provably.fast research/falcon1024 checkout"
    )
    parser.add_argument("work", type=Path, help="new output directory")
    args = parser.parse_args()
    root = args.baseline.resolve()
    work = args.work.resolve()
    record = args.record.read_bytes()
    if hashlib.sha256(record).hexdigest() != PATCH:
        parser.error("record patch changed, review the new frontier before replaying")
    if (
        work.is_relative_to(root)
        or subprocess.check_output(
            ["git", "rev-parse", "HEAD"], cwd=root, text=True
        ).strip()
        != BASE
        or subprocess.check_output(["git", "status", "--porcelain"], cwd=root)
    ):
        parser.error("use a clean campaign baseline and an external output directory")
    sys.path.insert(0, str(args.season.resolve() / "evaluator"))
    from falcon1024_eval import falcon1024, score
    from falcon1024_eval.cairo_tests import Case

    def case(name, message, source, valid):
        pk, sig = [
            tuple(int(v, 0) for v in a.split(",") if v.strip())
            for a in re.findall(r"array!\[(.*?)\]", source, re.DOTALL)
        ]
        verdict = falcon1024.verify(message, list(pk), list(sig))
        if verdict.valid != valid:
            raise ValueError(name)
        # The evaluator's paired baseline asserts the message is nonzero.
        return Case(
            f"{name}_b{verdict.blocks}",
            message,
            pk,
            sig,
            None if valid and message else valid,
        )

    work.mkdir()
    tree = work / "candidate"
    subprocess.run(["git", "clone", "--quiet", "--local", root, tree], check=True)
    for delta in (
        record,
        Path(__file__).with_name("falcon1024_squeeze.patch").read_bytes(),
    ):
        subprocess.run(["git", "apply", "-"], input=delta, cwd=tree, check=True)
    subprocess.run(["git", "add", "-N", "crates"], cwd=tree, check=True)
    candidate = subprocess.check_output(
        ["git", "diff", "--no-ext-diff", "-U1"], cwd=tree
    )
    (work / "candidate.patch").write_bytes(candidate)
    src = root / "crates/falcon_1024"
    cases = [
        case(
            "fixture",
            int.from_bytes(b"BENCH_MSG", "big"),
            (src / "src/fixtures/shake.cairo").read_text(),
            True,
        )
    ]
    for name, source in re.findall(
        r"fn (\w+)\(\) \{(.*?)\n\}", (src / "tests/vectors.cairo").read_text(), re.DOTALL
    ):
        message = int(re.search(r"::verify\(\s*(0x[\da-f]+)", source)[1], 0)
        cases.append(case(name, message, source, "== true" in source))
    measured = [c for c in cases if c.expect is None]
    checks = [c for c in cases if c.expect is not None]
    if (len(measured), len(checks)) != (4, 12):
        raise ValueError("unexpected public case count")
    for label, patch in [("record", record), ("candidate", candidate)]:
        # git apply runs in the copied tree. Keep it outside the enclosing repository.
        with tempfile.TemporaryDirectory() as tmp:
            result = score.run(root, patch, measured, checks, Path(tmp), True)
        (work / f"{label}.json").write_text(json.dumps(result, indent=2) + "\n")
        if result["verdict"] != "ACCEPTED":
            raise RuntimeError(result["reason_code"])
        declare = result["declare"]
        if (
            declare["casm_bytecode_felts"] > 61440
            or declare["sierra_class_bytes"] > 3067084
        ):
            raise RuntimeError("exceeds 75% account budget")
        print(label, result["score_l2_gas"], result["l2_gas_by_blocks"], flush=True)


if __name__ == "__main__":
    main()
