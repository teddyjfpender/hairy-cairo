"""Reproduce the selected-class comparison from the standalone CLOB Git history."""

import argparse
import hashlib
import io
import json
import os
import subprocess
import tempfile
import zipfile
from pathlib import Path

OLD = "a4600c47bece7d35e291d1041d45b802ace5ae44"
NEW = "d1e33f9aa626b30017e31fb0e4053d15014c24d6"
CASES = ["book", "trade", "levels", "fifo", "rollback", "mixed"]


def replay(repo, work, fifo_revert=False):
    def blob(commit, name):
        return subprocess.check_output(
            ["git", "-C", repo, "show", f"{commit}:bench/{name}"]
        )

    cmd = [os.environ.get("HC", "hc"), "campaign", "compare"]
    for rev in (OLD, NEW):
        with zipfile.ZipFile(io.BytesIO(blob(rev, "classes.zip"))) as archive:
            raw = archive.read("selected.contract_class.json")
        ref = json.loads(blob(rev, "reference.json"))
        if hashlib.sha256(raw).hexdigest() != ref["sha256"]["selected"]:
            raise ValueError(f"unexpected class at {rev}")
        path = work / f"{rev}.json"
        path.write_bytes(raw)
        cmd.append(path)
    for case in ["fifo"] if fifo_revert else CASES:
        name = f"scenarios/{case}.json"
        raw = blob(NEW, name)
        if raw != blob(OLD, name):
            raise ValueError(f"scenario changed at {name}")
        if fifo_revert:
            scenario = json.loads(raw)
            scenario["calls"] = scenario["calls"][:82]
            call = scenario["calls"][-1]
            if call["name"] != "claim":
                raise ValueError("unexpected FIFO call order")
            call.update(
                gas=1984243,
                status="panic",
                expect=[str(int.from_bytes(b"Out of gas", "big"))],
            )
            raw = json.dumps(scenario).encode()
        path = work / f"{case}.json"
        path.write_bytes(raw)
        cmd.extend(["--scenario", path])
    run = subprocess.run([*cmd, "--storage-model"], stdout=subprocess.PIPE, check=False)
    report = json.loads(run.stdout)
    if fifo_revert:
        failures = report["behavior_failures"]
        if (
            run.returncode != 1
            or len(failures) != 1
            or failures[0]["call"] != 81
            or str(int.from_bytes(b"Syscall out of gas", "big"))
            not in failures[0]["reason"]
        ):
            raise ValueError("expected the changed panic payload on FIFO claim")
        return report
    if (
        run.returncode != 1
        or report["passed"]
        or not report["effects_and_results_match"]
        or report["non_regressing"]
    ):
        raise ValueError("expected a per-call gas regression only")
    # Retain the distribution without repeating identical deltas for every call.
    increases = report.pop("gas_regressions")
    report["gas_increases"] = sorted({(x["entry"], x["delta"]) for x in increases})
    return {NEW: {"compared_to": OLD, "scenarios": CASES, **report}}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repo", type=Path)
    parser.add_argument(
        "--fifo-revert",
        action="store_true",
        help="reproduce the tight-budget claim panic",
    )
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(replay(args.repo, Path(tmp), args.fifo_revert), indent=2))
