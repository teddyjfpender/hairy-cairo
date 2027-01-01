"""Reproduce the selected-class comparison from the standalone CLOB Git history."""

import hashlib
import io
import json
import os
import subprocess
import sys
import tempfile
import zipfile
from pathlib import Path

OLD = "a4600c47bece7d35e291d1041d45b802ace5ae44"
NEW = "d1e33f9aa626b30017e31fb0e4053d15014c24d6"
CASES = ["book", "trade", "levels", "fifo", "rollback", "mixed"]


def replay(repo, work):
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
    for case in CASES:
        name = f"scenarios/{case}.json"
        raw = blob(NEW, name)
        if raw != blob(OLD, name):
            raise ValueError(f"scenario changed at {name}")
        path = work / f"{case}.json"
        path.write_bytes(raw)
        cmd.extend(["--scenario", path])
    run = subprocess.run([*cmd, "--storage-model"], stdout=subprocess.PIPE, check=False)
    report = json.loads(run.stdout)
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
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(replay(Path(sys.argv[1]), Path(tmp)), indent=2))
