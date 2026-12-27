#!/usr/bin/env python3
"""No command replaces a file that it reads, or a source file of anybody, with the file of --report or --markdown.

A command empties the file of its report before the work starts. So one wrong path is enough to lose the last copy
of a program. The commands come from `hc --help`, and one without a case here is a failure. The inputs are no real
programs: the paths are checked before any of them is read.

Example: python3 tools/test_reports.py HC
"""

from __future__ import annotations

import argparse
import re
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import ERROR  # noqa: E402

TEXT = b"the last copy\n"
# Nobody's report ever replaces one of these.
SOURCES = ["other/module.cairo", "other/Scarb.toml", "other/Scarb.lock", "other/cairo_project.toml", "other/Proof.lean"]
OLD, NEW = "old/a.contract_class.json", "new/a.contract_class.json"
TRACE = "package/snfoundry_trace/test.json"
# What Scarb built. A command that takes the classes from elsewhere does not read them, and keeps them.
BUILT = [f"package/target/{name}" for name in ("release/a.contract_class.json", "release/a.compiled_contract_class.json",
                                               "dev/a.contract_class.json", "release/a.starknet_artifacts.json", "CACHEDIR.TAG")]
# The arguments of each command, and the files that it reads.
CASES = {
    "run": [(["one.cairo"], ["one.cairo"]), (["kept"], ["kept/sierra.json", "kept/casm.json", "kept/report.json"])],
    "certify": [(["one.cairo"], ["one.cairo"]), ([OLD, "--casm", "a.json"], [OLD, "a.json"])],
    "same": [([OLD, NEW, "--expect", "list.txt"], [OLD, NEW, "list.txt"]), (["old", "new"], [OLD, NEW])],
    "diff": [([OLD, NEW], [OLD, NEW]), (["old", "new"], [OLD, NEW])],
    "facts": [([OLD], [OLD]), (["old"], [OLD])],
    "panics": [([OLD], [OLD]), (["old"], [OLD])],
    "upgrade-check": [(["package", "package", "--accept", "list.txt"], ["list.txt", *BUILT])],
    "review": [([OLD, NEW, "--gas", "base.json", "a.json", "--accept", "list.txt"], [OLD, NEW, "base.json", "a.json", "list.txt"]),
               (["package", "package", "--classes", "old", "new", "--gas", "base.json", "package"], [OLD, NEW, TRACE, *BUILT])],
    "gas": [(["package"], [TRACE]), (["diff", "base.json", "package"], ["base.json", TRACE]),
            (["diff", "package", "--replace", f"A={NEW}"], [NEW])],
    "advise": [(["package"], [TRACE])],
    "bound": [([NEW, "--compare", OLD], [OLD, NEW])],
    "op": [(["my.sierra-ops", "--on", "a.json", "--lean", "spec", "--proofs", "proofs"], ["my.sierra-ops", "a.json", "proofs/add.txt"])],
    "rule": [(["my.rules", "--on", "a.json", "--lean", "spec", "--proof", "proof.txt"], ["my.rules", "a.json", "proof.txt"])],
    "optimize": [([OLD, "--contract", "--pattern", "my.rules", "--entry-costs", "a.json", "-o", "fresh"], [OLD, "my.rules", "a.json"]),
                 (["a.json", "--sierra", "--preserve-gas", "--ir", "b.json", "--costs", "c.json", "-o", "fresh"], ["a.json", "b.json", "c.json"])],
    "verify": [(["bundle", "--against", OLD, "--contract", "--class", NEW], [OLD, NEW, "bundle/manifest.json", "bundle/casm.json"])],
}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("hc", type=lambda p: str(Path(p).resolve(strict=True)))
    hc, failures, count = parser.parse_args().hc, [], 0

    def call(*args: str, cwd: str | Path = ".") -> subprocess.CompletedProcess[str]:
        return subprocess.run([hc, *args], cwd=cwd, capture_output=True, text=True, timeout=300, check=False)

    listed = re.findall(r"^  ([a-z-]+) +[A-Z]", call("--help").stdout, re.M)
    writers = {name: call(name, "--help").stdout for name in listed}
    writers = {name: text for name, text in writers.items() if "--report " in text}
    if set(writers) != set(CASES):
        failures.append(f"the commands with --report have changed: {sorted(set(writers) ^ set(CASES))}")
    with tempfile.TemporaryDirectory(prefix="hc-reports-") as folder:
        root = Path(folder).resolve()
        files = {*SOURCES, "package/Scarb.toml", "package/src/lib.cairo"}
        files |= {name for cases in CASES.values() for _, read in cases for name in read}
        for name in files:
            (root / name).parent.mkdir(parents=True, exist_ok=True)
            (root / name).write_bytes(TEXT)
        (root / "spec").mkdir()
        for command in sorted(set(writers) & set(CASES)):
            for args, read in CASES[command]:
                for option in ("--report", "--markdown"):
                    if f"{option} " not in writers[command]:
                        continue
                    for name in [*read, *SOURCES]:
                        done = call(command, *args, option, name, cwd=root)
                        said, count = done.stdout + done.stderr, count + 1
                        lost = [file for file in files if (root / file).read_bytes() != TEXT]
                        if done.returncode != ERROR or lost or not re.search(r"would replace a |overlapping input or output|cannot be a file in the bundle", said):
                            failures.append(f"hc {command} {' '.join(args)} {option} {name}: exit {done.returncode}, lost {lost}: {said[:300]}")
                        for file in lost:
                            (root / file).write_bytes(TEXT)
        # -o of `hc op` writes a file NAME.lean for each operation, as the proofs by hand are named.
        mine = root / "proofs/my_op.lean"
        mine.write_bytes(TEXT)
        done = call("op", "my.sierra-ops", "--lean", "spec", "--proofs", "proofs", "-o", "spec/../proofs", cwd=root)
        if done.returncode != ERROR or mine.read_bytes() != TEXT or "write over your proofs" not in done.stderr:
            failures.append(f"hc op -o over its proofs: exit {done.returncode}: {done.stdout + done.stderr}")
    if failures:
        raise SystemExit("FAIL\n" + "\n".join(failures))
    print(f"reports: ok ({count} paths of {len(writers)} commands, and no file was lost)")


if __name__ == "__main__":
    main()
