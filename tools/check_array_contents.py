#!/usr/bin/env python3
"""Run the whole-run array analysis on the compiled corpus.

`checker/HairyCairoChecker/SierraCasm/ArrayContents.lean` proves what the arrays
of an accepted run hold, for each program its `verify` accepts. This test has
the pinned reference compiler write the certificate and gas metadata of each
corpus program and runs `check_array_contents.lean` on them. Every program must
be accepted. The array statements whose input list is unknown must be exactly
the reviewed ones below.

Usage: python3 -I tools/check_array_contents.py --oracle <hc-oracle> --corpus <directory>
"""

from __future__ import annotations

import argparse
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
RELEASE = "2.22.0"
# Arrays from a libfunc the analysis does not follow: system calls, execution
# info, the entries of a squashed dictionary and a nullable value.
UNKNOWN = {"dict_entries": 1, "forward_snapshots": 1, "sn_calls": 5, "sn_exec_info": 1}


def run(*command, cwd=ROOT):
    result = subprocess.run([str(part) for part in command], cwd=cwd, capture_output=True, text=True)
    if result.returncode:
        raise SystemExit(f"{' '.join(map(str, command))[:400]}\n{result.stdout}{result.stderr}")
    return result.stdout


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--oracle", type=Path, required=True)
    parser.add_argument("--corpus", type=Path, required=True)
    options = parser.parse_args()
    oracle, corpus = options.oracle.resolve(), options.corpus.resolve()
    if RELEASE not in run(oracle, "version"):
        raise SystemExit(f"the reference compiler is not {RELEASE}")
    programs = sorted(path.parent for path in corpus.glob("*/program.sierra.json"))
    if not set(UNKNOWN) <= {path.name for path in programs}:
        raise SystemExit(f"{corpus} is not the reviewed corpus")
    with tempfile.TemporaryDirectory() as scratch:
        inputs = []
        for path in programs:
            sierra = path / "program.sierra.json"
            cert, meta = (Path(scratch) / f"{path.name}.{kind}.json" for kind in ("cert", "meta"))
            run(oracle, "cert", "--claims", "registry", sierra, "-o", cert)
            run(oracle, "gas-meta", sierra, "-o", meta)
            inputs += [path.name, sierra, path / "program.casm.json", cert, meta]
        out = run("lake", "env", "lean", "-DwarningAsError=true", "--run",
                  "../tools/check_array_contents.lean", *inputs, cwd=ROOT / "checker")
    rows = {name: list(map(int, rest)) for name, *rest in map(str.split, out.splitlines())}
    if set(rows) != {path.name for path in programs}:
        raise SystemExit("missing programs")
    unknown = {name: row[0] - row[1] for name, row in rows.items() if row[0] != row[1]}
    if unknown != UNKNOWN:
        raise SystemExit(f"array statements without a list changed: {unknown}")
    sites, known, returned, claimed = map(sum, zip(*rows.values()))
    print(f"{len(rows)} programs: the list is known at {known} of {sites} array statements, and "
          f"{claimed} of {returned} functions that return arrays or boxes have all of them claimed")


if __name__ == "__main__":
    main()
