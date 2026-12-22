#!/usr/bin/env python3
"""Tie the arena check of `Refine/ArenaCheck.lean` to upstream's wrapper.

`HairyCairoSpec.Refine.WriteOnce.arenaCheck` is meant to be the CASM of
`validate_segment_arena` in cairo-lang-runnable-utils 2.22.0. This test
compiles each executable in `conformance/arena-check`, has the pinned upstream
crate assemble it with its wrapper, and runs `check_arena_validation.lean` on
the result.

Usage: python3 -I tools/check_arena_validation.py --oracle <hc-oracle>
"""

from __future__ import annotations

import argparse
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
SOURCES = ROOT / "conformance" / "arena-check"
PROGRAMS = ("builtins", "two")
RELEASE = "2.22.0"


def run(*command, cwd=ROOT):
    result = subprocess.run([str(part) for part in command], cwd=cwd, capture_output=True, text=True)
    if result.returncode:
        raise SystemExit(f"{' '.join(map(str, command))}\n{result.stdout}{result.stderr}")
    return result.stdout


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--oracle", type=Path, required=True)
    oracle = parser.parse_args().oracle.resolve()
    if RELEASE not in run(oracle, "version"):
        raise SystemExit(f"the reference compiler is not {RELEASE}")
    if {path.stem for path in SOURCES.glob("*.cairo")} != set(PROGRAMS):
        raise SystemExit("conformance/arena-check does not match the reviewed programs")
    with tempfile.TemporaryDirectory() as scratch:
        for name in PROGRAMS:
            sierra = Path(scratch) / f"{name}.sierra.json"
            executable = Path(scratch) / f"{name}.executable.json"
            run(oracle, "compile", SOURCES / f"{name}.cairo", "-o", sierra, "--no-gas")
            run(oracle, "executable", sierra, "-o", executable)
            out = run("lake", "env", "lean", "-DwarningAsError=true", "--run",
                      "../tools/check_arena_validation.lean", executable, cwd=ROOT / "checker")
            print(f"{name}: {out.strip()}")


if __name__ == "__main__":
    main()
