#!/usr/bin/env python3
"""Tie the accepted executions with a dishonest allocator to compiled code.

`checker/HairyCairoChecker/SierraCasm/OwnershipAdversary.lean` proves, in the
kernel, executions in which allocations overlap. This test compiles each source
in `conformance/dishonest-memory` for Cairo 2.22.0, lowers it with the
reference and with the Rust backend, and runs `check_dishonest_memory.lean` on
both: the bytecode and hint sites must be the ones of the theorems, and the
backend's run construction must accept the same memory.

Usage: python3 -I tools/check_dishonest_memory.py --oracle <hc-oracle> --hc <hc>
"""

from __future__ import annotations

import argparse
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
SOURCES = ROOT / "conformance" / "dishonest-memory"
PROGRAMS = ("aliased", "boxed", "dicts")
RELEASE = "2.22.0"


def run(*command, cwd=ROOT):
    result = subprocess.run([str(part) for part in command], cwd=cwd, capture_output=True, text=True)
    if result.returncode:
        raise SystemExit(f"{' '.join(map(str, command))}\n{result.stdout}{result.stderr}")
    return result.stdout


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--oracle", type=Path, required=True)
    parser.add_argument("--hc", type=Path, required=True)
    options = parser.parse_args()
    oracle, hc = options.oracle.resolve(), options.hc.resolve()
    if RELEASE not in run(oracle, "version"):
        raise SystemExit(f"the reference compiler is not {RELEASE}")
    if {path.stem for path in SOURCES.glob("*.cairo")} != set(PROGRAMS):
        raise SystemExit("conformance/dishonest-memory does not match the reviewed programs")
    with tempfile.TemporaryDirectory() as scratch:
        for name in PROGRAMS:
            sierra = Path(scratch) / f"{name}.sierra.json"
            run(oracle, "compile", SOURCES / f"{name}.cairo", "-o", sierra, "--no-gas")
            routes = {route: [Path(scratch) / f"{name}.{route}.{kind}.json" for kind in ("casm", "cert")]
                      for route in ("reference", "native")}
            casm, cert = routes["reference"]
            run(oracle, "casm", "--no-gas", sierra, "-o", casm)
            run(oracle, "cert", "--claims", "registry", sierra, "-o", cert)
            casm, cert = routes["native"]
            run(hc, "compile", sierra, "-o", casm, "--cert-v1", cert, "--no-gas",
                "--target-cairo", RELEASE, "--claims", "registry")
            for route, (casm, cert) in routes.items():
                out = run("lake", "env", "lean", "-DwarningAsError=true", "--run",
                          "../tools/check_dishonest_memory.lean", name, sierra, casm, cert, cwd=ROOT / "checker")
                for line in out.splitlines():
                    print(f"{name} ({route}): {line}")


if __name__ == "__main__":
    main()
