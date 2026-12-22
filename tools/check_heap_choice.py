#!/usr/bin/env python3
"""Disprove both exactness labels for the programs that wait for memory contents.

`checker/HairyCairoChecker/SierraCasm/HeapChoice.lean` proves that a function
which returns different values in two heaps is neither deterministic nor exact
up to allocation. This test runs `check_heap_choice.lean` on the reference
Sierra of the programs below. For each one the functions with a disproof must
have the reviewed number, and the whole-program disproofs must be the reviewed
ones. If a label ever holds for one of them, its meaning has changed.

Usage: python3 -I tools/check_heap_choice.py --oracle <hc-oracle> --corpus <directory>
"""

from __future__ import annotations

import argparse
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
RELEASE = "2.22.0"
# Program: functions with a disproof, and whether it reaches the whole program
# (one of them has a disproof at arguments inside its declared domains).
EXPECTED = {
    "array_ops": (3, True),
    "enum_payloads": (4, True),
    "erc20_supply_u256": (2, True),
    "forward_snapshots": (1, False),
    "generics_traits": (7, True),
    "insertion_sort": (2, True),
    "multicall_calldata": (7, True),
    "nested_arrays": (6, True),
    "nullable_box": (3, False),
    "option_result": (4, True),
    "serde_roundtrip": (3, True),
    "snapshots_bytes31": (2, True),
    "span_slice": (4, True),
}
# No disproof is found: this program waits for the refund of its squash.
NONE = {"dict_felt"}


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
    with tempfile.TemporaryDirectory() as scratch:
        inputs = []
        for name in sorted(set(EXPECTED) | NONE):
            sierra, meta = corpus / name / "program.sierra.json", Path(scratch) / f"{name}.json"
            run(oracle, "gas-meta", sierra, "-o", meta)
            inputs += [name, sierra, meta]
        out = run("lake", "env", "lean", "-DwarningAsError=true", "--run", "../tools/check_heap_choice.lean",
                  *inputs, cwd=ROOT / "checker")
    found = {name: (len(entries), whole == "true") for name, whole, *entries in map(str.split, out.splitlines())}
    if found != EXPECTED | {name: (0, False) for name in NONE}:
        raise SystemExit(f"the disproofs changed: {found}")
    print(f"{sum(n for n, _ in EXPECTED.values())} functions of {len(EXPECTED)} programs have no exactness label, "
          f"and with them {sum(whole for _, whole in EXPECTED.values())} whole programs")


if __name__ == "__main__":
    main()
