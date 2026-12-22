#!/usr/bin/env python3
"""Disprove both exactness labels for programs that read arrays, boxes or dictionaries.

`checker/HairyCairoChecker/SierraCasm/HeapChoice.lean` proves that a function
is neither deterministic nor exact up to allocation if it returns different
values in two heaps, or if in some heap it cannot return because it always
creates a dictionary. This test runs `check_heap_choice.lean` on the reference
Sierra and on the Sierra of the native compiler. For each program the functions
with a disproof must have the reviewed number, and the whole-program disproofs
must be the reviewed ones. If a label ever holds for one of them, its meaning
has changed. The native Sierra and its gas metadata come from the same command
as the artifacts of the release gate.

Usage: python3 -I tools/check_heap_choice.py --oracle <hc-oracle> --hc <hc> --hs <hc-hs> --checker <hc-check>
         --corpus <directory>
"""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
RELEASE = "2.22.0"
# Program: functions with two different returns, functions that always create a
# dictionary, and whether the disproof reaches the whole program. The first kind
# reaches it only at arguments inside the declared domains. Same on both routes.
EXPECTED = {
    "account_multisig": (1, 1, True),
    "array_ops": (3, 0, True),
    "boxes_spans": (2, 0, False),
    "dict_entries": (0, 1, True),
    "dict_entry": (0, 2, True),
    "dict_felt": (0, 2, True),
    "enum_payloads": (4, 0, True),
    "erc20_allowance": (0, 1, True),
    "erc20_event_serde": (3, 0, True),
    "erc20_supply_u256": (2, 0, True),
    "erc20_transfer": (0, 1, True),
    "felt_compare": (3, 0, True),
    "forward_snapshots": (1, 0, False),
    "generics_traits": (7, 0, True),
    "insertion_sort": (2, 0, True),
    "multicall_calldata": (7, 0, True),
    "nested_arrays": (6, 0, True),
    "nullable_box": (3, 0, False),
    "option_result": (4, 0, True),
    "panic_message": (2, 0, False),
    "serde_roundtrip": (3, 0, True),
    "sn_calls": (2, 0, False),
    "snapshots_bytes31": (2, 0, True),
    "span_slice": (4, 0, True),
    "tx_nonce_hash": (0, 2, True),
}
# Controls. These have an accepted label, so a disproof would be a contradiction.
NONE = {"loop_sum", "panic_path"}


def run(*command, cwd=ROOT, env=None):
    result = subprocess.run([str(part) for part in command], cwd=cwd, env=env, capture_output=True, text=True)
    if result.returncode:
        raise SystemExit(f"{' '.join(map(str, command))[:400]}\n{result.stdout}{result.stderr}")
    return result.stdout


def artifacts(options, name, work):
    """The Sierra and gas metadata of one program on both routes."""
    source, meta = options.corpus / name, work / f"{name}.meta.json"
    run(options.oracle, "gas-meta", source / "program.sierra.json", "-o", meta)
    price, costs, sierra, native = (work / f"{name}.native.{part}.json" for part in ("price", "costs", "sierra", "meta"))
    # The native compiler must not reach the reference compiler or its library.
    env = {k: v for k, v in os.environ.items() if k not in {"HC_CORELIB", "HC_SCARB_METADATA"}}
    env.update(HC_HS=str(options.hs), HC_CHECK=str(options.checker), HC_ORACLE=str(work / "absent"))
    compile_cairo = [options.hc, "compile-cairo", source / "program.cairo", "--frontend", "native",
                     "--target-cairo", RELEASE]
    run(*compile_cairo, "-o", price, env=env)
    run(options.oracle, "gas-costs", price, "-o", costs)
    run(*compile_cairo, "-o", sierra, "--casm", work / f"{name}.native.casm.json", "--gas-meta", native,
        "--costs", costs, "--cert-v1", work / f"{name}.native.cert.json",
        "--receipt", work / f"{name}.native.receipt.json", "--require-complete", env=env)
    return [name, source / "program.sierra.json", meta, f"{name}/native", sierra, native]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("oracle", "hc", "hs", "checker", "corpus"):
        parser.add_argument("--" + name, type=lambda text: Path(text).resolve(), required=True)
    options = parser.parse_args()
    if RELEASE not in run(options.oracle, "version"):
        raise SystemExit(f"the reference compiler is not {RELEASE}")
    names = sorted(set(EXPECTED) | NONE)
    with tempfile.TemporaryDirectory() as scratch:
        with ThreadPoolExecutor(2) as pool:
            inputs = [x for xs in pool.map(lambda name: artifacts(options, name, Path(scratch)), names) for x in xs]
        out = run("lake", "env", "lean", "-DwarningAsError=true", "--run", "../tools/check_heap_choice.lean",
                  *inputs, cwd=ROOT / "checker")
    found = {}
    for line in out.splitlines():
        left, _, right = line.partition("|")
        name, whole, *differ = left.split()
        found[name] = (len(differ), len(right.split()), whole == "true")
    wanted = {name + route: EXPECTED.get(name, (0, 0, False)) for name in names for route in ("", "/native")}
    if found != wanted:
        raise SystemExit(f"the disproofs changed: { {k: v for k, v in found.items() if wanted.get(k) != v} }")
    print(f"{sum(a + b for a, b, _ in EXPECTED.values())} functions of {len(EXPECTED)} programs have no exactness "
          f"label on either route, and with them {sum(whole for *_, whole in EXPECTED.values())} whole programs")


if __name__ == "__main__":
    main()
