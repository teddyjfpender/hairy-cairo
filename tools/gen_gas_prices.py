"""Write the protocol prices that `hc gas` uses, rs/hc-cli/src/gas/prices.json.

The input is the published crate `blockifier`, unpacked in one directory for each version:

    python3 -I tools/gen_gas_prices.py DIR [--check]

DIR/<version>/resources holds the constants of each Starknet version. A price is steps, memory
holes and builtins, each times its own price in the same file. The compiler prepays the base price
of a system call, so no call costs less. `hc gas` accepts a table only if it gives the totals
that Starknet Foundry reported.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import sys
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
OUT = REPO / "rs/hc-cli/src/gas/prices.json"
# Tables with equal prices appear once. 0.14.1 has the prices of 0.14.0.
SOURCES = [("0.15.0-rc.4", "0.14.0"), ("0.18.0-rc.1", "0.14.2"), ("0.19.0-rc.2", "0.14.3"),
           ("0.21.0-rc.1", "0.14.4"), ("0.21.0-rc.1", "0.14.5")]
# System calls that only a Cairo 0 contract can make.
CAIRO0 = {"DelegateCall", "DelegateL1Handler", "GetBlockNumber", "GetBlockTimestamp", "GetCallerAddress",
          "GetContractAddress", "GetSequencerAddress", "GetTxInfo", "GetTxSignature", "LibraryCallL1Handler"}
# Names of the tokens in cairo-lang, and of the same builtins in blockifier.
BUILTINS = {"pedersen": "pedersen", "poseidon": "poseidon", "bitwise": "bitwise", "ec_op": "ecop",
            "add_mod": "add_mod", "mul_mod": "mul_mod", "blake": "blake"}


def whole(ratio: list[int]) -> int:
    numerator, denominator = ratio
    if denominator != 1:
        raise ValueError(f"expected a whole price, found {ratio}")
    return numerator


def table(root: Path, crate: str, starknet: str) -> dict:
    name = f"blockifier_versioned_constants_{starknet.replace('.', '_')}.json"
    raw = (root / crate / "resources" / name).read_bytes()
    constants = json.loads(raw)
    system, archive = constants["os_constants"], constants["archival_data_gas_costs"]
    if system.get("syscall_gas_costs"):
        raise ValueError(f"{name}: explicit system call prices are not supported")

    def gas(use: dict) -> int:
        builtins = sum(n * system["builtin_gas_costs"][key.removesuffix("_builtin")]
                       for key, n in use.get("builtin_instance_counter", {}).items())
        return (use["n_steps"] * system["step_gas_cost"]
                + use.get("n_memory_holes", 0) * system["memory_hole_gas_cost"] + builtins)

    least = system["syscall_base_gas_cost"]["step_gas_cost"] * system["step_gas_cost"]
    calls = {}
    for call, use in sorted(constants["os_resources"]["execute_syscalls"].items()):
        if call in CAIRO0:
            continue
        factor = use.get("calldata_factor")
        if factor and "resources" in factor:
            if factor["scaling_factor"] != 1:
                raise ValueError(f"{name}: {call} has a scaled factor")
            factor = factor["resources"]
        calls[call] = [max(least, gas(use.get("constant", use))), gas(factor) if factor else 0]
    data = whole(archive["gas_per_data_felt"])
    return {
        "starknet": starknet,
        "source": f"crates.io blockifier {crate}, resources/{name}",
        "sha256": hashlib.sha256(raw).hexdigest(),
        "max_class_felts": constants["gateway"]["max_contract_bytecode_size"],
        "event_data_felt": data,
        "event_key_felt": data * whole(archive["event_key_factor"]),
        # A transaction pays this for each storage slot that was empty before it.
        "new_slot": constants["allocation_cost"]["blob_cost"]["l2_gas"],
        "builtins": {ours: system["builtin_gas_costs"][theirs] for ours, theirs in BUILTINS.items()
                     if theirs in system["builtin_gas_costs"]},
        "syscalls": calls,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("directory", type=Path)
    parser.add_argument("--check", action="store_true", help="compare with the committed file")
    options = parser.parse_args()
    tables = [table(options.directory, crate, starknet) for crate, starknet in SOURCES]
    text = json.dumps({"format": "hc-gas-prices/v1", "tables": tables}, indent=1) + "\n"
    if options.check:
        same = OUT.read_text() == text
        print("prices.json is current" if same else "[GAS-PRICES] prices.json differs from the crates")
        return 0 if same else 1
    OUT.write_text(text)
    return 0


if __name__ == "__main__":
    sys.exit(main())
