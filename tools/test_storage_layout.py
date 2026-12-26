"""Check a direct u256, a balance map and a map keyed by owner and spender."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
from fetch_scarb import install  # noqa: E402
from storage_layout import UPSTREAM_VERSION, require, run  # noqa: E402

MANIFEST = """[package]
name = "sizes"
version = "0.1.0"
edition = "2024_07"
[dependencies]
starknet = "2.22.0"
[[target.starknet-contract]]
casm = true
"""
DIRECT = """#[starknet::contract]
mod Sizes {
    use starknet::storage::{StoragePointerWriteAccess, StoragePointerReadAccess};
    #[storage]
    struct Storage { size: u256 }
    #[constructor]
    fn constructor(ref self: ContractState, initial: u256) {
        self.size.write(initial);
    }
    #[external(v0)]
    fn read_size(self: @ContractState) -> u256 {
        self.size.read()
    }
}
"""
MAPS = """#[starknet::contract]
mod Token {
    use starknet::ContractAddress;
    use starknet::storage::{Map, StorageMapWriteAccess, StorageMapReadAccess};
    #[storage]
    struct Storage {
        balances: Map<ContractAddress, u256>,
        allowances: Map<(ContractAddress, ContractAddress), u256>,
    }
    #[constructor]
    fn constructor(ref self: ContractState, owner: ContractAddress, who: ContractAddress, size: u256) {
        self.balances.write(owner, size);
        self.allowances.write((owner, who), size);
    }
    #[external(v0)]
    fn allowance(self: @ContractState, owner: ContractAddress, who: ContractAddress) -> u256 {
        self.allowances.read((owner, who))
    }
    #[external(v0)]
    fn balance(self: @ContractState, owner: ContractAddress) -> u256 {
        self.balances.read(owner)
    }
}
"""
SIZE_BASE = 393401968429991759897987735220533723522214220804432986051134242078806147980


def call(name, data, *paths):
    write = name == "constructor"
    return dict(name=name, address=12345, caller=11, calldata=data, expect=[] if write else [4, 1],
                storage=[["write" if write else "read", path, str(2**128 + 4)] for path in paths])


def exercise(work, oracle, runner):
    manifest = work / "Scarb.toml"
    source = work / "src/lib.cairo"
    source.parent.mkdir()
    manifest.write_text(MANIFEST)
    source.write_text(DIRECT)
    calls = work / "calls.json"

    def export(*options, reject=None):
        cmd = [sys.executable, "-I", ROOT / "tools/storage_layout.py", manifest,
               "--oracle", oracle, "--runner", runner, *options]
        result = subprocess.run(cmd, cwd=work, text=True, capture_output=True, timeout=90)
        if reject:
            require(result.returncode == 1 and not result.stdout
                    and result.stderr.startswith("[OBL-STORAGE-LAYOUT] ") and reject in result.stderr,
                    f"expected rejection {reject}: {result.stderr[:300]}")
            return None
        require(result.returncode == 0, f"layout failed: {result.stderr[:300]}")
        return json.loads(result.stdout)

    scarb = install(UPSTREAM_VERSION, verify_only=True)
    run(work, scarb, "--offline", "build")
    target = work / "target/dev"
    cls = target / "sizes_Sizes.contract_class.json"
    pair = ["--class", cls, "--casm", target / "sizes_Sizes.compiled_contract_class.json"]
    direct = [call("constructor", [4, 1], "size"), call("read_size", [], "size")]
    calls.write_text(json.dumps(dict(calls=direct)))
    result = export(*pair, "--calls", calls)
    require(result["format"] == "hc-storage-layout/v1" and result["production"] is False
            and result["fields"][0]["path"] == "Sizes.Storage.size"
            and result["slots"]["size"]["cells"] == [
                dict(limb="low", key=str(SIZE_BASE)), dict(limb="high", key=str(SIZE_BASE + 1))],
            "wrong size layout")
    require([r["steps"] for r in result["observations"]["calls"]] == [51, 55],
            "different concrete size run")
    record = work / "record.json"
    record.write_text(json.dumps(result))
    export("--check", record, "--calls", calls)
    direct[0]["storage"][0][2] = str(4 * 2**128 + 1)
    calls.write_text(json.dumps(dict(calls=direct)))
    export("--calls", calls, reject="storage effect 0 differs for size.low")

    # Keep the ABI while changing the field that the compiled class addresses.
    before = json.loads(cls.read_bytes())["abi"]
    source.write_text(DIRECT.replace(" size:", " amount:").replace("self.size", "self.amount"))
    export(*pair, reject="class pair differs")
    run(work, scarb, "--offline", "build")
    require(json.loads(cls.read_bytes())["abi"] == before, "field rename changed ABI")
    source.write_text(DIRECT.replace(" size:", " __default__:"))
    export(reject="reserved or repeated field")
    source.write_text(DIRECT.replace("size: u256", "size: Packed"))
    export(reject="unsupported storage type")

    source.write_text(MAPS)
    balance, allowance = "balances:11", "allowances:11:22"
    keys = ["--key", balance, "--key", allowance]
    mapped = [call("constructor", [11, 22, 4, 1], balance, allowance),
              call("balance", [11], balance), call("allowance", [11, 22], allowance)]
    calls.write_text(json.dumps(dict(calls=mapped)))
    result = export(*keys, "--calls", calls)
    require(result["slots"][allowance]["map_keys"] == ["11", "22"]
            and len(result["observations"]["calls"]) == 3, "map key order or coverage")
    export(*keys, "--calls", calls, "--check", record, reject="layout record differs")
    reversed_pair = "allowances:22:11"
    calls.write_text(calls.read_text().replace(allowance, reversed_pair))
    export("--key", balance, "--key", reversed_pair, "--calls", calls,
           reject="storage effect 2 differs for allowances:22:11.low")
    export("--key", f"balances:{2**251}", reject="outside [0,")
    print("Storage layout matched the sizes and token map programs and rejected stale and mismatched inputs.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--oracle", type=Path, required=True)
    parser.add_argument("--runner", type=Path, required=True)
    args = parser.parse_args()
    try:
        with TemporaryDirectory() as tmp:
            exercise(Path(tmp).resolve(), args.oracle.resolve(), args.runner.resolve())
    except (ValueError, KeyError, OSError, subprocess.SubprocessError) as error:
        sys.exit(f"[OBL-STORAGE-LAYOUT] {error}")
