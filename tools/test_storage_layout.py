"""Check direct storage, address paths and one-cell registry maps."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
from fetch_scarb import install  # noqa: E402
from storage_layout import UPSTREAM_VERSION, layout, require, run  # noqa: E402
from storage_observations import FELT, prepare  # noqa: E402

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
REGISTRY = """#[starknet::contract]
mod Registry {
    use starknet::storage::{Map, StorageMapWriteAccess, StorageMapReadAccess, StoragePointerWriteAccess};
    #[storage]
    struct Storage {
        by_index: Map<u32, felt252>,
        active: Map<felt252, bool>,
        position: Map<felt252, u32>,
        latest: u32,
    }
    #[constructor]
    fn constructor(ref self: ContractState, i: u32, key: felt252) {
        self.by_index.write(i, key);
        self.active.write(key, true);
        self.position.write(key, i);
        self.latest.write(i);
    }
    #[external(v0)]
    fn lookup(self: @ContractState, i: u32) -> (felt252, bool, u32) {
        let key = self.by_index.read(i);
        (key, self.active.read(key), self.position.read(key))
    }
}
"""
SIZE_BASE = 393401968429991759897987735220533723522214220804432986051134242078806147980


def registry(export, source, calls, oracle):
    def reject(reason, function, *args):
        try:
            function(*args)
        except ValueError as error:
            require(reason in str(error), f"expected {reason}, got {error}")
            return
        raise ValueError(f"expected {reason}")

    source.write_text(REGISTRY)
    i, key = 2**32 - 1, str(FELT - 1)
    entries = [[f"by_index:{i}", key], [f"active:{key}", 1], [f"position:{key}", i]]
    options = [item for path, _ in entries for item in ("--key", path)] + ["--calls", calls]
    writes = [["write", *entry] for entry in entries] + [["write", "latest", i]]
    reads = [["read", *entry] for entry in entries]
    requests = [dict(name="constructor", address=12345, caller=11, calldata=[i, key], expect=[], storage=writes),
                dict(name="lookup", address=12345, caller=11, calldata=[i], expect=[key, 1, i], storage=reads)]
    calls.write_text(json.dumps(dict(calls=requests)))
    result = export(*options)
    require([field["key_types"] for field in result["fields"]] == [["u32"], ["felt252"], ["felt252"], []]
            and all(field["width"] == 1 for field in result["fields"])
            and [result["slots"][path]["value_type"] for path, _ in entries] == ["felt252", "bool", "u32"],
            "registry key types or values")
    for index, bound in enumerate((FELT, 2, 2**32)):
        reads[index][2] = bound
        reject("outside [0,", prepare, dict(calls=requests), result["slots"])
        reads[index][2] = entries[index][1]
    fields = {f["name"]: f["type"] for f in result["fields"]}
    args = source.parent, oracle, "Registry", fields
    for path in (f"by_index:{2**32}", f"active:{FELT}"):
        reject("outside [0,", layout, *args, [path])
    reject("expected unsigned decimal", layout, *args, ["position:00"])
    reject("invalid map path", layout, *args, ["active:11:22"])

    # Exercise the oracle bounds independently of the Python checks.
    for args, reason in [
        (["--key-type", "u32", str(2**32)], "outside u32"),
        (["--key-type", "felt252", str(FELT)], "outside felt252"),
        (["--key-type", "felt252", "11", "22"], "exactly one key"),
        (["--key-type", "u32", "01"], "canonical decimal"),
        ([str(2**251)], "outside ContractAddress"),
    ]:
        result = subprocess.run([oracle, "storage-base", "field", *args], text=True, capture_output=True, timeout=10)
        require(result.returncode == 1 and not result.stdout and reason in result.stderr,
                f"oracle should reject {args}: {result.stderr[:300]}")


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
    registry(export, source, calls, oracle)
    print("Storage layout matched the sizes, token and registry programs and rejected stale and mismatched inputs.")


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
