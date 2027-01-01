"""Generate independent campaign inputs and small Scarb packages. No network needed."""

import argparse
import hashlib
import json
import shutil
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from ekubo_cases import cases as ekubo_cases
from hash_workload import HERE, PINS, checks
from workloads import ekubo, step


def workspace(root):
    """Two workspace members and an in-tree dependency with stateful Foundry tests."""
    for mod in ("mathlib", "vault"):
        (root / mod / "src").mkdir(parents=True)
    (root / "Scarb.toml").write_text(
        '[workspace]\nmembers = ["mathlib","vault"]\n[profile.dev.cairo]\nunstable-add-statements-code-locations-debug-info = true\nunstable-add-statements-functions-debug-info = true\n'
    )
    (root / "mathlib/Scarb.toml").write_text(
        '[package]\nname = "mathlib"\nversion = "0.1.0"\nedition = "2024_07"\n'
    )
    (root / "mathlib/src/lib.cairo").write_text(
        "pub fn credit(x: u64, y: u64) -> u64 { x + y }\n"
    )
    (root / "vault/Scarb.toml").write_text("""[package]
name = "vault"
version = "0.1.0"
edition = "2024_07"
[dependencies]
mathlib = { path = "../mathlib" }
starknet = "2.22.0"
[dev-dependencies]
snforge_std = "=0.63.0"
[[target.starknet-contract]]
[tool.scarb]
allow-prebuilt-plugins = ["snforge_std"]
""")
    (root / "vault/src/lib.cairo").write_text("""#[starknet::contract]
mod Ledger {
    use starknet::storage::{StoragePointerReadAccess, StoragePointerWriteAccess};
    #[storage]
    struct Storage { balance: u64, }
    #[external(v0)]
    fn deposit(ref self: ContractState, value: u64) {
        self.balance.write(mathlib::credit(self.balance.read(), value));
    }
    #[external(v0)]
    fn balance(self: @ContractState) -> u64 { self.balance.read() }
}
""")
    tests = root / "vault/tests"
    tests.mkdir()
    (
        tests / "ledger.cairo"
    ).write_text("""use snforge_std::{declare, DeclareResultTrait, ContractClassTrait};
use starknet::SyscallResultTrait;
fn sequence(value: felt252) {
    let class = declare("Ledger").unwrap().contract_class();
    let (addr, _) = class.deploy(@array![]).unwrap();
    for amount in array![value, 7].span() {
        starknet::syscalls::call_contract_syscall(addr, selector!("deposit"), array![*amount].span()).unwrap_syscall();
    }
    let ret = starknet::syscalls::call_contract_syscall(addr, selector!("balance"), array![].span()).unwrap_syscall();
    assert!(*ret.at(0) == value + 7);
}
#[test]
fn a_small() { sequence(3); }
#[test]
fn b_large() { sequence(10000000); }
""")


def cases(root):
    workspace(root / "workspace")
    fold = root / "fold"
    template = Path(__file__).resolve().parent / "felt-sum"
    for name in ("src", "tests"):
        shutil.copytree(template / name, fold / name)
    (fold / "Scarb.toml").write_text(
        (template / "Scarb.toml")
        .read_text()
        .replace("2.18.0", "2.22.0")
        .replace("0.59.0", "0.63.0")
    )

    def project(name, src):
        p = root / name
        (p / "src").mkdir(parents=True)
        (p / "src/lib.cairo").write_text(src)
        (p / "Scarb.toml").write_text(f"""[package]
name = "{name}"
version = "0.1.0"
edition = "2024_07"

[dependencies]
starknet = "2.22.0"
[[target.starknet-contract]]
""")

    def workload(name, train, check):
        for stage, rows in [("train", train), ("check", check)]:
            (root / f"{name}-{stage}.json").write_text(
                json.dumps({"calls": rows}, indent=2) + "\n"
            )

    def contract(body):
        return (
            """#[starknet::contract]
mod Test {
    #[storage]
    struct Storage {}
    #[external(v0)]
"""
            + body
            + "\n}\n"
        )

    for width, n in [(62, 4), (43, 5), (31, 8)]:
        name = f"lanes{width}"
        helper = width == 43
        digits = "(data & MASK.into()).try_into().unwrap()"
        code = f"""const RADIX: u64 = {1 << width:#x};
const MASK: u64 = {(1 << width) - 1:#x};
"""
        if helper:
            code += f"fn digit(data: u256) -> u64 {{ {digits} }}\n"
            digits = "digit(data)"
        if width == 31:
            digits = "(data % RADIX.into()).try_into().unwrap()"
        start = "let mut i: u8 = 0;" if width != 31 else ""
        head = {62: "while i < hi", 43: "while hi > i", 31: "for i in 0..hi"}[width]
        end = "i += 1;" if width != 31 else ""
        code += f"""fn subtotal(bits: felt252, lo: u8, hi: u8) -> u64 {{
    assert(hi <= {n}, 'range');
    let mut data: u256 = bits.into();
    {start}
    let mut total: u64 = 0;
    {head} {{
        if lo <= i {{ total += {digits}; }}
        data = data / RADIX.into();
        {end}
    }}
    total
}}
"""
        project(
            name,
            code
            + contract("""    fn sum(self: @ContractState, bits: felt252, lo: u8, hi: u8) -> u64 {
        super::subtotal(bits,lo,hi)
    }"""),
        )

        def sample(a, b, word, w=width):
            result = sum((word >> (i * w)) % 2**w for i in range(a, b))
            return step("sum", [hex(word), a, b], [str(result)])

        word = (1 << (n * width)) - 1
        workload(
            name,
            [sample(0, n, word), sample(1, n, word // 3)],
            [
                sample(2, n, (1 << 128) + word // 5),
                sample(0, n, (1 << 130) - 1),
                sample(1, n - 1, word),
                sample(0, n, 1 << (width * n)),
                sample(n, n, word),
            ],
        )
    project(
        "prices",
        """const Q: u256 = 0x1000000000000000000000000;
fn fee(price: u256, factor: u256) -> u256 { (factor * price) / Q }
"""
        + contract("""    fn quote(self: @ContractState, p: u256, f: u256) -> u256 {
        super::fee(p, f)
    }"""),
    )
    q = 2**96

    def quote(a, b):
        price = a * b // q
        return step("quote", [str(a), 0, str(b), 0], [str(price), 0])

    workload(
        "prices",
        [quote(q, q - 1), quote(q - 1, q - 1)],
        [quote(0, q), quote(7, q // 2), quote(q // 2, q // 2)],
    )
    workload("outside", [quote(q + 1, q - 1)], [quote(q * 2, q)])
    project(
        "reserve",
        """#[starknet::contract]
mod Test {
    use starknet::storage::{StoragePointerReadAccess, StoragePointerWriteAccess};
    #[storage]
    struct Storage { reserve: u64, }
    #[external(v0)]
    fn deposit(ref self: ContractState, x: u64) { self.reserve.write(x); }
    #[external(v0)]
    fn read_twice(self: @ContractState) -> u64 {
        let a = self.reserve.read();
        let b = self.reserve.read();
        a + b
    }
    #[external(v0)]
    fn reset(ref self: ContractState, x: u64) -> u64 {
        let a = self.reserve.read();
        self.reserve.write(x);
        let b = self.reserve.read();
        a + b
    }
    #[external(v0)]
    fn reject(ref self: ContractState) {
        self.reserve.write(42);
        assert(false, 'stop');
    }
}
""",
    )
    workload(
        "reserve",
        [step("deposit", [7], []), step("read_twice", [], [14])],
        [
            step("deposit", [17], []),
            step("reset", [19], [36]),
            step("reject", [], [hex(int.from_bytes(b"stop", "big"))], status="panic"),
            step("read_twice", [], [38]),
        ],
    )
    workload(
        "fold",
        [step("sum", [257, *range(257)], [sum(range(257))])],
        [step("sum", [287, *range(287)], [sum(range(287))])],
    )

    # Single-position loan accounting fixture, no tokens or external price feed.
    project(
        "loan",
        """const UNIT: u256 = 0x1000000000000000000000000;
fn ceiling(collateral: u256, ratio: u256) -> u256 {
    (collateral * ratio) / UNIT
}
#[starknet::contract]
mod Test {
    use starknet::storage::{StoragePointerReadAccess,StoragePointerWriteAccess};
    #[storage]
    struct Storage { collateral: u128, borrowed: u128 }
    #[external(v0)]
    fn supply(ref self: ContractState, value: u128) {
        self.collateral.write(self.collateral.read() + value);
    }
    #[external(v0)]
    fn borrow(ref self: ContractState, value: u128) {
        let next = self.borrowed.read() + value;
        let limit = super::ceiling(self.collateral.read().into(), super::UNIT / 2);
        self.borrowed.write(next);
        assert(next.into() <= limit, 'limit');
    }
    #[external(v0)]
    fn repay(ref self: ContractState, value: u128) {
        self.borrowed.write(self.borrowed.read() - value);
    }
    #[external(v0)]
    fn position(self: @ContractState) -> (u128,u128) {
        (self.collateral.read(), self.borrowed.read())
    }
}
""",
    )
    workload(
        "loan",
        [
            step("supply", [100], []),
            step("borrow", [40], []),
            step("position", [], [100, 40]),
        ],
        [
            step("supply", [451], []),
            step("borrow", [225], []),
            step("borrow", [1], [hex(int.from_bytes(b"limit", "big"))], status="panic"),
            step("position", [], [451, 225]),
            step("repay", [150], []),
            step("position", [], [451, 75]),
        ],
    )

    def address(layer, tree):
        data = (
            layer.to_bytes(4, "big")
            + tree.to_bytes(12, "big")
            + b"".join(i.to_bytes(4, "big") for i in (2, 3, 4, 5))
        )
        return step("address_bytes", [str(layer), str(tree)], [32, *data])

    workload(
        "serialization",
        [address(1, 123), address(22, 2**49)],
        [address(0, 0), address(2**32 - 1, 2**64 - 1), address(5, 0x123456789ABCDEF)],
    )

    def shake(n):
        data = bytes(i % 256 for i in range(n))
        return step("padded", [n, *data], [32, *hashlib.shake_256(data).digest(32)])

    workload("hashes", [shake(80), shake(608)], [shake(8), shake(136), shake(271)])
    workload(
        "ekubo",
        ekubo(),
        ekubo_cases(step)["ekubo-multi-in1"] + ekubo_cases(step)["ekubo-reverts"],
    )


def hashes(root, src):
    p = root / "hashes"
    (p / "src").mkdir(parents=True)
    (p / "tests").mkdir()
    for name, expected in PINS.items():
        data = (src / name).read_bytes()
        if hashlib.sha256(data).hexdigest() != expected:
            raise ValueError(f"wrong pin {name}")
        (p / "src" / name).write_bytes(data)
    (p / "Scarb.toml").write_text(
        (HERE / "Scarb.toml")
        .read_text()
        .replace("2.18.0", "2.22.0")
        .replace("0.59.0", "0.63.0")
    )
    (p / "src/lib.cairo").write_bytes((HERE / "lib.cairo").read_bytes())
    (p / "tests/check.cairo").write_text("".join(checks()))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path)
    parser.add_argument("--hash-source", type=Path)
    args = parser.parse_args()
    cases(args.root)
    if args.hash_source:
        hashes(args.root, args.hash_source)
