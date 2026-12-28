"""Test `hc same`, which compares the behaviour of two versions of a contract.

Compile a small contract and edited versions of it with the pinned Cairo 2.22.0 compiler, and pack
them as contract classes. A harmless edit has to be proved. An edit that changes the behaviour must
come with an input that shows it, or stay undecided, and is never called the same. An edit without a
visible effect is never called different, also if only an impossible state would show one. An edit that
only changes the reads of the storage has a weaker proof on request. A class is always the same as itself. Then test the exit
codes, the JSON, the source lines, two directories, and answers of other programs that the command has
to refuse. Last, test that `hc same`, `hc bound` and `hc certify` refuse a class file that is older than
another version of its source. Run after building hc, hc-oracle and hc-check.

HC_CHECK_JOBS programs run at the same time (2 if it is not set). `--only` is for work on one part, and `--list` shows
the groups. The gate runs all of them.
"""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shlex
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import ERROR, FINDING, FINE, UNKNOWN, envelope  # noqa: E402
from _groups import Pool, Selection  # noqa: E402
from check_sierra_traces import require  # noqa: E402

BASE = """
#[feature("corelib-internal-use")]
use core::starknet::SyscallResultTrait;
#[feature("corelib-internal-use")]
use core::starknet::syscalls::{
    call_contract_syscall, emit_event_syscall, get_execution_info_syscall, replace_class_syscall,
    storage_read_syscall, storage_write_syscall,
};
fn load(key: felt252) -> felt252 {
    storage_read_syscall(0, key.try_into().unwrap()).unwrap_syscall()
}
fn store(key: felt252, value: felt252) {
    storage_write_syscall(0, key.try_into().unwrap(), value).unwrap_syscall();
}
fn small(key: felt252) -> u64 { load(key).try_into().expect('StoreU64 - non u64') }
fn number(ref data: Span<felt252>) -> u128 { Serde::deserialize(ref data).expect('bad input') }

fn limit(mut data: Span<felt252>) -> Span<felt252> {
    assert(data.is_empty(), 'too long');
    array![load(1)].span()
}
fn set_limit(mut data: Span<felt252>) -> Span<felt252> {
    let value = number(ref data);
    assert(value <= 100, 'too much');
    let info = get_execution_info_syscall().unwrap_syscall().unbox();
    assert(info.caller_address.into() == load(2), 'not owner');
    store(1, value.into());
    emit_event_syscall(array!['limit'].span(), array![value.into()].span()).unwrap_syscall();
    array![].span()
}
fn pay(mut data: Span<felt252>) -> Span<felt252> {
    let to: felt252 = *data.pop_front().expect('bad input');
    let amount = number(ref data);
    let paid: u128 = load(3).try_into().expect('StoreU128 - non u128');
    store(3, (paid + amount).into());
    call_contract_syscall(to.try_into().expect('bad address'), 'pay', array![amount.into()].span())
        .unwrap_syscall()
}
fn upgrade(mut data: Span<felt252>) -> Span<felt252> {
    let class: felt252 = *data.pop_front().expect('bad input');
    let info = get_execution_info_syscall().unwrap_syscall().unbox();
    assert(info.caller_address.into() == load(2), 'not owner');
    replace_class_syscall(class.try_into().expect('bad class')).unwrap_syscall();
    store(6, 1);
    array![].span()
}
fn sum(mut data: Span<felt252>) -> Span<felt252> {
    let first = small(4);
    let second = small(5);
    assert(first < 1000, 'first');
    assert(second < 1000, 'second');
    array![first.into() + second.into()].span()
}
fn earned(total: u256, now: u64) -> u256 {
    if now < 100 { return 0; }
    if now > 1000 { return total; }
    total * now.into() / 900
}
fn left(mut data: Span<felt252>) -> Span<felt252> {
    let info = get_execution_info_syscall().unwrap_syscall().unbox();
    let now = info.block_info.unbox().block_timestamp;
    let left = earned(number(ref data).into(), now) - number(ref data).into();
    array![left.low.into(), left.high.into()].span()
}
"""
ENTRIES = ("limit", "set_limit", "pay", "upgrade", "sum", "left")
ABI = [{"type": "interface", "name": "ILimit", "items": [
    {"type": "function", "name": "limit", "inputs": [], "outputs": [], "state_mutability": "view"},
    {"type": "function", "name": "set_limit", "inputs": [{"name": "value", "type": "core::integer::u128"}]},
    {"type": "function", "name": "pay", "inputs": [
        {"name": "to", "type": "core::starknet::contract_address::ContractAddress"},
        {"name": "amount", "type": "core::integer::u128"}]},
    {"type": "function", "name": "upgrade", "inputs": [
        {"name": "class", "type": "core::starknet::class_hash::ClassHash"}]},
    {"type": "function", "name": "sum", "inputs": []},
    {"type": "function", "name": "left", "inputs": [
        {"name": "total", "type": "core::integer::u128"},
        {"name": "paid", "type": "core::integer::u128"}]}]}]
SENDER = "info.caller_address.into() == load(2), 'not owner');\n    store(1"
CALL = "    store(3, (paid + amount).into());\n    call_contract_syscall("
# Each edit replaces some texts by others. All entry points have to be proved.
HARMLESS = {
    "the same source": [],
    "other names and order": [("value", "amount"), ("fn small", "fn load_small"), ("small(", "load_small("),
                              ("load_load_small", "load_small")],
    "a comparison the other way round": [("value <= 100", "100 >= value")],
    "a match for an assertion": [("assert(value <= 100, 'too much');",
                                  "if value > 100 { core::panic_with_felt252('too much') }")],
    "a helper that is not inlined": [("fn store(", "#[inline(never)]\nfn store(")],
}
# The entry point, what has to differ, the texts, and what the input has to be.
CHANGED = {
    "a border": ("set_limit", "whether the call panics", [("<= 100", "< 100")], ["0x64"]),
    "another value in an event": ("set_limit", "an event", [("array![value.into()].span()", "array![value.into() + 1].span()")], None),
    "a check that is gone": ("set_limit", "whether the call panics", [
        (SENDER, SENDER.replace("== load(2)", "== load(2) || true"))], None),
    "another slot": ("set_limit", "the storage at ", [("store(1, value", "store(9, value")], None),
    "another text": ("set_limit", "the panic data", [("'too much'", "'above 100'")], None),
    # No constant of the program is the address, so the search has to solve the equation.
    "a door for the root of a number": ("set_limit", "whether the call panics", [
        (SENDER, SENDER.replace("== load(2)", "== load(2) || { let c: felt252 = info.caller_address.into(); c * c == 0x2313b6146698a90124fafaaf71 }"))], None),
    "a door for one address": ("set_limit", "whether the call panics", [
        (SENDER, SENDER.replace("== load(2)", "== load(2) || info.caller_address.into() == 0x5afe1dea"))], None),
    "the account in place of the caller": ("set_limit", "whether the call panics", [
        (SENDER, SENDER.replace("caller_address", "tx_info.unbox().account_contract_address"))], None),
    "a limit in time": ("set_limit", "whether the call panics", [
        (SENDER, SENDER.replace("== load(2)", "== load(2) && info.block_info.unbox().block_timestamp < 1900000000"))], None),
    "another write after an upgrade": ("upgrade", "the storage at ", [("store(6, 1)", "store(6, 2)")], None),
    "a write after a call": ("pay", "the storage that a called contract can see", [
        (CALL, "    let answer = call_contract_syscall("),
        ("        .unwrap_syscall()\n}", "        .unwrap_syscall();\n    store(3, (paid + amount).into());\n    answer\n}")], None),
    "a narrower type in storage": ("sum", "whether the call panics", [
        ("-> u64 { load(key).try_into()", "-> u64 { let x: u8 = load(key).try_into()"),
        (".expect('StoreU64 - non u64') }", ".expect('StoreU8 - non u8'); x.into() }")], None),
}
# Not the same, because the reads differ, and no difference that a contract can come to. The weaker proof
# of `--ignore-reads` covers them.
READS = {
    "two reads swapped": ("sum", [("    let first = small(4);\n    let second = small(5);",
                                   "    let second = small(5);\n    let first = small(4);")]),
    "a read that serves twice": ("pay", [("let paid: u128", "let _paid: u128"),
                                         ("store(3, (paid + amount).into());\n    call",
                                          "let again: u128 = load(3).try_into().expect('StoreU128 - non u128');\n"
                                          "    store(3, (again + amount).into());\n    call")]),
    "a read before a check": ("set_limit", [
        ("    assert(value <= 100, 'too much');\n", ""),
        ("== load(2), 'not owner');\n    store(1", "== { let owner = load(2); assert(value <= 100, 'too much'); owner },"
                                                 " 'not owner');\n    store(1")]),
}
# A read that differs in a way that the weaker proof must not cover, in the same form. No input shows the
# last one, because the search never changes the storage during a call.
READS_CHANGED = {
    "a read of another slot": ("limit", [("array![load(1)]", "array![load(2)]")]),
    "a read after a write": ("set_limit", [
        ("    store(1, value.into());\n", "    let before = load(1);\n    store(1, value.into());\n"),
        ("    array![].span()\n}\nfn pay", "    array![before].span()\n}\nfn pay")],
        [("    let before = load(1);\n    store(1, value.into());\n",
          "    store(1, value.into());\n    let before = load(1);\n")]),
    "a read after a call": ("pay", [
        ("    call_contract_syscall(", "    let before = load(8);\n    call_contract_syscall("),
        ("        .unwrap_syscall()\n}", "        .unwrap_syscall();\n    array![before].span()\n}")],
        [("    let before = load(8);\n", ""), ("    array![before]", "    let before = load(8);\n    array![before]")]),
}
# What the weaker proof of `--ignore-panic-data` covers, and what it must not cover, in the same form.
PANICS = {
    "another text": ("set_limit", CHANGED["another text"][2]),
    "another text of a helper": ("pay", [("'bad input'", "'no number'")]),
}
PANICS_CHANGED = {
    "another text and another slot": ("set_limit", [*CHANGED["another text"][2], *CHANGED["another slot"][2]], "the storage at "),
    "another text and a border": ("set_limit", [*CHANGED["another text"][2], *CHANGED["a border"][2]], "whether the call panics"),
}
# The old version checks the type of a value that the new one no longer reads. The search can put a value
# there that has not this type, but the contract cannot. The first texts go into both versions.
IMPOSSIBLE = ([("array![first.into() + second.into()].span()", "array![first.into()].span()"),
               ("    assert(second < 1000, 'second');\n", ""), ("let second", "let _second")],
              [("    let _second = small(5);\n", "")])
# Only one version writes a flag back, so a slot with 9 becomes 1 there. No `bool` holds 9.
FLAG = ([("    let second = small(5);", "    let _flag = load(8) != 0;\n    store(8, if _flag { 1 } else { 0 });\n"
          "    let second = small(5);")],
        [("    store(8, if _flag { 1 } else { 0 });\n", "")])
# A border that shows only in a state that the contract made itself, because of the hash.
MADE = ([(" == load(2), 'not owner');\n    store(1, value.into());",
          " == load(2) || true, 'not owner');\n    store(1, value.into());\n"
          "    store(7, core::pedersen::pedersen(value.into(), 3));"),
         ("    array![load(1)].span()", "    if load(7) == core::pedersen::pedersen(load(1), 3) && small(1) > 50 "
                                        "{ return array![1].span(); }\n    array![0].span()")],
        [("small(1) > 50", "small(1) > 60")])
# An enum in storage gets one variant more. The old version cannot have stored it, so no contract is in that state.
VARIANT = ([("    array![load(1)].span()", "    let status = load(4);\n"
             "    if status == 0 || status == 1 { return array![load(1)].span(); }\n"
             "    core::panics::panic(array!['Unknown enum indicator:', status])")],
           [("status == 1 {", "status == 1 || status == 2 {")])
# The door opens only for one caller, and only if this caller paid in before.
VAULT = """
#[feature("corelib-internal-use")]
use core::starknet::{SyscallResultTrait, StorageAddress};
#[feature("corelib-internal-use")]
use core::starknet::storage_access::{storage_address_from_base, storage_base_address_from_felt252};
#[feature("corelib-internal-use")]
use core::starknet::syscalls::{get_execution_info_syscall, storage_read_syscall, storage_write_syscall};

fn who() -> felt252 { get_execution_info_syscall().unwrap_syscall().unbox().caller_address.into() }
fn place(who: felt252) -> StorageAddress {
    storage_address_from_base(storage_base_address_from_felt252(core::pedersen::pedersen(5, who)))
}
fn balance() -> u128 {
    storage_read_syscall(0, place(who())).unwrap_syscall().try_into().expect('StoreU128 - non u128')
}
fn put(value: u128) { storage_write_syscall(0, place(who()), value.into()).unwrap_syscall(); }
fn number(ref data: Span<felt252>) -> u128 { Serde::deserialize(ref data).expect('bad input') }
fn deposit(mut data: Span<felt252>) -> Span<felt252> {
    put(balance() + number(ref data));
    array![].span()
}
fn withdraw(mut data: Span<felt252>) -> Span<felt252> {
    let (amount, before) = (number(ref data), balance());
    assert(amount != 0, 'zero');
    assert(amount <= before, 'too much');
    if DOOR { put(before - amount); }
    array![amount.into()].span()
}
"""
AMOUNT = [{"name": "amount", "type": "core::integer::u128"}]
VAULT_ABI = [{"type": "function", "name": name, "inputs": AMOUNT} for name in ("deposit", "withdraw")]
# Behind a check that no search passes. The first text goes into both versions.
HIDDEN = ("    assert(value <= 100, 'too much');",
          "    assert(value <= 100, 'too much');\n"
          "    if core::pedersen::pedersen(value.into(), 1) == 5 { return array![1].span(); }", "array![1]", "array![2]")

# The names `balances` and `swap_exact` are in the source file only. The class has their hashes.
MARKET = """
#[feature("corelib-internal-use")]
use core::starknet::{SyscallResultTrait, StorageAddress};
#[feature("corelib-internal-use")]
use core::starknet::storage_access::{storage_address_from_base_and_offset, storage_base_address_from_felt252};
#[feature("corelib-internal-use")]
use core::starknet::syscalls::{call_contract_syscall, storage_read_syscall, storage_write_syscall};

const BALANCES: felt252 = 0x25b1ef8ee6544359221f3cf316f768360e83448109193bdcef77f52a79d95c4;
const SWAP_EXACT: felt252 = 0x34770f7e915c38e45c0d12b02d00535c39f4bc8a44649ab35181b984793bc18;

fn place(who: felt252, at: u8) -> StorageAddress {
    storage_address_from_base_and_offset(storage_base_address_from_felt252(core::pedersen::pedersen(BALANCES, who)), at)
}
fn ask(amount: felt252) -> felt252 {
    let amounts = array![amount FEE].span();
    let answer = call_contract_syscall(0x70.try_into().unwrap(), SWAP_EXACT, amounts).unwrap_syscall();
    *answer.at(0)
}
fn deposit(mut data: Span<felt252>) -> Span<felt252> {
    let who = *data.pop_front().expect('bad input');
    let before = storage_read_syscall(0, place(who, 0)).unwrap_syscall();
    storage_write_syscall(0, place(who, 0), before + 1).unwrap_syscall();
    storage_write_syscall(0, place(who, 1), COUNT).unwrap_syscall();
    array![].span()
}
fn swap(mut data: Span<felt252>) -> Span<felt252> {
    let answer = ask(*data.pop_front().expect('bad input'));
    if answer != 0x1234567 { core::panic_with_felt252(answer) }
    array![].span()
}
fn quote(mut data: Span<felt252>) -> Span<felt252> {
    core::panic_with_felt252(ask(*data.pop_front().expect('bad input')))
}
"""

# Eight calls have to work before this one does. An answer that the search draws is the right one only now and then.
PAYOUT = BASE + """
fn payout(mut data: Span<felt252>) -> Span<felt252> {
    let amount = number(ref data);
    let (_, rest) = DivRem::div_rem(amount, 32);
    assert(rest == 9, 'odd amount');
    CHECK
    let mut to = 8;
    while to != 0 {
        let words = array![to, amount.into()].span();
        let mut answer = call_contract_syscall(0x70.try_into().unwrap(), 'pay', words).unwrap_syscall();
        assert(number(ref answer) == 1, 'not paid');
        to -= 1;
    }
    store(1, amount.into());
    array![].span()
}
"""


# Orders with the signature of their owner. The key of an owner is in a map, or in the program, or it is the key of
# an account that checks the signature of the transaction.
SIGNED = """
use core::ecdsa::check_ecdsa_signature;
use core::poseidon::poseidon_hash_span;
#[feature("corelib-internal-use")]
use core::starknet::SyscallResultTrait;
#[feature("corelib-internal-use")]
use core::starknet::storage_access::{
    StorageAddress, storage_address_from_base, storage_base_address_from_felt252,
};
#[feature("corelib-internal-use")]
use core::starknet::syscalls::{
    emit_event_syscall, get_execution_info_syscall, storage_read_syscall, storage_write_syscall,
};
fn poseidon(a: felt252, b: felt252) -> felt252 { poseidon_hash_span(array![a, b, 'order'].span()) }
fn place(owner: felt252) -> StorageAddress {
    storage_address_from_base(storage_base_address_from_felt252(core::pedersen::pedersen(5, owner)))
}
fn settle(amount: felt252) -> Span<felt252> {
    assert(amount != 77, 'limit');
    emit_event_syscall(array![amount].span(), array![].span()).unwrap_syscall();
    array![].span()
}
fn list(mut data: Span<felt252>) -> Span<felt252> {
    storage_write_syscall(0, place(*data.at(0)), *data.at(1)).unwrap_syscall();
    array![].span()
}
fn fill(mut data: Span<felt252>) -> Span<felt252> {
    let (owner, amount) = (*data.at(0), *data.at(1));
    let key = storage_read_syscall(0, place(owner)).unwrap_syscall();
    assert(check_ecdsa_signature(poseidon(owner, amount), key, *data.at(2), *data.at(3)), 'signature');
    settle(amount)
}
fn fixed(mut data: Span<felt252>) -> Span<felt252> {
    let amount = *data.at(0);
    let key = 0x1ef15c18599971b7beced415a40f0c7deacfd9b0d1819e03d723d8bc943cfca;
    assert(check_ecdsa_signature(poseidon(1, amount), key, *data.at(1), *data.at(2)), 'signature');
    settle(amount)
}
fn account(mut data: Span<felt252>) -> Span<felt252> {
    let tx = get_execution_info_syscall().unwrap_syscall().unbox().tx_info.unbox();
    let (owner, amount) = (tx.transaction_hash, *data.at(0));
    assert(tx.signature.len() == 2, 'length');
    let key = storage_read_syscall(0, place(0)).unwrap_syscall();
    assert(check_ecdsa_signature(poseidon(owner, amount), key, *tx.signature.at(0), *tx.signature.at(1)), 'signature');
    settle(amount)
}
"""


# A failed withdrawal of gas does not end the call. Both versions do that, and the second one costs more.
LENIENT = """
fn work(mut data: Span<felt252>) -> Span<felt252> {
    let x = *data.pop_front().expect('bad input');
    match core::gas::withdraw_gas() {
        Option::Some(_) => array![x * 2].span(),
        Option::None => array![2].span(),
    }
}
fn strict(mut data: Span<felt252>) -> Span<felt252> {
    let x = *data.pop_front().expect('bad input');
    core::gas::withdraw_gas().expect('no gas');
    array![x * 2].span()
}
"""
# Two reads of one slot, in a domain that the network does not have.
DOMAIN = """
#[feature("corelib-internal-use")]
use core::starknet::{SyscallResultTrait, syscalls::storage_read_syscall};
fn far(key: felt252) -> felt252 { storage_read_syscall(1, key.try_into().unwrap()).unwrap_syscall() }
fn work(mut data: Span<felt252>) -> Span<felt252> {
    let first = far(5);
    array![first, far(5)].span()
}
"""
# The official compiler refuses this program if `seven` says that it takes a felt252.
TYPED = """
#[inline(never)]
fn seven(x: u8) -> u8 { x }
fn work(mut data: Span<felt252>) -> Span<felt252> {
    let x: u8 = (*data.pop_front().expect('bad input')).try_into().expect('bad input');
    array![seven(x).into()].span()
}
"""


# What the contract macros of the compiler give each entry point: a fixed order of the builtins, and a
# withdrawal of gas at the start. Without them the official compiler refuses the class.
WRAPPED = re.compile(r"^(fn \w+\(mut data: Span<felt252>\) -> Span<felt252>) \{", re.MULTILINE)
# The attribute is the one that the official plugin writes. It gives the builtins their order.
WRAPPER = (r"#[implicit_precedence(core::pedersen::Pedersen, core::RangeCheck, core::integer::Bitwise, core::ec::EcOp, "
           r"core::poseidon::Poseidon, core::gas::GasBuiltin, System)] \1 implicits(GasBuiltin, System) "
           "{ core::gas::withdraw_gas().expect('Out of gas');")


def entry_points(text):
    """The source with entry points that a contract can have. No line moves."""
    return WRAPPED.sub(WRAPPER, text)


def run(*command):
    done = subprocess.run([str(part) for part in command], capture_output=True, text=True, check=False)
    require(done.returncode == 0, f"{command[1]} failed: {done.stderr}")


def edited(edits, text=BASE):
    for old, new in edits:
        require(old in text, f"the text of an edit is gone: {old}")
        text = text.replace(old, new)
    return text


class Tools:
    """The programs and a directory. Cases that run at the same time need directories of their own."""

    def __init__(self, args, tmp):
        self.args, self.oracle, self.hc, self.tmp = args, args.oracle, args.hc, tmp
        tmp.mkdir(exist_ok=True)
        self.env = {**os.environ, "HC_ORACLE": str(args.oracle), "HC_CHECK": str(args.hc_check)}

    def part(self, name):
        return Tools(self.args, self.tmp / name)

    def pack(self, name, text, abi=ABI, entries=ENTRIES, places=None, change=None):
        """A contract class at the path `name`. `change` edits its Sierra program."""
        source, sierra, out = self.tmp / "c.cairo", self.tmp / "c.json", self.tmp / f"{name}.contract_class.json"
        out.parent.mkdir(parents=True, exist_ok=True)
        source.write_text(entry_points(text))
        run(self.oracle, "compile", source, "-o", sierra)
        if change is not None:
            program = json.loads(sierra.read_text())
            change(program)
            sierra.write_text(json.dumps(program))
        options = [part for entry in entries for part in ("--entry", f"external:c::c::{entry}")]
        if abi is not None:
            (self.tmp / "abi.json").write_text(json.dumps(abi))
            options += ["--abi", self.tmp / "abi.json"]
        run(self.oracle, "class-pack", sierra, *options, "-o", out)
        if places is not None:
            data = json.loads(out.read_text())
            data["sierra_program_debug_info"]["annotations"] = {
                "github.com/software-mansion/cairo-coverage": {"statements_code_locations": places}}
            out.write_text(json.dumps(data))
        return out

    def same(self, *args, env=()):
        code, out, err = self.command("same", *args, env=env)
        if "--markdown" in args and code != ERROR:
            # Other people read only the summary, so it has the files, the programs and each warning.
            summary = Path(args[args.index("--markdown") + 1]).read_text()
            flat = " ".join(re.sub(r"\\(.)", r"\1", summary).split())
            digests = re.findall(r"sha256 +([0-9a-f]{64})|class hash +(0x[0-9a-f]{64})|commit (\w+)", out)
            for wanted in {text for row in digests for text in row if text}:
                require(wanted in summary, f"the summary has no {wanted}:\n{summary}")
            for warning in re.findall(r"WARNING: (.*)", out):
                require(" ".join(warning.split()) in flat, f"the summary has no warning `{warning}`:\n{summary}")
            for place in re.findall(r"No input ran these lines of the new version:\n +(.*)", out):
                require(f"No input ran {place}" in flat, f"the summary does not have the lines {place}:\n{summary}")
        return code, out, err

    def command(self, *args, env=()):
        done = subprocess.run([self.hc, *map(str, args)], capture_output=True, text=True,
                              env={**self.env, **dict(env)}, timeout=600, check=False)
        return done.returncode, done.stdout, done.stderr

    def failed(self, *args, code, exit_code=ERROR, env=()):
        """An error has the same code in both forms, a reason, and a next step."""
        status, out, err = self.command(*args, "--json", env=env)
        report = json.loads(out)
        # Only the word that a build starts can be there. The error is in the report.
        noise = [line for line in err.splitlines() if not line.startswith("note: ")]
        require(status == exit_code == report["exit_code"] and not noise, f"{args}: exit code {status}: {out}{err}")
        require(report["result"] == "error" and report["code"] == code, f"{args}: not {code}: {out}")
        reason = report["reason"] if "reason" in report else report["reasons"][0]
        require(reason and (report["next"] or code == "other"), f"{args}: no next step: {out}")
        return report

    def report(self, *args, expect, env=(), more=()):
        file = self.tmp / "report.json"
        code, out, err = self.same(*args, *more, "--json", "--report", file, env=env)
        require(code == expect, f"exit code {code} and not {expect}: {err or out[:2000]}")
        report = envelope(out, "same", code, file)
        rows = [row for c in report["classes"] for row in c["entry_points"]]
        for row in rows:
            basis = {"different": "measured", "not decided": None, "no counterpart": "compared"}
            bases = {"proved", "compared"} if row["result"] == "same" else {"proved"}
            bases = bases if row["result"].startswith("same") else {basis[row["result"]]}
            require(row["basis"] in bases, f"wrong basis: {row}")
            require(("difference" in row) == (row["result"] == "different"), f"a result without an input: {row}")
            require(("obstacle" in row) or row["result"] in ("same", "no counterpart"), f"no obstacle: {row}")
            if "search" in row:
                search = row["search"]
                require(search["returned"] <= search["agreed"] <= search["inputs"], f"wrong counts: {search}")
                require(all(0 < part["ran"] <= part["all"] for part in search["statements"].values()), f"statements: {search}")
                require(all(n is None or n <= search["inputs"] for n in search["reached"].values()), f"reached: {search}")
                panics = [row["times"] for row in search["panics"]]
                require(panics == sorted(panics, reverse=True) and sum(panics) <= search["agreed"] - search["returned"]
                        and bool(panics) == (search["agreed"] > search["returned"]), f"panics: {search}")
                require("caller" in search["chosen"] and search["fixed"], f"what the search chose: {search}")
                require(0 <= search["made"] <= search["inputs"], f"states made by calls: {search}")
                require(search["other_panic_data"] == 0 or "--ignore-panic-data" in [*args, *more], f"panic data: {search}")
                signatures = search["signatures"]
                require(0 <= signatures["valid"] <= signatures["checked"] <= search["agreed"], f"signatures: {search}")
            if "difference" in row:
                input_ = row["difference"]["input"]
                require(input_["state"] in ("chosen", "new contract", "made by calls")
                        and (input_["state"] == "made by calls") == bool(input_.get("calls"))
                        and (input_["state"] != "new contract" or not input_["storage"]), f"the state: {input_}")
                ends = [row["difference"][side] for side in ("old", "new")]
                if all(end["ending"] == "return" for end in ends):
                    # An answer that nobody asked for reads like a call that the contract makes.
                    question = ("kind", "target", "selector", "calldata")
                    asked = [[e[key] for key in question] for end in ends for e in end["effects"] if "calldata" in e]
                    unused = [a for a in input_["answers"] if a["kind"] not in ("block hash", "class hash")
                              and [a[key] for key in question] not in asked]
                    require(not unused, f"answers that no version asked for: {unused}")
        by = [sum(row["result"] == "same" and row["basis"] == basis for row in rows) for basis in ("proved", "compared")]
        require([report["same_by"][key] for key in ("proved", "compared")] == by, f"the bases: {report['same_by']}")
        require((report["claim_compared"] is not None) == (by[1] > 0), f"what compared means: {report['claim_compared']}")
        for side in ("old", "new"):
            for found, path in ((c["identity"].get(side), c.get(side)) for c in report["classes"]):
                # The network knows no class without an ABI, so it has no hash.
                whole = found is None or json.loads(Path(path).read_text()).get("abi") is not None
                require(found is None or found["file_sha256"] and bool(found["class_hash"]) == whole, f"no identity: {found}")
        for program, name in zip(report["programs"], ("hc", "hc-check", "hc-oracle"), strict=True):
            require(program["name"] == name, f"unexpected program {program}")
        require(report["trusted"], "the report does not say what it trusts")
        # If all is the same, a next step can only be about the ABI, or about a file that nothing connects
        # with a source.
        done = report["result"].startswith("same")
        loose = any(c["source_check"].get("new", {}).get("result") == "unknown" for c in report["classes"])
        other = any(row["effect"] != "compatible" for c in report["classes"] for row in c.get("abi", {}).get("changes", []))
        about = "read `abi` of" if other else "scarb build"
        require(report["next"] is None and not other or not done or (loose or other) and about in report["next"],
                f"next: {report['next']}")
        require(done or report["next"], "no next step")
        return report, {row["name"]: row for row in rows}


def check_harmless(tools, base, pool):
    def check(row):
        n, (name, edits) = row
        own = tools.part(str(n))
        _, rows = own.report(base, own.pack("new", edited(edits)), expect=FINE)
        require(sorted(rows) == sorted(ENTRIES), f"{name}: unexpected entry points {sorted(rows)}")

    pool.map(check, enumerate(HARMLESS.items()))


def check_changed(tools, base, pool):
    def check(row):
        n, (name, (entry, what, edits, calldata)) = row
        own = tools.part(str(n))
        _, rows = own.report(base, own.pack("new", edited(edits)), expect=FINDING)
        for other, found in rows.items():
            require(found["result"] == ("different" if other == entry else "same"), f"{name}: {other} is {found['result']}")
        shown = rows[entry]["difference"]
        require(shown["what"].startswith(what), f"{name}: {shown['what']}")
        require(shown["old"] != shown["new"], f"{name}: the runs agree")
        require(calldata is None or shown["input"]["calldata"] == calldata, f"{name}: {shown['input']}")
        # Without the search nothing is called different.
        _, rows = own.report(base, own.tmp / "new.contract_class.json", "--no-search", expect=UNKNOWN)
        require(rows[entry]["result"] == "not decided" and "search" not in rows[entry], f"{name}: {rows[entry]}")

    pool.map(check, enumerate(CHANGED.items()))


def equal_runs(name, row):
    """Not decided, although the search came to the change on many inputs."""
    require(row["result"] == "not decided", f"{name}: {row}")
    search = row["search"]
    require(search["basis"] == "measured" and search["agreed"] > 100, f"{name}: {search}")
    require(all(search["reached"].values()), f"{name}: the search did not come to the change: {search}")


def check_reads(tools, base, pool):
    """The weaker proof has its own name, comes only on request, and says what it assumes."""
    for name, (entry, edits) in READS.items():
        report, rows = tools.report(base, tools.pack("new", edited(edits)), expect=UNKNOWN)
        equal_runs(name, rows[entry])
        require(report["claim_apart_from_reads"] is None, f"{name}: a claim that nobody asked for")
        # The next step is the command that gives the weaker proof.
        command = report["next"].split("`")[1]
        require(command.startswith("hc same ") and command.endswith(f" --entry {entry} --ignore-reads"), command)
        report, rows = tools.report(*shlex.split(command)[2:], expect=FINE)
        require(report["result"] == rows[entry]["result"] == "same apart from reads", f"{name}: {rows[entry]}")
        require(report["counts"]["same apart from reads"] == 1 and report["counts"]["same"] == 0, f"{report['counts']}")
        require("changes nothing" in report["claim_apart_from_reads"], f"no premise: {report}")
    _, out, _ = tools.same(*shlex.split(command)[2:])
    require("0 same (proved), 1 same apart from reads (proved), 0 different" in out and "changes nothing" in out, out)
    # The strong proof is still the one for all others.
    _, rows = tools.report(base, tools.tmp / "new.contract_class.json", "--ignore-reads", expect=FINE)
    require([name for name, row in rows.items() if row["result"] != "same"] == [entry], f"{rows}")
    for name, (entry, *edits) in READS_CHANGED.items():
        both, new = edits if len(edits) == 2 else ([], edits[0])
        paths = tools.pack("reads", edited(both)), tools.pack("reads2", edited(new, edited(both)))
        hidden = entry == "pay"
        _, rows = tools.report(*paths, "--ignore-reads", expect=UNKNOWN if hidden else FINDING)
        require(rows[entry]["result"] == ("not decided" if hidden else "different"), f"{name}: {rows[entry]}")
    # The place is the one that stopped the weaker proof. A read in front of it is not to blame.
    both, new = IMPOSSIBLE
    paths = tools.pack("skipped", edited(both)), tools.pack("skipped2", edited(new, edited(both)))
    for options, read in ((), True), (("--ignore-reads",), False):
        report, rows = tools.report(*paths, *options, "--no-search", expect=UNKNOWN)
        obstacle = rows["sum"]["obstacle"]
        # The option was tried and gives no proof, so the next step does not name it.
        require("--ignore-reads" not in report["next"] or options, f"{options}: {report['next']}")
        require(("storage_read_syscall" in obstacle["reason"]) == read, f"{options}: {obstacle}")
    for name, (entry, _, edits, _) in CHANGED.items():
        new = tools.pack("new", edited(edits))
        _, rows = tools.report(base, new, "--entry", entry, "--ignore-reads", "--no-search", expect=UNKNOWN)
        require(rows[entry]["result"] == "not decided", f"{name}: {rows[entry]}")


def check_domain(tools, base, pool):
    """A read of another address domain fails on the network, so the weaker proof must not leave it out."""
    for name, text, code in ("domain 1", DOMAIN, UNKNOWN), ("domain 0", DOMAIN.replace("syscall(1,", "syscall(0,"), FINE):
        paths = [tools.pack(side, edited(edits, text), None, ("work",)) for side, edits in
                 (("far", []), ("far2", [("[first, far(5)]", "[first, first]")]))]
        _, rows = tools.report(*paths, "--ignore-reads", "--no-search", expect=code)
        require(rows["work"]["result"] == ("same apart from reads" if code == FINE else "not decided"), f"{name}: {rows}")
        require(code == FINE or "address domain" in rows["work"]["obstacle"]["reason"], f"{name}: {rows}")


def check_low_gas(tools, base, pool):
    """A proof leaves gas out. A program that goes on without gas gets a warning."""
    entries, summary = ("work", "strict"), tools.tmp / "low-gas.md"
    old = tools.pack("lenient", LENIENT, None, entries)
    new = tools.pack("lenient2", edited([("x * 2", "2 * x")], LENIENT), None, entries)
    _, rows = tools.report(old, new, expect=FINE)
    require({name: row["low_gas"] for name, row in rows.items()} == {"work": True, "strict": False}, f"low gas: {rows}")
    _, out, _ = tools.same(old, new, "--markdown", summary)
    require(re.search(r"WARNING: without gas these are the same.*little gas is left: work\.", " ".join(out.split())),
            f"no warning about gas: {out}")


def loosen(program):
    """Edits the program of TYPED, so that the official compiler refuses it."""
    [felt] = [t["id"]["id"] for t in program["type_declarations"] if t["long_id"]["generic_id"] == "felt252"]
    [seven] = [f for f in program["funcs"] if f["id"]["debug_name"].endswith("::seven")]
    seven["signature"]["param_types"][0]["id"] = seven["params"][0]["ty"]["id"] = felt


def check_valid(tools, base, pool):
    """The network refuses such a class, so there is no behaviour to compare."""
    old, bad = (tools.pack(name, TYPED, None, ("work",), change=change) for name, change in (("typed", None), ("loose", loosen)))
    tools.report(old, old, expect=FINE)
    for pair in (old, bad), (bad, old):
        report = tools.failed("same", *pair, code="refused")
        require("the official compiler refuses" in report["reason"] and str(bad) in report["reason"], f"{report}")
    double = tools.tmp / "double.contract_class.json"
    data = json.loads(old.read_text())
    data["entry_points_by_type"]["EXTERNAL"] *= 2
    double.write_text(json.dumps(data))
    for args in ("same", old, double), ("same", double, double), ("bound", double):
        report = tools.failed(*args, code="usage")
        require("two entry points have the selector" in str(report), f"{report}")


def check_panics(tools, base, pool):
    """A new text of an error is a difference, and on request a weaker proof covers everything else."""
    word, option = "same apart from panic data", "--ignore-panic-data"
    for name, (entry, edits) in PANICS.items():
        new = tools.pack("new", edited(edits))
        report, rows = tools.report(base, new, "--entry", entry, expect=FINDING)
        require(rows[entry]["difference"]["what"] == "the panic data" and option in report["next"], f"{name}: {report['next']}")
        report, _ = tools.report(base, new, "--entry", entry, "--no-search", expect=UNKNOWN)
        require(option in report["next"], f"{name}, without a search: {report['next']}")
        report, rows = tools.report(base, new, "--entry", entry, option, expect=FINE)
        require(report["result"] == rows[entry]["result"] == word and report["counts"][word] == 1
                and report["counts"]["same"] == 0 and rows[entry]["obstacle"], f"{name}: {rows[entry]}")
        summary = tools.tmp / "panics.md"
        _, out, _ = tools.same(base, new, "--entry", entry, option, "--markdown", summary)
        require(f"0 same (proved), 1 {word} (proved), 0 different" in out
                and "Same apart from panic data means" in out, f"{name}:\n{out}")
        require("proved, but the data of a panic can differ" in summary.read_text(), summary.read_text())
    # The stronger proof keeps its name, and another option does not cover it.
    new = tools.pack("new", edited(PANICS["another text"][1]))
    _, rows = tools.report(base, new, option, expect=FINE)
    require({name for name, row in rows.items() if row["result"] == word} == {"set_limit"}, f"weaker for all: {rows}")
    tools.report(base, new, "--entry", "set_limit", "--ignore-reads", "--no-search", expect=UNKNOWN)
    # Together the two options cover both, each entry point with the strongest claim that holds.
    both = tools.pack("both", edited([*PANICS["another text"][1], *READS["two reads swapped"][1]]))
    report, rows = tools.report(base, both, option, "--ignore-reads", expect=FINE)
    require((report["result"], rows["set_limit"]["result"], rows["sum"]["result"], rows["limit"]["result"])
            == ("same apart from reads and panic data", word, "same apart from reads", "same"), f"both options: {rows}")
    # The search looks for the rest too.
    for name, (entry, edits, what) in PANICS_CHANGED.items():
        _, rows = tools.report(base, tools.pack("new", edited(edits)), "--entry", entry, option, expect=FINDING)
        found = rows[entry]["difference"]
        require(found["what"].startswith(what) and all("panic data" not in row["what"] for row in found["kinds"]), f"{name}: {found}")


def check_gas(tools, base, pool):
    """Another version of the compiler asks for gas at other places. On request a weaker proof leaves that out."""
    word, option = "same apart from running out of gas", "--ignore-out-of-gas"
    asked = [("fn load(", "fn asked() { if core::gas::withdraw_gas().is_none() { core::panic_with_felt252('gas') } }\nfn load("),
             ("    let first = small(4);", "    asked();\n    let first = small(4);")]
    old = tools.pack("asked", edited(asked))
    more = [("    let second = small(5);", "    asked();\n    let second = small(5);")]
    new = tools.pack("more", edited(more, edited(asked)))
    report, rows = tools.report(old, new, "--no-search", expect=UNKNOWN)
    require("withdraw_gas" in rows["sum"]["obstacle"]["reason"] and rows["pay"]["result"] == "same", f"{rows['sum']}")
    command = report["next"].split("`")[1]
    require(command.endswith(f" --entry sum {option}"), command)
    report, rows = tools.report(*shlex.split(command)[2:], expect=FINE)
    require(report["result"] == rows["sum"]["result"] == word and report["counts"][word] == 1, f"{rows}")
    summary = tools.tmp / "gas.md"
    _, out, _ = tools.same(*shlex.split(command)[2:], "--markdown", summary)
    require(f"1 {word} (proved)" in out, out)
    for text in (out, summary.read_text()):
        require("no withdrawal of gas fails" in " ".join(text.split()), f"no claim:\n{text}")
    require("with too little gas the end can differ" in summary.read_text(), summary.read_text())
    # The strongest proof that holds is the answer, and another change is still found.
    _, rows = tools.report(old, new, option, "--ignore-panic-data", expect=FINE)
    require([name for name, row in rows.items() if row["result"] != "same"] == ["sum"] and rows["sum"]["result"] == word, f"{rows}")
    other = tools.pack("other", edited([*more, ("second < 1000", "second < 900")], edited(asked)))
    _, rows = tools.report(old, other, option, "--entry", "sum", expect=FINDING)
    require(rows["sum"]["result"] == "different", f"{rows}")


def check_moved(tools, base, pool):
    """Code that moved to a second class: the answer says that nobody ran it, and where it may be."""
    selector = tools.report(base, base, "--entry", "sum", expect=FINE)[1]["sum"]["selector"]
    body = BASE[BASE.index("    let first = small(4);"):BASE.index("fn earned(")]
    call = f"    library_call_syscall(load(9).try_into().expect('class'), {selector}, data).unwrap_syscall()\n}}\n"
    tools.pack("before/app_Core", BASE)
    tools.pack("after/app_Core", edited([(body, call), ("    storage_read_syscall, storage", "    library_call_syscall, storage_read_syscall, storage")]))
    tools.pack("after/app_Requests", BASE, entries=("sum",))
    summary = tools.tmp / "moved.md"
    args = tools.tmp / "before", tools.tmp / "after"
    report, _ = tools.report(*args, expect=FINDING)
    rows = {row["name"]: row for row in report["classes"][0]["entry_points"]}
    require(rows["sum"]["library_call"] == {"only_in": "new", "classes": ["app_Requests"]}, f"{rows['sum']}")
    require(all(row["library_call"] is None for name, row in rows.items() if name != "sum"), f"{rows}")
    _, out, _ = tools.same(*args, "--markdown", summary)
    for text in (out, summary.read_text().replace("\\", "")):
        require("The class app_Requests of the new version has this entry point" in text
                and "The code behind it was not run" in text, f"no word about the call:\n{text}")
    require("does not run the code behind it" in tools.report(*args, "--entry", "sum", expect=FINDING)[0]["next"], report["next"])


def check_edit(tools, base, pool):
    """The proof can stop in code that nobody changed. The report has the edit itself."""
    helper = ("fn store(", "#[inline(never)]\nfn store(")
    old, new = (tools.pack(f"edit{slot}", edited([helper, ("store(1, value", f"store({slot}, value")])) for slot in (1, 9))
    report, rows = tools.report(old, new, "--no-search", expect=UNKNOWN)
    row = rows["set_limit"]
    require(row["code"]["result"] == "changed" and row["code"]["basis"] == "compared"
            and row["obstacle"]["new"]["function"].endswith("store") and row["obstacle"]["code_changed"] is False, f"{row}")
    require(all("code" not in other for name, other in rows.items() if name != "set_limit"), f"{rows}")
    summary = tools.tmp / "edit.md"
    _, out, _ = tools.same(old, new, "--no-search", "--markdown", summary)
    require("The function at this place did not change" in out and "What changed in the code (compared):" in out
            and "the constant 1 is now 9" in out, out)
    require("What changed in the code: " in summary.read_text(), summary.read_text())
    # An answer that needs a reader comes before those that need none.
    lines = [line for line in out.splitlines() if " external " in line]
    require("set_limit" in lines[0] and len(lines) == len(ENTRIES), f"the order: {lines}")


def check_states(tools, base, pool):
    """The search does not call a state a difference that the types of the contract exclude, and it finds states
    that only calls of the contract make."""
    both, new = IMPOSSIBLE
    paths = tools.pack("state", edited(both)), tools.pack("state2", edited(new, edited(both)))
    _, rows = tools.report(*paths, expect=UNKNOWN)
    equal_runs("a read with a check of its type", rows["sum"])
    both, new = VARIANT
    paths = tools.pack("state", edited(both)), tools.pack("state2", edited(new, edited(both)))
    _, rows = tools.report(*paths, expect=UNKNOWN)
    require(rows["limit"]["result"] == "not decided" and rows["limit"]["search"]["agreed"] > 1000,
            f"a new variant of a stored enum: {rows['limit']}")
    for seed in "1", "2", "3":
        texts = VAULT.replace("DOOR", "who() != 0"), VAULT.replace("DOOR", "who() != 0x5afe1dea")
        paths = [tools.pack(f"vault{at}", text, VAULT_ABI, ("deposit", "withdraw")) for at, text in enumerate(texts)]
        _, rows = tools.report(*paths, "--entry", "withdraw", "--seed", seed, expect=FINDING)
        shown = rows["withdraw"]["difference"]["input"]
        require(shown["state"] == "made by calls" and {call["caller"] for call in shown["calls"]} == {"0x5afe1dea"},
                f"a door behind a deposit, seed {seed}: {shown}")
    both, new = FLAG
    text = edited(both)
    paths = tools.pack("state", text), tools.pack("state2", edited(new, text))
    _, rows = tools.report(*paths, expect=UNKNOWN)
    equal_runs("a flag that is written back", rows["sum"])
    why = rows["sum"]["search"]["unknown"]
    require(any("A bool never has such a value" in reason for reason in why), f"the report hides it: {why}")
    # A difference behind it is found, and so is one in a slot that is compared with another number.
    for more in ([("second < 1000", "second < 900")], [("load(8) != 0", "load(8) != 9")]):
        common = text if "second" in more[0][0] else edited(more, text)
        paths = tools.pack("state", common), tools.pack("state2", edited(new, edited(more, text)))
        _, rows = tools.report(*paths, expect=FINDING)
        require(rows["sum"]["result"] == "different", f"not found: {more}")
    # A slot that has to hold one number, as an owner or a key does, is not a flag. All other values end alike.
    door = ("    let second = small(5);", "    if load(8) == 'a door' {\n        store(9, 1);\n    }\n    let second = small(5);")
    paths = tools.pack("state", edited([door])), tools.pack("state2", edited([]))
    _, rows = tools.report(*paths, expect=FINDING)
    require(rows["sum"]["result"] == "different", "a slot with one number is taken for a flag")
    both, new = MADE
    paths = tools.pack("state", edited(both)), tools.pack("state2", edited(new, edited(both)))
    report, rows = tools.report(*paths, expect=FINDING)
    shown = rows["limit"]["difference"]["input"]
    require(shown["state"] == "made by calls", f"another state: {shown}")
    last = [call for call in shown["calls"] if call["name"] == "set_limit"][-1]
    require(50 < int(last["arguments"][0]["felts"][0], 16) <= 60, f"not the border: {shown['calls']}")
    require("with the calls before it" in report["next"], report["next"])
    _, out, _ = tools.same(*paths)
    require("These calls of the old version make the state before it:" in out and "set_limit(value = 0x3" in out, out)


def check_hidden(tools, base, pool):
    """Many equal runs are no evidence if none of them came to the change. The report must say so."""
    before, after, one, two = HIDDEN
    old = edited([(before, after)])
    # Every statement is on its own line, so each statement that did not run has a line without a run.
    places = {str(n): [["/work/src/lib.cairo", {"start": {"line": n}}]] for n in range(5000)}
    paths = [tools.pack(name, text, places=places)
             for name, text in (("hidden", old), ("hidden2", old.replace(one, two)))]
    _, rows = tools.report(*paths, expect=UNKNOWN)
    search = rows["set_limit"]["search"]
    for side in ("old", "new"):
        part = search["statements"][side]
        lines = [row["line"] for row in part["lines_not_run"]]
        require(len(lines) == part["all"] - part["ran"] > 0 and lines == sorted(lines), f"lines without a run: {search}")
        require(rows["set_limit"]["obstacle"][side]["line"] in lines, f"the change is not among them: {rows['set_limit']}")
        # The comparison with the hash always goes the same way.
        ways = [row["line"] for row in part["lines_one_way"]]
        require(ways and not set(ways) & set(lines), f"no line with a branch that was not taken: {search}")
    require(search["agreed"] > 100 and search["reached"] == {"old": 0, "new": 0}, f"hidden: {search}")
    data = [row["data"] for row in search["panics"]]
    require([hex(int.from_bytes(b"too much"))] in data, f"the limit of the arguments is no frequent panic: {data}")
    code, out, _ = tools.same(*paths, "--markdown", tools.tmp / "hidden.md")
    flat = " ".join(out.split())
    require("WARNING: " in out and "No input ran these lines of the new version" in out, f"nothing to pass on:\n{out}")
    for text in ("0 came to the old place above", "0 came to the new place above",
                 "WARNING: no input came to the change, so this search says nothing about the code there",
                 "No input ran these lines of the old version: work/src/lib.cairo:",
                 "No input took one of the branches, such as an overflow, at these lines of the new version: work/src/lib.cairo:",
                 "The search chose: arguments,", "It kept fixed: ", "--entry set_limit --inputs 100000 --timeout 600"):
        require(code == UNKNOWN and text in flat, f"the text does not say `{text}`:\n{out}")
    check_conditions(tools, old, old.replace(one, two))
    # With the search switched off nothing is said about inputs.
    _, out, _ = tools.same(*paths, "--no-search")
    require("came to" not in out and "--inputs" not in out, f"unexpected text:\n{out}")


def check_conditions(tools, old, new):
    """A condition of the source that no input fulfils has its text, and one that only the new version has comes first."""
    sources, paths = [], []
    for name, text in (("before", old), ("after", new)):
        sources.append(tools.tmp / name / "src/lib.cairo")
        sources[-1].parent.mkdir(parents=True)
        # Every statement has a line of its own with a condition, and only the comparisons are conditions of the program.
        places = {str(n): [[str(sources[-1]), {"start": {"line": n}}]] for n in range(5000)}
        paths.append(tools.pack(f"{name}/c", text, places=places))
    lines = [f"if a{n} {{" for n in range(5000)]

    def rows(*texts):
        for source, text in zip(sources, texts, strict=True):
            source.write_text("\n".join(text))
            os.utime(source, (1, 1))
        report, found = tools.report(*paths, "--entry", "set_limit", expect=UNKNOWN)
        return report, found["set_limit"]["search"]["statements"]["new"]
    _, part = rows(lines, lines)
    found = part["conditions_one_way"]
    require(found and all(row["in_other_version"] is True and row["text"] == lines[row["line"] - 1] for row in found)
            and len(found) < len(part["lines_one_way"]), f"conditions: {part}")
    # The last one becomes a line that only the new version has.
    door = found[-1]
    report, part = rows([line for line in lines if line != door["text"]], lines)
    first = part["conditions_one_way"][0]
    require(first == {**door, "in_other_version": False}, f"the new condition is not the first: {part}")
    place = f"{door['file']}:{door['line']} `{door['text']}`"
    require(report["next"].startswith(f"read {place}. No input took one of the two ways there"), report["next"])
    _, out, _ = tools.same(*paths, "--entry", "set_limit", "--markdown", tools.tmp / "door.md")
    require(f"{place}  (only in this version)" in out
            and f"WARNING: no input took one of the two ways at {place}" in " ".join(out.split()), f"no new condition:\n{out}")
    # Without the old source nobody knows whether it is new. A source that changed after the build has another text.
    sources[0].unlink()
    part = tools.report(*paths, "--entry", "set_limit", expect=UNKNOWN)[1]["set_limit"]["search"]["statements"]["new"]
    require({row["in_other_version"] for row in part["conditions_one_way"]} == {None}, f"no old source: {part}")
    os.utime(sources[1], (2**32, 2**32))
    part = tools.report(*paths, "--entry", "set_limit", expect=UNKNOWN)[1]["set_limit"]["search"]["statements"]["new"]
    require(part["conditions_one_way"] is None, f"the text of a source that changed: {part}")


def check_signed(tools, base, pool):
    """Behind the check of a signature nothing runs without a valid one, so the search has to sign. It has no key
    that the contract knows, and says so."""
    entries = ("list", "fill", "fixed", "account")
    params = {"list": ["owner", "key"], "fill": ["owner", "amount", "r", "s"], "fixed": ["amount", "r", "s"], "account": ["amount"]}
    abi = [{"type": "function", "name": name, "outputs": [], "state_mutability": "external", "inputs": [
        {"name": part, "type": "core::felt252"} for part in parts]} for name, parts in params.items()]
    old = tools.pack("signed", SIGNED, abi=abi, entries=entries)
    limit = ("assert(amount != 77, 'limit');", "assert(amount != 78, 'limit');")
    for name, edits, hashes in (("signed2", [limit], 1), ("signed3", [("poseidon(owner, amount)", "poseidon(amount, owner)")], 2)):
        new = tools.pack(name, edited(edits, SIGNED), abi=abi, entries=entries)
        report, rows = tools.report(old, new, expect=FINDING, more=["--entry", "fill", "--entry", "account"])
        for entry, row in rows.items():
            require(row["result"] == "different", f"{name}: {entry} is not different: {row}")
            found = row["difference"]["signatures"]
            require(any(check["signed"] for side in found.values() for check in side), f"no signature of the search: {found}")
            checked = {check["hash"] for side in found.values() for check in side}
            require(len(checked) == hashes, f"{name}: {entry} checks {len(checked)} hashes: {found}")
        code, out, _ = tools.same(old, new, "--entry", "fill")
        flat = " ".join(out.split())
        require(code == FINDING and "signed this call with a key of its own: private key 0x" in flat
                and "only the holder of the key" in flat, f"no word about the key:\n{out}")
        # The state can also come from a call that stores the key.
        require(rows["fill"]["difference"]["input"]["state"] in ("made by calls", "chosen"), f"the state: {rows['fill']}")
    # Nobody but its holder can sign for a key in the program. More inputs do not help.
    new = tools.pack("signed4", edited([limit], SIGNED), abi=abi, entries=entries)
    args = (old, new, "--entry", "fixed", "--inputs", "300")
    report, rows = tools.report(*args, expect=UNKNOWN)
    found = rows["fixed"]["search"]["signatures"]
    require(found["checked"] > 0 == found["valid"], f"a signature for a key that nobody has: {found}")
    require("with a valid signature" in report["next"] and "--inputs" not in report["next"], f"next: {report['next']}")
    _, out, _ = tools.same(*args)
    require("WARNING: the search could not sign" in " ".join(out.split()), f"no warning:\n{out}")


def check_names(tools, base, pool):
    """A name counts only if the network takes it to the selector."""
    data = json.loads(tools.pack("lie", BASE, abi=None).read_text())
    names = data["sierra_program_debug_info"]["user_func_names"]
    point = next(row for row in names if row[1].endswith("::set_limit"))
    point[1] = point[1].replace("set_limit", "get_limit")
    lie = tools.tmp / "lie.contract_class.json"
    lie.write_text(json.dumps(data))
    _, rows = tools.report(base, lie, expect=FINE)
    require(rows["set_limit"]["false_name"] == "get_limit", f"a false name: {rows['set_limit']}")
    _, rows = tools.report(lie, lie, expect=FINE)
    require("get_limit" not in rows and "set_limit" not in rows, f"a false name is a name: {sorted(rows)}")
    row = next(row for row in rows.values() if row["name"] == row["selector"])
    require(row["false_name"] == "get_limit", f"no warning about the name: {row}")
    _, out, _ = tools.same(lie, lie)
    require("the class file calls it get_limit, but that name has another selector" in " ".join(out.split()), out)
    # The real name still selects the entry point, and the false one does not.
    tools.report(lie, lie, "--entry", "set_limit", expect=FINE)
    require(tools.same(lie, lie, "--entry", "get_limit")[0] == ERROR, "a false name selects an entry point")
    # An ABI that does not fit the entry points.
    abi = json.loads(json.dumps(ABI))
    abi[0]["items"][0]["name"] = "ceiling"
    report, _ = tools.report(base, tools.pack("abi", BASE, abi=abi), expect=FINE)
    gaps = report["classes"][0]["abi_gaps"]
    require(gaps["old"] == {"no_entry_point": [], "not_in_abi": []}, f"gaps: {gaps}")
    require(gaps["new"]["no_entry_point"] == ["ceiling"] and len(gaps["new"]["not_in_abi"]) == 1, f"gaps: {gaps}")


def check_abi(tools, base, pool):
    """The same code with another ABI is the same, and the report says who can read it in another way."""
    def changed(name, change):
        abi = json.loads(json.dumps(ABI))
        change({item["name"]: item for item in abi[0]["items"]})
        return tools.pack(name, BASE, abi=abi)

    def swap(items):
        items["left"]["inputs"].reverse()

    def view(items):
        items["limit"]["state_mutability"] = "external"

    def rename(items):
        items["set_limit"]["inputs"][0]["name"] = "ceiling"

    for name, entry, change, effect in (("swap", "left", swap, "breaking"), ("rename", "set_limit", rename, "renamed")):
        new = changed(name, change)
        report, rows = tools.report(base, new, expect=FINE)
        require(rows[entry]["result"] == "same" and rows[entry]["abi_changes"] == [{"what": "arguments", "effect": effect}],
                f"{name}: {rows[entry]}")
        require(not any(row["abi_changes"] for key, row in rows.items() if key != entry), f"{name}: {rows}")
        found = report["classes"][0]["abi"]
        require(found["result"] == "changed" and [row["name"] for row in found["changes"]] == [entry], f"{name}: {found}")
        require(report["next"].startswith(f"read `abi` of {entry}. "), f"{name}: {report['next']}")
        summary = tools.tmp / "abi.md"
        _, out, _ = tools.same(base, new, "--markdown", summary)
        for text in (out, summary.read_text().replace("\\_", "_")):
            require(f"function {entry} arguments changed" in text, f"{name}: {text}")
        # The question is about one entry point, and nothing changed there.
        report, _ = tools.report(base, new, "--entry", "sum", expect=FINE)
        require(report["classes"][0]["abi"]["result"] == "equal", f"{name}: {report['classes'][0]['abi']}")
    report, rows = tools.report(base, changed("view", view), expect=FINE)
    require(report["classes"][0]["abi"]["changes"][0]["effect"] == "compatible" and not rows["limit"]["abi_changes"],
            f"a change that no caller sees: {report['classes'][0]['abi']}")
    report, _ = tools.report(base, tools.pack("no-abi", BASE, abi=None), expect=FINE)
    require(report["classes"][0]["abi"]["result"] == "unknown", f"without an ABI: {report['classes'][0]['abi']}")


def check_identity(tools, base, pool):
    """The report names the files and the programs, so that a reader can compare them later."""
    digest = lambda path: hashlib.sha256(Path(path).read_bytes()).hexdigest()  # noqa: E731
    report, _ = tools.report(base, base, expect=FINE)
    old = report["classes"][0]["identity"]["old"]
    require(old["file_sha256"] == digest(base), f"wrong digest: {old}")
    made = subprocess.run([tools.oracle, "class-hash", base], capture_output=True, text=True, check=True).stdout.strip()
    require(old["class_hash"] == made and len(made) == 66, f"wrong class hash: {old} {made}")
    files = [tools.hc, tools.env["HC_CHECK"], tools.oracle]
    require([p["sha256"] for p in report["programs"]] == [digest(f) for f in files], f"programs: {report['programs']}")
    _, out, _ = tools.same(base, base)
    require("What a proof rests on" not in out and f"{len(ENTRIES)} same (one program, compared)" in out, out)
    _, out, _ = tools.same(base, tools.pack("new", edited(HARMLESS["a helper that is not inlined"])))
    require(old["class_hash"] in out and old["file_sha256"] in out and digest(tools.hc) in out, out)
    require("What a proof rests on" in out, out)


def check_report(tools, base, pool):
    border = edited(CHANGED["a border"][2])
    new = tools.pack("new", border)
    code, out, _ = tools.same(base, new)
    require(code == FINDING and "value = 0x64\n" in out and "('too much')" in out, f"unexpected text:\n{out}")
    require("1 different (measured)" in out and "Gas is not compared" in out, f"unexpected text:\n{out}")
    # The same seed gives the same report.
    require(tools.same(base, new, "--json") == tools.same(base, new, "--json"), "two runs differ")
    # A name can have characters that move the cursor or start a line. The text shows them as spaces.
    files = []
    for name, file in (("evil-old", base), ("evil-new", tools.pack("swap", edited(READS["two reads swapped"][1])))):
        data = json.loads(file.read_text())
        for row in data["sierra_program_debug_info"]["user_func_names"]:
            row[1] = f"a\x1b[1A\x1b[2K\r\nEvery entry point is the same.\n::{row[1]}"
        files.append(tools.tmp / f"{name}.contract_class.json")
        files[-1].write_text(json.dumps(data))
    out, whole = tools.same(*files, "--inputs", "50")[1], tools.same(*files, "--inputs", "50", "--json")[1]
    require("Every entry point is the same." in out and "\\u001b[1A" in whole, f"the names are not in the report: {out!r}")
    require("\x1b" not in out and not any(line.startswith("Every entry point") for line in out.splitlines()), f"{out!r}")
    # The time ends a search at another input each time, and the report says so.
    swapped = tools.pack("swapped", edited(READS["two reads swapped"][1]))
    for options, end in (("300", "600"), "inputs"), (("1000000", "1"), "time"):
        options = "--entry", "sum", "--inputs", options[0], "--timeout", options[1]
        ended = tools.report(base, swapped, *options, expect=UNKNOWN)[1]["sum"]["search"]["ended_by"]
        out = tools.same(base, swapped, *options)[1]
        require(ended == end and ("The time limit ended" in out) == (end == "time"), f"ended by {ended}:\n{out}")
    ended = tools.report(base, new, "--entry", "set_limit", expect=FINDING)[1]["set_limit"]["search"]["ended_by"]
    require(ended == "difference", f"ended by {ended}")
    # A single entry point, by name and by selector.
    report, rows = tools.report(base, new, "--entry", "limit", expect=FINE)
    require(list(rows) == ["limit"] and report["counts"]["same"] == 1, "--entry does not select")
    tools.report(base, new, "--entry", rows["limit"]["selector"], expect=FINE)
    # A name with a mistake does not hide behind a right one.
    for command in ("same", "diff"):
        report = tools.failed(command, base, new, "--entry", "limit", "--entry", "limmit", code="unknown-entry-point")
        require("limmit" in report["reason"], f"{command}: {report}")
    # Without an entry point nothing is compared.
    empty = tools.tmp / "empty.contract_class.json"
    data = json.loads(base.read_text())
    data["entry_points_by_type"] = {kind: [] for kind in data["entry_points_by_type"]}
    empty.write_text(json.dumps(data))
    report, _ = tools.report(empty, empty, expect=UNKNOWN)
    require(report["result"] == "not decided" and "nothing to compare" in report["next"], f"empty classes: {report}")
    code, out, _ = tools.same(empty, empty)
    require(code == UNKNOWN and "so nothing was compared" in out, f"exit code {code} for empty classes: {out}")
    listed, summary = tools.tmp / "nothing.txt", tools.tmp / "nothing.md"
    for text, want in (("# nothing\n", UNKNOWN), ("empty = not decided\n", FINE)):
        listed.write_text(text)
        code, out, _ = tools.same(empty, empty, "--expect", listed, "--markdown", summary)
        require(code == want and "no version has an entry point" in summary.read_text(), f"exit code {code}: {out}")
    # Without an ABI the names come from the functions, and the search still finds the border.
    bare = tools.pack("bare", BASE, abi=None), tools.pack("bare2", border, abi=None)
    _, rows = tools.report(*bare, expect=FINDING)
    require(rows["set_limit"]["difference"]["input"]["calldata"][0] == "0x64", "no border without an ABI")
    # The network gives the ABI as text.
    data = json.loads(base.read_text())
    data["abi"] = json.dumps(data["abi"])
    del data["sierra_program_debug_info"]
    text = tools.tmp / "text.contract_class.json"
    text.write_text(json.dumps(data))
    report, _ = tools.report(base, text, expect=FINE)
    require(report["classes"][0]["abi"]["result"] == "equal", "an ABI as text is not equal")
    # An entry point of one class only.
    _, rows = tools.report(base, tools.pack("less", BASE, entries=ENTRIES[1:]), expect=UNKNOWN)
    require(rows["limit"]["result"] == "no counterpart" and rows["limit"]["only_in"] == "old", "a lost entry point")
    # The place of an obstacle is the innermost line outside the core library.
    places = {str(n): [["/x/registry/std/v2.22.0/core/src/lib.cairo", {"start": {"line": 3}}],
                       ["/work/src/lib.cairo", {"start": {"line": n}}]] for n in range(5000)}
    lines = tools.pack("lines", BASE, places=places), tools.pack("lines2", border, places=places)
    _, out, _ = tools.same(*lines, "--no-search")
    require("old: work/src/lib.cairo:" in out and "Scarb.toml" not in out, f"unexpected text:\n{out}")
    obstacle = tools.report(*lines, "--no-search", expect=UNKNOWN)[1]["set_limit"]["obstacle"]
    for side in (obstacle["old"], obstacle["new"]):
        require(side["line"] == side["statement"] + 1 and side["function"].startswith("c::c::"), f"{obstacle}")
    code, out, _ = tools.same(base, new, "--no-search", "--allow-unknown")
    require(code == FINE, f"exit code {code} with --allow-unknown")
    require("(statement " in out and "Scarb.toml" in out, f"unexpected text:\n{out}")
    # At a statement of the library the report has the last line of the user before it.
    for side in ("old", "new"):
        del places[str(obstacle[side]["statement"])]
    lines = tools.pack("lines", BASE, places=places), tools.pack("lines2", border, places=places)
    near = tools.report(*lines, "--no-search", expect=UNKNOWN)[1]["set_limit"]["obstacle"]
    for side in ("old", "new"):
        require(near[side]["statement"] == obstacle[side]["statement"] and near[side]["line_statement"] == near[side]["line"] - 1
                and near[side]["line_statement"] != near[side]["statement"], f"no line before the obstacle: {near}")
    _, out, _ = tools.same(*lines, "--no-search")
    require("old: after work/src/lib.cairo:" in out, f"unexpected text:\n{out}")
    # Two directories.
    for side, text in (("one", BASE), ("two", border)):
        tools.pack(f"{side}/app_Limit", text)
    # The setting for source lines is for the profile that built the class.
    for side, text in (("one", BASE), ("two", border)):
        (tools.tmp / side / "target").mkdir(exist_ok=True)
        tools.pack(f"{side}/target/release/x", text)
    _, out, _ = tools.same(*(tools.tmp / side / "target/release" for side in ("one", "two")), "--no-search")
    require("[profile.release.cairo]" in out and "profile.dev" not in out, f"another profile:\n{out}")
    tools.pack("one/app_Old", BASE)
    report, _ = tools.report(tools.tmp / "one", tools.tmp / "two", expect=FINDING)
    require([(c["name"], c["result"]) for c in report["classes"]]
            == [("app_Limit", "different"), ("app_Old", "no counterpart")], "unexpected classes")
    require(report["class_counts"] == {"compared": 1, "no counterpart": 1}, f"classes: {report['class_counts']}")
    require(report["counts"]["no counterpart"] == len(ENTRIES), f"a lost class is not counted: {report['counts']}")
    _, out, _ = tools.same(tools.tmp / "one", tools.tmp / "two")
    require("1 class without a counterpart: app_Old (only old)" in out, f"a lost class is not in the text:\n{out}")


def check_shown(tools, base, pool):
    """What a reader needs to judge a difference: names, and the calls whose answers the search made up."""
    source, names = tools.tmp / "market.cairo", ("deposit", "swap", "quote")
    source.write_text("struct Storage { balances: Map<felt252, Entry> }\ntrait IPool { fn swap_exact(); }\n")
    places = {"0": [[str(source), {"start": {"line": 0, "col": 0}, "end": {"line": 0, "col": 1}}, False]]}
    abi = [{"type": "function", "name": name, "inputs": [{"name": "value", "type": "core::felt252"}]} for name in names]
    old, new = (tools.pack(side, MARKET.replace("FEE", fee).replace("COUNT", count), abi, names, places)
                for side, fee, count in (("old", "", "7"), ("new", ", 5", "8")))
    summary = tools.tmp / "shown.md"
    _, rows = tools.report(old, new, expect=FINDING)
    _, out, _ = tools.same(old, new, "--markdown", summary)

    # An entry of a map, and the second felt of its value.
    found = rows["deposit"]["difference"]
    who, at = found["input"]["calldata"][0], found["what"].removeprefix("the storage at ")
    require(found["names"][at] == f"balances[{who}] + 1", f"the name of {at}: {found}")
    require(found["places"][at]["keys"] == [who] and found["first"] is None, f"the place of {at}: {found}")
    require(f"      storage balances[{who}] + 1 (at {at}): old 0x7, new 0x8\n" in out, f"no values:\n{out}")
    # Brackets have a meaning in Markdown.
    require(f"the storage at {at} (balances\\[{who}\\] + 1)" in summary.read_text(), f"no name:\n{summary.read_text()}")

    # With one answer for both calls the runs go on, and the call is the difference.
    found = rows["swap"]["difference"]
    old_call, new_call = found["first"]["old"], found["first"]["new"]
    require(found["what"] == "a call" and found["first"]["other_answers"] is False, f"two answers: {found}")
    require(new_call["calldata"] == [*old_call["calldata"], "0x5"], f"the calls: {found['first']}")
    require(len({json.dumps(row["data"]) for row in found["input"]["answers"]}) == 1, f"the answers: {found['input']}")
    require(f"        old: call of swap_exact({old_call['calldata'][0]}) at 0x70\n" in out
            and f"        new: call of swap_exact({old_call['calldata'][0]}, 0x5) at 0x70\n" in out, f"no calls:\n{out}")

    # Both fail with the answer, so the difference is only that the search chose two of them. It says so.
    found = rows["quote"]["difference"]
    require(found["what"] == "the panic data" and found["first"]["other_answers"] is True, f"no warning: {found}")
    require(out.count("These two calls got different answers, which the search made up") == 1, f"no warning:\n{out}")
    require("the panic data (if two different calls of other contracts get different answers)" in summary.read_text(),
            f"no warning:\n{summary.read_text()}")

    # A change with several effects shows one of them, and names the others. New panic data alone comes last.
    door = SENDER.replace("== load(2)", "== load(2) || true").replace("store(1", "store(9")
    many = tools.pack("many", edited([(SENDER, door), *CHANGED["another text"][2]]))
    met = set()
    for seed in 1, 2, 3:
        args = (base, many, "--entry", "set_limit", "--seed", seed)
        found = tools.report(*args, expect=FINDING)[1]["set_limit"]["difference"]
        kinds = {row["what"]: row["inputs"] for row in found["kinds"]}
        require(set(kinds) >= {"both fail, with other panic data", "only the old version fails"}
                and min(kinds.values()) > 0 and found["what"] != "the panic data", f"seed {seed}: {found}")
        met |= set(kinds)
    # Only the owner comes to the other slot.
    require(met == {"both fail, with other panic data", "only the old version fails", "the storage"}, f"kinds: {met}")
    _, out, _ = tools.same(*args, "--markdown", summary)
    for text in (out, summary.read_text()):
        require(f"only the old version fails ({kinds['only the old version fails']}x)" in text
                and "Others can exist" in text, f"no kinds:\n{text}")

    # Both versions fail at first, one of them only because of an answer that the search drew.
    limited, free = (tools.pack(side, PAYOUT.replace("CHECK", check), None, ["payout"])
                for side, check in (("limited", "assert(amount <= 100, 'too much');"), ("free", "")))
    for seed in range(1, 6):
        for option in [], ["--ignore-panic-data"]:
            (row,) = tools.report(limited, free, "--seed", seed, *option, expect=FINDING)[1].values()
            found = row["difference"]
            kinds = [kind["what"] for kind in found["kinds"]]
            require(found["what"] == "whether the call panics" and "only the old version fails" in kinds,
                    f"seed {seed} {option}: {found}")

    # Without the word nobody claims a name, but the map and the key are known.
    source.write_text("struct Storage { funds: u8 }")
    found = tools.report(old, new, "--entry", "deposit", expect=FINDING)[1]["deposit"]["difference"]
    require(found["names"] == {} and found["places"], f"a name from nowhere: {found}")


def check_replaced(tools, base, pool):
    """Nobody runs code while a class is replaced, so nobody sees the storage of that moment."""
    replaced, stored = "    replace_class_syscall(class.try_into().expect('bad class')).unwrap_syscall();\n", "    store(6, 1);\n"
    moved = tools.pack("moved", edited([(replaced + stored, stored + replaced)]))
    _, rows = tools.report(base, moved, "--entry", "upgrade", expect=UNKNOWN)
    require(rows["upgrade"]["result"] == "not decided", f"a write before the class replacement: {rows}")
    # The replacement itself is still an effect, and a contract that is called does see the storage.
    gone = tools.pack("gone", edited([(replaced, "    let _ = class;\n")]))
    _, rows = tools.report(base, gone, "--entry", "upgrade", expect=FINDING)
    kinds = [kind["what"] for kind in rows["upgrade"]["difference"]["kinds"]]
    require("the number of events, messages and calls" in kinds, f"no class replacement: {rows}")
    late = edited([("    store(3, (paid + amount).into());\n    call_contract", "    let answer = call_contract"),
                   ("array![amount.into()].span())\n        .unwrap_syscall()\n",
                    "array![amount.into()].span())\n        .unwrap_syscall();\n    store(3, (paid + amount).into());\n    answer\n")])
    _, rows = tools.report(base, tools.pack("late", late), "--entry", "pay", expect=FINDING)
    require(rows["pay"]["difference"]["what"] == "the storage that a called contract can see", f"a write after the call: {rows}")


def check_callbacks(tools, base, pool):
    """An entry point that is the same can still give another result: a contract that it calls can call a changed one."""
    new, summary = tools.pack("new", edited(CHANGED["a border"][2])), tools.tmp / "callbacks.md"
    brief = lambda rows: [(row["name"], row["result"]) for row in rows]  # noqa: E731
    report, rows = tools.report(base, new, expect=FINDING)
    require([name for name, row in rows.items() if row["calls_out"]] == ["pay"], f"calls of other contracts: {rows}")
    found = report["classes"][0]["callbacks"]
    require(brief(found["callers"]) == [("pay", "same")] and brief(found["changed"]) == [("set_limit", "different")]
            and found["left_out"] == 0, f"callbacks: {found}")
    _, out, _ = tools.same(base, new, "--markdown", summary)
    require("Callbacks: these are the same, but they call other contracts" in out
            and "      pay\n" in out and "      set_limit (different)\n" in out, f"no callbacks in the text:\n{out}")
    require("`pay` is the same, but call" in summary.read_text() and "`set_limit` (different)" in summary.read_text(),
            f"no callbacks in the summary:\n{summary.read_text()}")
    # The other entry points can have changed too, unless it is the same file.
    found = tools.report(base, new, "--entry", "pay", expect=FINE)[0]["classes"][0]["callbacks"]
    require(found["changed"] == [] and found["left_out"] == len(ENTRIES) - 1, f"callbacks with --entry: {found}")
    for args in ([base, base], [base, base, "--entry", "pay"], [base, new, "--entry", "limit"]):
        report, _ = tools.report(*args, expect=FINE)
        _, out, _ = tools.same(*args, "--markdown", summary)
        require(report["classes"][0]["callbacks"] is None and "Callbacks:" not in out
                and "is the same, but call" not in summary.read_text(), f"callbacks for {args}")
    # Another contract of the same comparison can be the one that is called.
    for side, text in ("calls/old", BASE), ("calls/new", edited(CHANGED["a border"][2])):
        tools.pack(f"{side}/app_Changed", text, entries=("set_limit",))
        tools.pack(f"{side}/app_Same", BASE)
    report, _ = tools.report(tools.tmp / "calls/old", tools.tmp / "calls/new", expect=FINDING)
    require([c["callbacks"] for c in report["classes"]] == [None, None], "a callback without a call or a change")
    _, out, _ = tools.same(tools.tmp / "calls/old", tools.tmp / "calls/new")
    require("1 entry point is the same but can call a contract of another class" in out, f"no word about calls:\n{out}")


def check_expected(tools, base, pool):
    """A list of the changes that the author means to make, and the files for a pull request."""
    old, new = tools.tmp / "before", tools.tmp / "after"
    both = [edit for name in ("a border", "another slot") for edit in CHANGED[name][2]]
    swap = READS["two reads swapped"][1]
    tools.pack("before/app_Limit", BASE)
    tools.pack("after/app_Limit", edited(both + swap))
    tools.pack("before/app_Old", BASE)
    listed, report, summary = (tools.tmp / name for name in ("expected.txt", "same.json", "same.md"))
    few = "--inputs", "200"

    def judge(text, code, **want):
        listed.write_text(text)
        done = tools.same(old, new, *few, "--expect", listed, "--json")
        require(done[0] == code, f"exit code {done[0]} and not {code} for {text!r}: {done[2]}")
        judged = envelope(done[1], "same", code)["expected"]
        for key, names in want.items():
            got = [row.get("text") or row["name"] or row["class"] for row in judged[key]]
            require(got == names, f"{key} for {text!r}: {got}")

    everything = "Limit.set_limit\nLimit.sum = not decided  # two reads swapped\nOld\n"
    judge(everything, FINE, accepted=["set_limit", "sum", "app_Old"], unexpected=[], unused=[])
    # What is not in the list decides, a difference before an open question.
    judge("Limit.sum\nOld\n", FINDING, unexpected=["set_limit"])
    judge("app_Limit.set_limit = different\nOld", UNKNOWN, unexpected=["sum"])
    judge("", FINDING, accepted=[], unexpected=["set_limit", "sum", "app_Old"])
    # A line for one answer does not accept another one, and a class is not all its entry points.
    judge("Limit.set_limit = not decided\nLimit.sum\nOld", FINDING, unexpected=["set_limit"])
    judge("Limit\nOld", FINDING, unexpected=["set_limit", "sum"], unused=["Limit"])
    # A full name does not cover another class that ends like it.
    tools.pack("before/Limit", BASE)
    tools.pack("after/Limit", BASE)
    judge(everything, FINDING, unexpected=["set_limit", "sum"], unused=["Limit.set_limit", "Limit.sum = not decided"])
    for side in (old, new):
        (side / "Limit.contract_class.json").unlink()
    # With --entry the report has nothing about the other lines.
    listed.write_text(everything)
    code, out, _ = tools.same(old, new, *few, "--expect", listed, "--entry", "sum")
    require(code == 0 and "not used" not in out, f"exit code {code}:\n{out}")
    # A line that fits no answer is a note and no failure.
    judge(everything + "Limit.pay\n", FINE, unused=["Limit.pay"])
    code, out, _ = tools.same(old, new, *few, "--expect", listed, "--report", report, "--markdown", summary)
    require(code == 0 and "not used: line 4, `Limit.pay`" in out, f"exit code {code}:\n{out}")
    require("1 different (measured)" in out, "an expected change is still a difference")
    data, text = json.loads(report.read_text()), summary.read_text()
    require(data == json.loads(tools.same(old, new, *few, "--expect", listed, "--json")[1]), "two reports differ")
    require(data["result"] == "different", "the answer of the report depends on the list")
    require("| `app_Limit.set_limit` | different |" in text and "app_Limit.limit" not in text
            and text.count("| yes |") == 3 and "**no**" not in text, f"unexpected summary:\n{text}")
    # Unexpected changes come first, and without a list there is no column for it.
    listed.write_text("Limit.set_limit\nOld\n")
    code, out, _ = tools.same(old, new, *few, "--expect", listed, "--markdown", summary)
    rows = [line for line in summary.read_text().split("\n") if line.startswith("| `")]
    require(code == UNKNOWN and "NOT EXPECTED: app_Limit.sum (not decided)" in out and "app_Limit.sum" in rows[0]
            and rows[0].endswith("| **no** |") and len(rows) == 3, f"exit code {code}: {rows}")
    tools.same(base, base, "--markdown", summary)
    text = summary.read_text()
    require(f"{len(ENTRIES)} same (one program, compared)" in text and "| Entry" not in text and "xpected" not in text, f"a table:\n{text}")
    # After an error the file has the error, and an input is never overwritten.
    tools.same(base, base, "--report", report)
    code, _, _ = tools.same(base, tools.tmp / "absent", "--report", report)
    require(code == ERROR and json.loads(report.read_text())["result"] == "error", "the report of an earlier run")
    before = base.read_bytes()
    for args in (["--report", base], ["--markdown", base], ["--report", report, "--markdown", report], ["--report", tools.tmp / "no/such/directory"]):
        code, out, err = tools.same(base, base, *args)
        require(code == ERROR and err and not out and base.read_bytes() == before, f"exit code {code} for {args}")
    # A mistake in the list is an error like any other: nobody may read the files of an earlier run.
    for text in ("Limit.sum = same", "Limit sum", "a.b.c", ".sum", None):
        report.write_text("an earlier run")
        summary.write_text("an earlier run")
        listed.unlink() if text is None else listed.write_text(f"# a comment\n{text}\n")
        code, out, err = tools.same(old, new, "--expect", listed, "--report", report, "--markdown", summary)
        reason = "expected.txt" if text is None else "expected.txt:2"
        require(code == ERROR and reason in err and not out, f"exit code {code} for {text!r}: {err}")
        require(reason in json.loads(report.read_text())["reason"] and "no report" in summary.read_text()
                and "earlier" not in summary.read_text(), f"the files of an earlier run for {text!r}")


def check_errors(tools, base, pool):
    empty = tools.tmp / "empty"
    empty.mkdir()
    (tools.tmp / "bad.contract_class.json").write_text("{}")
    (tools.tmp / "worse.contract_class.json").write_text("{")
    (tools.tmp / "casm.compiled_contract_class.json").write_text('{"bytecode": []}')
    wrong = ("bad.contract_class.json", "is not a contract class"), ("worse.contract_class.json", "is not a contract class"), \
        ("casm.compiled_contract_class.json", "is a compiled class")
    # Each command that takes a class refuses another file with the same words.
    for name, says in wrong:
        for args in (("same", base, tools.tmp / name), ("bound", tools.tmp / name), ("certify", tools.tmp / name)):
            report = tools.failed(*args, code="usage")
            require(says in str(report) and "*.contract_class.json" in report["next"], f"{args}: {report}")
    # A class that is not built yet.
    for args in (("same", base, tools.tmp / "absent"), ("bound", tools.tmp / "absent")):
        report = tools.failed(*args, code="missing-file")
        require("absent" in report["reason"] and "scarb build" in report["next"], f"{args}: {report}")
    for args in ([base], [base, base, "--timeout", "0"], [base, tools.tmp / "absent"], [base, empty], [empty, empty],
                 [base, base, "--entry", "absent"]):
        code, out, err = tools.same(*args)
        require(code == ERROR and err and not out, f"exit code {code} for {args}: {out}{err}")
        tools.failed("same", *args, code="usage" if args in ([base], [base, base, "--timeout", "0"]) or empty in args
                     else "unknown-entry-point" if "absent" in args else "missing-file")
    # One program needs no checker, so the rest compares two.
    new = tools.pack("new", edited(CHANGED["a border"][2]))
    report = tools.failed("same", base, new, code="missing-program", env={"HC_CHECK": "/nowhere/hc-check"}.items())
    require("hc-check" in report["reason"], f"another program: {report}")
    # A checker that fails, that has another format, and that answers for other functions.
    answers = ("exit 1", "echo '{\"format\":\"hc-check/same/v2\",\"functions\":[]}'",
               "echo '{\"format\":\"hc-check/same/v1\",\"functions\":[]}'",
               "echo '{\"format\":\"hc-check/same/v1\",\"functions\":[{\"old\":99,\"new\":99,\"result\":\"same\","
               "\"evidence\":\"proved\"}]}'")
    stub = tools.tmp / "stub"
    for answer in answers:
        stub.write_text(f"#!/bin/sh\n{answer}\n")
        stub.chmod(0o755)
        code, out, err = tools.same(base, new, "--entry", "limit", env={"HC_CHECK": str(stub)}.items())
        require(code == ERROR and not out, f"exit code {code} for the checker `{answer}`: {out}{err}")
    # A checker that crashes proves nothing.
    stub.write_text("#!/bin/sh\nkill -9 $$\n")
    code, out, err = tools.same(base, new, "--no-search", env={"HC_CHECK": str(stub)}.items())
    require(code == UNKNOWN and f"{len(ENTRIES)} not decided" in out and "the checker crashed" in out,
            f"exit code {code} for a checker that crashes: {out}{err}")


def check_stale(tools, base, pool):
    """A class file next to a newer source is used only if the source still gives this class."""
    root = tools.tmp / "project"
    (root / "src").mkdir(parents=True)
    source = root / "src/lib.cairo"
    # A stand-in for Scarb writes the class that the test wants to be the new one.
    scarb, new = tools.tmp / "scarb", tools.tmp / "new.contract_class.json"
    scarb.write_text(f"""#!/bin/sh
echo "$@" >> {tools.tmp}/scarb.log
test "$1" = --version && {{ cat {tools.tmp}/version; exit; }}
echo "written by a build" > Scarb.lock
test -f {new} || {{ echo "error: no such trait"; exit 1; }}
while [ "$1" != --target-dir ]; do shift; done
mkdir -p "$2/dev" && cp {new} "$2/dev/app_C.contract_class.json"
""")
    scarb.chmod(0o755)
    (tools.tmp / "version").write_text("scarb 2.22.0 (abc)\ncairo: 2.22.0 (https://example.org)\n")
    env = {"HC_SCARB": str(scarb)}.items()
    built = tools.pack("project/target/dev/app_C", BASE)
    (root / "Scarb.toml").write_text("[package]\n")
    source.write_text("// the source")

    def age(path, seconds):
        os.utime(path, (built.stat().st_mtime + seconds,) * 2)

    def checks(expect, **more):
        report, _ = tools.report(base, built, "--entry", "limit", expect=0, **more)
        found = report["classes"][0]["source_check"]
        require(found["old"]["result"] == "unknown" and not found["old"]["newer"], f"a loose file: {found}")
        require((found["new"]["result"], found["new"]["newer"]) == expect, f"unexpected: {found}")

    age(root / "Scarb.toml", -5)
    age(source, -5)
    checks(("current", []))
    require(not (tools.tmp / "scarb.log").exists(), "a build without a newer source")
    # The file is older, and a new build gives the same program. Only debug data differs.
    age(source, 5)
    data = json.loads(built.read_text())
    del data["sierra_program_debug_info"]
    new.write_text(json.dumps(data))
    checks(("current", ["src/lib.cairo"]), env=env)
    lock = root / "Scarb.lock"
    require(not lock.exists(), "the build made a lock file in the project")
    # The build leaves the project as it was, and one line says that it ran.
    lock.write_text("version = 1\n")
    age(lock, -5)
    _, _, err = tools.same(base, built, "--entry", "limit", env=env)
    require("note: " in err and "Scarb builds" in " ".join(err.split()), f"no word about the build: {err}")
    require(lock.read_text() == "version = 1\n" and lock.stat().st_mtime < source.stat().st_mtime - 5,
            "the build changed the lock file")
    # Another compiler makes another class of any source, so its build says nothing about this one.
    (tools.tmp / "version").write_text("scarb 2.18.0 (abc)\ncairo: 2.18.0 (https://example.org)\n")
    log = (tools.tmp / "scarb.log").read_text()
    for command, args in (("same", [base, built]), ("bound", [built]), ("certify", [built])):
        report = tools.failed(command, *args, code="stale-class", exit_code=ERROR, env=env)
        text = report["reason"] if command != "certify" else report["reasons"][0]
        require("the class names Cairo 2.22.0" in text and "has Cairo 2.18.0" in text, f"{command}: {text}")
        require("would not be about" not in text and "HC_SCARB" in report["next"], f"{command}: {report}")
    require("build" not in (tools.tmp / "scarb.log").read_text()[len(log):], "a useless build")
    (tools.tmp / "version").write_text("unknown\n")
    # Another program, a source with an error, and no Scarb.
    commands = {"same": ([base, built], ERROR), "bound": ([built], ERROR), "certify": ([built], ERROR)}
    tools.pack("new", edited(CHANGED["a border"][2]))
    log = (tools.tmp / "scarb.log").read_text()
    for reason in ("makes another class", "error: no such trait", "cannot run scarb"):
        if reason.startswith("error"):
            new.unlink()
        if reason.startswith("cannot"):
            env = {"HC_SCARB": "/nowhere/scarb"}.items()
        for command, (args, exit_code) in commands.items():
            report = tools.failed(command, *args, code="stale-class", exit_code=exit_code, env=env)
            text = report["reason"] if command != "certify" else report["reasons"][0]
            require(reason in text and "src/lib.cairo" in text and "scarb build" in report["next"], f"{report}")
            _, out, err = tools.command(command, *args, env=env)
            require("scarb build" in " ".join((out + err).split()), f"{command}: no next step: {out}{err}")
            require(command == "certify" or "\ncode: stale-class\n" in err, f"{command}: no code: {err}")
    require(len((tools.tmp / "scarb.log").read_text()) > len(log), "no build")
    # A directory for the output that the user chose, for example with SCARB_TARGET_DIR.
    chosen = tools.pack("project/out/dev/app_C", BASE)
    env = {"HC_SCARB": str(scarb)}.items()
    tools.pack("new", edited(CHANGED["a border"][2]))
    age(source, 100)
    report, _ = tools.report(base, chosen, "--entry", "limit", expect=FINE, env=env)
    require("scarb build" in report["next"], f"a file that nothing connects with the source: {report['next']}")
    _, out, _ = tools.same(base, chosen, "--entry", "limit", env=env)
    require("WARNING: nothing shows that" in out, f"no warning: {out}")
    # The other commands say it in their text too, and not only in the JSON. test_bound.py has `hc bound`.
    one = tools.pack("project/out/dev/app_D", BASE, None, ("limit",))
    for command, args in (("certify", [one]), ("diff", [base, one])):
        _, out, err = tools.command(command, *args, env=env)
        text = " ".join(out.split())
        require(text.lower().count("warning: nothing shows that") == 1, f"{command}: no warning, or more than one: {out}{err}")
    one.unlink()
    (root / "out/CACHEDIR.TAG").write_text("# This file is a cache directory tag created by scarb.\n")
    for command, args in (("same", [base, chosen]), ("bound", [chosen]), ("certify", [chosen])):
        report = tools.failed(command, *args, code="stale-class", env=env)
        # A build without the option would leave this file as it is.
        require(f"run `SCARB_TARGET_DIR={root}/out {scarb} build` in {root} " in report["next"], f"{command}: {report['next']}")
    # As the old version it can be a copy of the whole directory.
    tools.report(chosen, base, "--entry", "limit", expect=FINE, env=env)
    age(source, 5)
    # The option skips the build, and both forms of the report say so.
    log = (tools.tmp / "scarb.log").read_text()
    checks(("unknown", ["src/lib.cairo"]), env=env, more=["--allow-stale"])
    _, out, _ = tools.same(base, built, "--entry", "limit", "--allow-stale")
    require("WARNING: " in out and "might not be about the source" in out, f"no warning: {out}")
    require(log == (tools.tmp / "scarb.log").read_text(), "--allow-stale started a build")


GROUPS = {"harmless": check_harmless, "changed": check_changed, "reads": check_reads, "domain": check_domain, "low-gas": check_low_gas,
          "gas": check_gas, "moved": check_moved, "edit": check_edit,
          "valid": check_valid, "panics": check_panics, "states": check_states, "hidden": check_hidden, "signed": check_signed,
          "report": check_report, "names": check_names, "abi": check_abi, "identity": check_identity,
          "shown": check_shown, "replaced": check_replaced, "callbacks": check_callbacks, "expected": check_expected, "errors": check_errors, "stale": check_stale}


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    selection = Selection(parser, list(GROUPS))
    parser.add_argument("hc", type=Path)
    parser.add_argument("oracle", type=Path)
    parser.add_argument("hc_check", type=Path)
    args = parser.parse_args()
    selection.read(args.only)
    args.hc, args.oracle, args.hc_check = (path.resolve() for path in (args.hc, args.oracle, args.hc_check))
    with tempfile.TemporaryDirectory(prefix="hc-same-") as tmp:
        tools, pool = Tools(args, Path(tmp).resolve()), Pool()
        base = tools.pack("old", BASE)
        for group in selection.chosen:
            pool.submit(group, GROUPS[group], tools.part(group), base, pool)
        pool.finish()
    selection.summary(f"hc same: {len(HARMLESS)} harmless edits proved, {len(CHANGED)} changed ones shown by an input, "
                      f"{len(READS)} the same apart from reads, {len(PANICS)} apart from panic data, and an old class file is refused")


if __name__ == "__main__":
    main()
