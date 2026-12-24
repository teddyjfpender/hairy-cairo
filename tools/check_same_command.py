"""Test `hc same`, which compares the behaviour of two versions of a contract.

Compile a small contract and edited versions of it with the pinned Cairo 2.22.0 compiler, and pack
them as contract classes. A harmless edit has to be proved. An edit that changes the behaviour must
come with an input that shows it, or stay undecided, and is never called the same. An edit without a
visible effect is never called different. Then test the exit codes, the JSON, the source lines, two
directories, and answers of other programs that the command has to refuse. Run after building hc,
hc-oracle and hc-check.
"""

import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import ERROR, FINDING, FINE, UNKNOWN, envelope  # noqa: E402
from check_sierra_traces import require  # noqa: E402

BASE = """
#[feature("corelib-internal-use")]
use core::starknet::SyscallResultTrait;
#[feature("corelib-internal-use")]
use core::starknet::syscalls::{
    call_contract_syscall, emit_event_syscall, get_execution_info_syscall, storage_read_syscall,
    storage_write_syscall,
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
fn sum(mut data: Span<felt252>) -> Span<felt252> {
    let first = small(4);
    let second = small(5);
    assert(first < 1000, 'first');
    assert(second < 1000, 'second');
    array![first.into() + second.into()].span()
}
"""
ENTRIES = ("limit", "set_limit", "pay", "sum")
ABI = [{"type": "interface", "name": "ILimit", "items": [
    {"type": "function", "name": "limit", "inputs": [], "outputs": [], "state_mutability": "view"},
    {"type": "function", "name": "set_limit", "inputs": [{"name": "value", "type": "core::integer::u128"}]},
    {"type": "function", "name": "pay", "inputs": [
        {"name": "to", "type": "core::starknet::contract_address::ContractAddress"},
        {"name": "amount", "type": "core::integer::u128"}]},
    {"type": "function", "name": "sum", "inputs": []}]}]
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
    "a check that is gone": ("set_limit", "whether the call panics", [("== load(2)", "== load(2) || true")], None),
    "another slot": ("set_limit", "the storage at ", [("store(1, value", "store(9, value")], None),
    "another text": ("set_limit", "the panic data", [("'too much'", "'above 100'")], None),
    "a write after a call": ("pay", "the storage that a called contract can see", [
        (CALL, "    let answer = call_contract_syscall("),
        ("        .unwrap_syscall()\n}", "        .unwrap_syscall();\n    store(3, (paid + amount).into());\n    answer\n}")], None),
    "a narrower type in storage": ("sum", "whether the call panics", [
        ("-> u64 { load(key).try_into()", "-> u64 { let x: u8 = load(key).try_into()"),
        (".expect('StoreU64 - non u64') }", ".expect('StoreU8 - non u8'); x.into() }")], None),
}
# No proof today, and no difference that a contract can come to.
OPEN = {
    "two reads swapped": ("sum", [("    let first = small(4);\n    let second = small(5);",
                                   "    let second = small(5);\n    let first = small(4);")]),
}


def run(*command):
    done = subprocess.run([str(part) for part in command], capture_output=True, text=True, check=False)
    require(done.returncode == 0, f"{command[1]} failed: {done.stderr}")


def edited(edits):
    text = BASE
    for old, new in edits:
        require(old in text, f"the text of an edit is gone: {old}")
        text = text.replace(old, new)
    return text


class Tools:
    def __init__(self, args, tmp):
        self.oracle, self.hc, self.tmp = args.oracle, args.hc, tmp
        self.env = {**os.environ, "HC_ORACLE": str(args.oracle), "HC_CHECK": str(args.hc_check)}

    def pack(self, name, text, abi=ABI, entries=ENTRIES, places=None):
        """A contract class at the path `name`."""
        source, sierra, out = self.tmp / "c.cairo", self.tmp / "c.json", self.tmp / f"{name}.contract_class.json"
        out.parent.mkdir(exist_ok=True)
        source.write_text(text)
        run(self.oracle, "compile", source, "-o", sierra)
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
        done = subprocess.run([self.hc, "same", *map(str, args)], capture_output=True, text=True,
                              env={**self.env, **dict(env)}, timeout=600, check=False)
        return done.returncode, done.stdout, done.stderr

    def report(self, *args, expect):
        file = self.tmp / "report.json"
        code, out, err = self.same(*args, "--json", "--report", file)
        require(code == expect, f"exit code {code} and not {expect}: {err or out[:2000]}")
        report = envelope(out, "same", code, file)
        rows = [row for c in report["classes"] for row in c["entry_points"]]
        for row in rows:
            basis = {"same": "proved", "different": "measured", "not decided": None, "no counterpart": "compared"}
            require(row["basis"] == basis[row["result"]], f"wrong basis: {row}")
            require(("difference" in row) == (row["result"] == "different"), f"a result without an input: {row}")
            require(("obstacle" in row) or row["result"] in ("same", "no counterpart"), f"no obstacle: {row}")
        return report, {row["name"]: row for row in rows}


def check_edits(tools, base):
    for name, edits in HARMLESS.items():
        _, rows = tools.report(base, tools.pack("new", edited(edits)), expect=FINE)
        require(sorted(rows) == sorted(ENTRIES), f"{name}: unexpected entry points {sorted(rows)}")
    for name, (entry, what, edits, calldata) in CHANGED.items():
        _, rows = tools.report(base, tools.pack("new", edited(edits)), expect=FINDING)
        for other, row in rows.items():
            require(row["result"] == ("different" if other == entry else "same"), f"{name}: {other} is {row['result']}")
        shown = rows[entry]["difference"]
        require(shown["what"].startswith(what), f"{name}: {shown['what']}")
        require(shown["old"] != shown["new"], f"{name}: the runs agree")
        require(calldata is None or shown["input"]["calldata"] == calldata, f"{name}: {shown['input']}")
        # Without the search nothing is called different.
        _, rows = tools.report(base, tools.tmp / "new.contract_class.json", "--no-search", expect=UNKNOWN)
        require(rows[entry]["result"] == "not decided" and "search" not in rows[entry], f"{name}: {rows[entry]}")
    for name, (entry, edits) in OPEN.items():
        _, rows = tools.report(base, tools.pack("new", edited(edits)), expect=UNKNOWN)
        require(rows[entry]["result"] == "not decided", f"{name}: {rows[entry]['result']}")
        search = rows[entry]["search"]
        require(search["basis"] == "measured" and search["agreed"] > 100, f"{name}: {search}")


def check_report(tools, base):
    border = edited(CHANGED["a border"][2])
    new = tools.pack("new", border)
    code, out, _ = tools.same(base, new)
    require(code == FINDING and "value = 0x64\n" in out and "('too much')" in out, f"unexpected text:\n{out}")
    require("1 different (measured)" in out and "Gas is not compared" in out, f"unexpected text:\n{out}")
    # The same seed gives the same report.
    require(tools.same(base, new, "--json") == tools.same(base, new, "--json"), "two runs differ")
    # A single entry point, by name and by selector.
    report, rows = tools.report(base, new, "--entry", "limit", expect=FINE)
    require(list(rows) == ["limit"] and report["counts"]["same"] == 1, "--entry does not select")
    tools.report(base, new, "--entry", rows["limit"]["selector"], expect=FINE)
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
    require("/work/src/lib.cairo:" in out and "Scarb.toml" not in out, f"unexpected text:\n{out}")
    obstacle = tools.report(*lines, "--no-search", expect=UNKNOWN)[1]["set_limit"]["obstacle"]
    for side in (obstacle["old"], obstacle["new"]):
        require(side["line"] == side["statement"] + 1 and side["function"].startswith("c::c::"), f"{obstacle}")
    code, out, _ = tools.same(base, new, "--no-search", "--allow-unknown")
    require(code == FINE, f"exit code {code} with --allow-unknown")
    require("(statement " in out and "Scarb.toml" in out, f"unexpected text:\n{out}")
    # Two directories.
    for side, text in (("one", BASE), ("two", border)):
        tools.pack(f"{side}/app_Limit", text)
    tools.pack("one/app_Old", BASE)
    report, _ = tools.report(tools.tmp / "one", tools.tmp / "two", expect=FINDING)
    require([(c["name"], c["result"]) for c in report["classes"]]
            == [("app_Limit", "different"), ("app_Old", "no counterpart")], "unexpected classes")


def check_errors(tools, base):
    empty = tools.tmp / "empty"
    empty.mkdir()
    (tools.tmp / "bad.contract_class.json").write_text("{}")
    (tools.tmp / "worse.contract_class.json").write_text("{")
    for args in ([base], [base, base, "--timeout", "0"], [base, tools.tmp / "absent"], [base, empty], [empty, empty],
                 [base, tools.tmp / "bad.contract_class.json"], [base, tools.tmp / "worse.contract_class.json"],
                 [base, base, "--entry", "absent"]):
        code, out, err = tools.same(*args)
        require(code == ERROR and err and not out, f"exit code {code} for {args}: {out}{err}")
    # A checker that fails, that has another format, and that answers for other functions.
    new = tools.pack("new", edited(CHANGED["a border"][2]))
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
    code, out, err = tools.same(base, base, "--no-search", env={"HC_CHECK": str(stub)}.items())
    require(code == UNKNOWN and "4 not decided" in out, f"exit code {code} for a checker that crashes: {out}{err}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("hc", type=Path)
    parser.add_argument("oracle", type=Path)
    parser.add_argument("hc_check", type=Path)
    args = parser.parse_args()
    args.hc, args.oracle, args.hc_check = (path.resolve() for path in (args.hc, args.oracle, args.hc_check))
    with tempfile.TemporaryDirectory(prefix="hc-same-") as tmp:
        tools = Tools(args, Path(tmp).resolve())
        base = tools.pack("old", BASE)
        check_edits(tools, base)
        check_report(tools, base)
        check_errors(tools, base)
    print(f"hc same: {len(HARMLESS)} harmless edits proved, {len(CHANGED)} changed ones shown by an input, "
          f"{len(OPEN)} not decided")


if __name__ == "__main__":
    main()
