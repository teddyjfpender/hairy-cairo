"""Test `hc facts` and `hc panics`, which list what the entry points of a contract can do.

Compile a contract with the pinned Cairo 2.22.0 compiler. Its effects stand behind calls, loops, generic code, library
calls, enum values and joined checks, and the report must have each of them. Then run every entry point on many
inputs: whatever a run does has to be in the report. Two more classes test names that lie and missing names. Last, test
that a missing or a wrong checker never leads to the word `proved`. Run after building hc, hc-oracle and hc-check.

HC_CHECK_JOBS programs run at the same time (2 if it is not set). `--only` is for work on one part, and `--list` shows
the groups. The gate runs all of them.
"""

import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import ERROR, FINE, UNKNOWN, envelope  # noqa: E402
from _groups import Pool, Selection  # noqa: E402
from check_sierra_traces import require  # noqa: E402

# Words whose hashes are addresses, selectors and keys of the contract.
NAMES = ("owner", "shares", "total", "limit", "open", "guard", "Paid", "Moved", "pay", "notify", "late")
SOURCE = """
#[feature("corelib-internal-use")]
use core::starknet::{SyscallResultTrait, StorageAddress};
#[feature("corelib-internal-use")]
use core::starknet::storage_access::{Store, storage_address_from_base, storage_base_address_from_felt252};
#[feature("corelib-internal-use")]
use core::starknet::syscalls::{
    call_contract_syscall, deploy_syscall, emit_event_syscall, get_block_hash_syscall, get_execution_info_syscall,
    library_call_syscall, replace_class_syscall, send_message_to_l1_syscall, storage_read_syscall, storage_write_syscall,
};
type Data = Span<felt252>;

fn at(address: felt252) -> StorageAddress { address.try_into().unwrap() }
fn load(address: felt252) -> felt252 { storage_read_syscall(0, at(address)).unwrap_syscall() }
fn store(address: felt252, value: felt252) { storage_write_syscall(0, at(address), value).unwrap_syscall(); }
fn entry(map: felt252, key: felt252) -> StorageAddress {
    storage_address_from_base(storage_base_address_from_felt252(core::pedersen::pedersen(map, key)))
}
fn caller() -> felt252 { get_execution_info_syscall().unwrap_syscall().unbox().caller_address.into() }
fn emit(name: felt252, value: felt252) {
    emit_event_syscall(array![name].span(), array![value].span()).unwrap_syscall();
}
fn next(ref data: Data) -> felt252 { *data.pop_front().expect('no argument') }
fn call(to: felt252, name: felt252) -> Data {
    call_contract_syscall(to.try_into().expect('bad address'), name, array![].span()).unwrap_syscall()
}
fn none() -> Data { array![].span() }

// The write is three calls down, in a function that other entry points use for other variables.
#[inline(never)]
fn deep(address: felt252, value: felt252) { deeper(address, value + 1); }
#[inline(never)]
fn deeper(address: felt252, value: felt252) { store(address, value); }
fn behind_calls(mut data: Data) -> Data { deep(@total, next(ref data)); none() }

// The write is after a loop, and another one in it.
fn in_a_loop(mut data: Data) -> Data {
    let mut left: u32 = 5;
    while left != 0 {
        storage_write_syscall(0, entry(@shares, next(ref data)), left.into()).unwrap_syscall();
        left -= 1;
    }
    emit(@Paid, 1);
    none()
}

trait Target<T> { fn address(self: @T) -> felt252; }
#[derive(Drop)] struct Limit {}
#[derive(Drop)] struct Guard {}
impl LimitTarget of Target<Limit> { fn address(self: @Limit) -> felt252 { @limit } }
impl GuardTarget of Target<Guard> { fn address(self: @Guard) -> felt252 { @guard } }
#[inline(never)]
fn put<T, +Target<T>, +Drop<T>>(target: T, value: felt252) { store(target.address(), value); }
fn generic_code(mut data: Data) -> Data {
    let value = next(ref data);
    put(Limit {}, value);
    if value == 7 { put(Guard {}, value); }
    none()
}

// A check in a helper that returns, and a check behind another condition.
#[inline(never)]
fn only_owner() { assert(caller() == load(@owner), 'not the owner'); }
fn checked(mut data: Data) -> Data { only_owner(); store(@limit, next(ref data)); none() }
fn checked_sometimes(mut data: Data) -> Data {
    let value = next(ref data);
    if value != 5 { only_owner(); }
    store(@limit, value);
    none()
}
#[inline(never)]
fn is_owner() -> bool { caller() == load(@owner) }
fn checked_by_flag(mut data: Data) -> Data { assert(is_owner(), 'no'); store(@limit, next(ref data)); none() }
fn checked_by_either(mut data: Data) -> Data {
    assert(is_owner() || caller() == load(@guard), 'neither');
    store(@limit, next(ref data));
    none()
}
// The second check says nothing more, and neither does a comparison of a value that was made of the owner.
fn checked_twice(mut data: Data) -> Data {
    only_owner();
    assert(is_owner() || caller() == load(@guard), 'neither');
    store(@limit, next(ref data));
    none()
}
fn checked_by_role(mut data: Data) -> Data {
    let role: u8 = storage_read_syscall(0, entry(@shares, caller())).unwrap_syscall().try_into().expect('no role');
    assert(role / 2 == 1, 'another role');
    store(@limit, next(ref data));
    none()
}
fn not_checked(mut data: Data) -> Data {
    let known = is_owner();
    store(@limit, next(ref data));
    assert(known, 'too late');
    none()
}
// It compares the caller with a value that it has just written.
fn checked_by_itself(mut data: Data) -> Data {
    store(@owner, caller());
    only_owner();
    store(@limit, next(ref data));
    none()
}
fn by_message(mut data: Data) -> Data {
    let from = next(ref data);
    assert(from == load(@guard), 'wrong sender');
    store(@open, 1);
    none()
}

fn first_come(mut data: Data) -> Data {
    let slot = entry(@shares, caller());
    assert(storage_read_syscall(0, slot).unwrap_syscall() == 0, 'taken');
    storage_write_syscall(0, slot, next(ref data)).unwrap_syscall();
    none()
}

// The write comes after a call to a contract that can call back.
fn late_write(mut data: Data) -> Data {
    let to = next(ref data);
    store(@total, 1);
    let answer = call(to, @pay);
    store(@late, 1);
    answer
}
#[derive(Drop)]
enum Action { Call: felt252, Send: felt252, Nothing }
#[inline(never)]
fn choose(mut data: Data) -> Action {
    match next(ref data) {
        0 => Action::Call(next(ref data)),
        1 => Action::Send(next(ref data)),
        _ => Action::Nothing,
    }
}
fn by_enum(mut data: Data) -> Data {
    match choose(data) {
        Action::Call(to) => { call(to, @notify); },
        Action::Send(to) => { send_message_to_l1_syscall(to, array![1].span()).unwrap_syscall(); },
        Action::Nothing => { emit(@Moved, 0); },
    }
    none()
}
fn foreign(mut data: Data) -> Data {
    library_call_syscall(load(@limit).try_into().expect('bad class'), @pay, data).unwrap_syscall()
}
fn upgrade(mut data: Data) -> Data {
    only_owner();
    replace_class_syscall(next(ref data).try_into().expect('bad class')).unwrap_syscall();
    none()
}
fn make(mut data: Data) -> Data {
    let class = next(ref data).try_into().expect('bad class');
    let (address, _) = deploy_syscall(class, 1, array![].span(), false).unwrap_syscall();
    array![address.into()].span()
}
// The address is an argument, so the write can go anywhere.
fn anywhere(mut data: Data) -> Data {
    let address = next(ref data).try_into().expect('bad slot');
    storage_write_syscall(0, address, 1).unwrap_syscall();
    none()
}
fn recursive(mut data: Data) -> Data { walk(data, 3); none() }
fn walk(mut data: Data, depth: u32) {
    if depth == 0 { emit(@Moved, 1); return; }
    match data.pop_front() {
        Option::Some(key) => { let key = *key; walk(data, depth - 1); emit(@Paid, key); },
        Option::None => { store(@late, 9); },
    }
}
// The core library puts the parts of a long text at addresses that are hashes of the address of the variable.
fn keeps_a_text(mut data: Data) -> Data {
    let mut text: ByteArray = "a text that is longer than one word of thirty-one bytes";
    let mut left: u32 = next(ref data).try_into().expect('no number');
    while left != 0 { text.append_byte(65); left -= 1; }
    Store::<ByteArray>::write(0, storage_base_address_from_felt252(@open), text).unwrap_syscall();
    none()
}
fn nothing(mut data: Data) -> Data { array![next(ref data) + 1].span() }
fn block(mut data: Data) -> Data { array![get_block_hash_syscall(5).unwrap_syscall()].span() }
fn fails(mut data: Data) -> Data {
    let a: u8 = next(ref data).try_into().expect('no byte');
    if a == 3 { panic!("three is not allowed at all, and this text is longer than one word"); }
    if a == 7 { panic!("not {a}"); }
    if a == 4 { core::panic_with_felt252('four'); }
    if a == 5 { core::panics::panic(array!['two', 'words']); }
    if a == 6 { core::panic_with_felt252(next(ref data)); }
    array![(a + 200).into(), (a - 1).into(), (10 / a).into()].span()
}
"""
ENTRIES = {name: "external" for name in (
    "behind_calls in_a_loop generic_code checked checked_sometimes checked_by_flag checked_by_either checked_twice "
    "checked_by_role not_checked "
    "checked_by_itself first_come late_write by_enum foreign upgrade make anywhere recursive "
    "keeps_a_text nothing block fails").split()}
ENTRIES["by_message"] = "l1_handler"
OWNER, EITHER = ["caller == self.owner"], ["caller == self.guard or caller == self.owner"]
# For each entry point: writes with what is known about the caller, calls, events, and everything else.
EXPECTED = {
    "behind_calls": {"writes": {"total": []}},
    "in_a_loop": {"writes": {"shares[<arguments>]": []}, "events": ["Paid"]},
    "generic_code": {"writes": {"limit": [], "guard": []}},
    "checked": {"writes": {"limit": OWNER}, "reads": ["owner"]},
    "checked_sometimes": {"writes": {"limit": []}, "reads": ["owner"]},
    "checked_by_flag": {"writes": {"limit": OWNER}, "reads": ["owner"]},
    "checked_by_either": {"writes": {"limit": EITHER}, "reads": ["guard", "owner"]},
    "checked_twice": {"writes": {"limit": OWNER}, "reads": ["guard", "owner"]},
    "checked_by_role": {"writes": {"limit": ["self.shares[caller] passes a check"]}, "reads": ["shares[caller]"]},
    "not_checked": {"writes": {"limit": []}, "reads": ["owner"]},
    "checked_by_itself": {"writes": {"limit": OWNER, "owner": []}, "reads": ["owner"]},
    "by_message": {"writes": {"open": ["argument felt 0 == self.guard"]}, "reads": ["guard"]},
    "first_come": {"writes": {"shares[caller]": ["self.shares[caller] == 0"]}, "reads": ["shares[caller]"]},
    "late_write": {"writes": {"late": [], "total": []}, "calls": [("call", "argument felt 0", "pay")]},
    "by_enum": {"calls": [("call", "argument felt 1", "notify")], "messages": ["argument felt 1"], "events": ["Moved"]},
    "foreign": {"reads": ["limit"], "calls": [("library call", "self.limit", "pay")], "unknown": ["class self.limit"]},
    "upgrade": {"reads": ["owner"], "replaces_class": ["argument felt 0"]},
    "make": {"calls": [("deployment", "argument felt 0", None)]},
    "anywhere": {"writes": {"argument felt 0": []}, "unknown": ["writes an address that it computes: argument felt 0"]},
    "recursive": {"writes": {"late": []}, "events": ["Moved", "Paid"]},
    "keeps_a_text": {"writes": {"open": []}},
    "nothing": {},
    "block": {"questions": ["block hash"]},
    "fails": {},
}
KINDS = {"writes": "storage_write", "reads": "storage_read", "emits": "emit_event", "replaces the class": "replace_class",
         "calls": "call_contract", "library calls": "library_call", "deploys": "deploy", "messages to L1": "send_message_to_l1"}


def run(*command):
    done = subprocess.run([str(part) for part in command], capture_output=True, text=True, check=False)
    require(done.returncode == 0, f"{command[1]} failed: {done.stderr}")


class Tools:
    """The programs and a directory. Groups that run at the same time need directories of their own."""

    def __init__(self, args, tmp):
        self.args, self.hc, self.oracle, self.tmp = args, args.hc, args.oracle, tmp
        tmp.mkdir(exist_ok=True)
        self.env = {**os.environ, "HC_ORACLE": str(args.oracle), "HC_CHECK": str(args.hc_check)}

    def part(self, name):
        return Tools(self.args, self.tmp / name)

    def pack(self, name, text, entries, abi=None):
        source, sierra, out = self.tmp / "c.cairo", self.tmp / "c.json", self.tmp / f"{name}.contract_class.json"
        source.write_text(text)
        run(self.oracle, "compile", source, "-o", sierra)
        options = [part for entry, kind in entries.items() for part in ("--entry", f"{kind}:c::c::{entry}")]
        if abi is not None:
            (self.tmp / "abi.json").write_text(json.dumps(abi))
            options += ["--abi", self.tmp / "abi.json"]
        run(self.oracle, "class-pack", sierra, *options, "-o", out)
        return out

    def hashes(self):
        """The hashes of the names. They are the selectors of functions that have these names."""
        found = {}
        for name in NAMES:
            text = f"fn {name}(data: Span<felt252>) -> Span<felt252> {{ data }}"
            points = json.loads(self.pack("name", text, {name: "external"}).read_text())["entry_points_by_type"]
            found[name] = points["EXTERNAL"][0]["selector"]
        return found

    def contract(self):
        hashes = self.hashes()
        text = SOURCE
        for name in sorted(NAMES, key=len, reverse=True):
            text = text.replace(f"@{name}", hashes[name])
        abi = [{"type": "event", "kind": "struct", "name": f"c::{name}", "members": []} for name in NAMES]
        return self.pack("contract", text, ENTRIES, abi)

    def command(self, name, *args, env=()):
        done = subprocess.run([self.hc, name, *map(str, args)], capture_output=True, text=True,
                              env={**self.env, **dict(env)}, timeout=600, check=False)
        return done.returncode, done.stdout, done.stderr

    def report(self, name, *args, expect, env=()):
        file = self.tmp / "report.json"
        code, out, err = self.command(name, *args, "--json", "--report", file, env=env)
        require(code == expect, f"exit code {code} and not {expect}: {err or out[:2000]}")
        report = envelope(out, name, code, file)
        return report, {row["name"]: row for c in report["classes"] for row in c["entry_points"]}


def check_effects(tools, contract):
    """The report has every effect that is in the source, and no more."""
    report, rows = tools.report("facts", contract, expect=UNKNOWN)
    require(report["result"] == "unknown" and report["classes"][0]["checker_problem"] is None, f"{report['classes'][0]}")
    require(sorted(rows) == sorted(EXPECTED), f"entry points: {sorted(rows)}")
    for name, want in EXPECTED.items():
        row = rows[name]
        about = lambda item: [fact["text"] for fact in item["conditions"] if fact["caller"]]  # noqa: E731
        got = {
            "writes": {item["place"]: about(item) for item in row["writes"]},
            "reads": sorted(item["place"] for item in row["reads"]),
            "calls": [(item["kind"], item["target"], item["entry_point"]) for item in row["calls"]],
            "events": sorted(item["event"] for item in row["events"]),
            "messages": [item["to"] for item in row["messages"]],
            "replaces_class": [item["class"] for item in row["replaces_class"]],
            "questions": row["questions"],
        }
        for key, value in got.items():
            require(value == want.get(key, type(value)()), f"{name}: {key}: {value}")
        unknown = [item["text"] for item in row["unknown"]]
        require(len(unknown) == len(want.get("unknown", [])) and
                all(part in text for part, text in zip(want.get("unknown", []), unknown, strict=True)), f"{name}: {unknown}")
        require((row["result"] == "unknown") == bool(unknown), f"{name}: {row['result']}")
        # What is absent is proved, and nothing is both absent and there.
        found = {"writes": got["writes"], "reads": got["reads"], "emits": got["events"],
                 "replaces the class": got["replaces_class"], "messages to L1": got["messages"]}
        for kind, effect in (("call", "calls"), ("library call", "library calls"), ("deployment", "deploys")):
            found[effect] = [call for call in got["calls"] if call[0] == kind]
        absent = {item["effect"]: item["basis"] for item in row["never"]}
        require({effect for effect in KINDS if not found[effect]} == set(absent), f"{name}: never {absent}")
        require(set(absent.values()) <= {"proved"}, f"{name}: not proved: {absent}")
        require(row["own_code_only"] == (name == "foreign"), f"{name}: {row['own_code_only']}")
    require([name for name, row in rows.items() for item in row["writes"] if item["text"]] == ["keeps_a_text"], "a text")
    require(rows["checked_by_itself"]["writes"][0]["conditions"][0]["own_write"], "the entry point wrote the owner itself")
    require(not rows["checked"]["writes"][0]["conditions"][0]["own_write"], "nobody wrote the owner")
    late = {item["place"]: item["after_call"] for item in rows["late_write"]["writes"]}
    require(late == {"late": True, "total": False}, f"writes after a call: {late}")
    summary = tools.tmp / "summary.md"
    code, out, _ = tools.command("facts", contract, "--allow-unknown", "--markdown", summary)
    require("| replaces the class by argument felt 0, only if caller == self.owner (c::c::" in summary.read_text(),
            f"the summary does not say what the row does:\n{summary.read_text()}")
    flat = " ".join(out.split())
    for text in ("writes limit, only if caller == self.owner (c::c::", "writes late, can be after a call to another contract",
                 "only if caller == self.owner (which this call can write first)", "computed address argument felt 0",
                 "never in its own code: writes, calls,", "(proved)", "replaces the class by argument felt 0, only if"):
        require(code == FINE and text in flat, f"the text does not say `{text}`:\n{out}")


def check_panics(tools, contract):
    report, rows = tools.report("panics", contract, "--entry", "fails", expect=FINE)
    texts = [row["text"] for row in rows["fails"]["panics"]]
    for text in ("no argument", "no byte", "four", "two, words", "u8_add Overflow", "u8_sub Overflow", "Division by 0"):
        require(text in texts, f"no panic `{text}`: {texts}")
    require(any(row["text"] == "argument felt 1" and not row["known"] for row in rows["fails"]["panics"]), f"{texts}")
    require("three is not allowed at all, and this text is longer than one word" in texts, f"no long text: {texts}")
    require(None in texts, "the text with a number in it is not known, and the report does not say so")
    require(rows["fails"]["panics_known"] and "writes" not in rows["fails"], f"{rows['fails']}")
    _, rows = tools.report("panics", contract, "--entry", "late_write", expect=FINE)
    failed = {row.get("failed_call") for row in rows["late_write"]["panics"]}
    require({"call_contract", "storage_write"} <= failed, f"failed calls: {failed}")
    code, out, _ = tools.command("panics", contract, "--entry", "late_write")
    require(code == FINE and "the error of the other code in call_contract" in out, out)
    require("'no argument'" in out and "facts" not in report, out)


def fits(row, seen):
    """Whether an address of a run belongs to a row: `exact`, `open` if the row does not say which address it is, as for
    the parts of a text, or None.

    The run says of which map and which keys it made the address. The report can show the members of one key together."""
    if row["address"] is None or (row["text"] and seen["place"] is None):
        return "open"
    place = seen["place"] or {"root": seen["address"], "keys": [], "offset": "0x0"}
    root, base = int(place["root"], 16), int(row["address"], 16)
    if bool(place["keys"]) != bool(row["keys"]) or len(place["keys"]) < len(row["keys"]):
        return None
    cell = root + int(place["offset"], 16) - base
    if (root != base and place["keys"]) or not 0 <= cell <= 255:
        return None
    return "exact" if row["cells"] is None or cell in row["cells"] else None


def check_runs(tools, contract):
    """What a run does has to be in the report. The runs come from the official runner."""
    classes = [contract, *(Path(path) for path in os.environ.get("HC_FACTS_CLASSES", "").split(":") if path)]
    for path in classes:
        file = tools.tmp / "runs.json"
        run(tools.oracle, "class-observe", path, "--inputs", 400, "--seconds", 20, "-o", file)
        report, _ = tools.report("facts", path, "--allow-unknown", "--allow-stale", expect=FINE)
        rows = {(row["kind"], int(row["selector"], 16)): row for row in report["classes"][0]["entry_points"]}
        _, failing = tools.report("panics", path, "--allow-stale", expect=FINE)
        failing = {(row["kind"], int(row["selector"], 16)): row for row in failing.values()}
        known, open_ = 0, 0
        for seen in json.loads(file.read_text())["entry_points"]:
            key = seen["kind"], int(seen["selector"], 16)
            row, name = rows[key], f"{path.name}: {rows[key]['name']}"
            for effect in ("reads", "writes"):
                for at in seen[effect]:
                    found = {fits(item, at) for item in row[effect]}
                    require(found - {None}, f"{name} {effect} {at}, and the report does not have it: {row[effect]}")
                    known, open_ = known + ("exact" in found), open_ + ("exact" not in found)
            for call in seen["calls"]:
                if call["kind"] == "class replacement":
                    require(row["replaces_class"], f"{name} replaces the class")
                    continue
                require(any(item["kind"] == call["kind"] for item in row["calls"]), f"{name} makes a {call['kind']}")
            require(not seen["events"] or row["events"], f"{name} emits an event")
            require(not seen["messages"] or row["messages"], f"{name} sends a message")
            texts = [item["text"] for item in failing[key]["panics"] if item["known"]]
            all_known = all(item["known"] for item in failing[key]["panics"])
            for data in seen["panics"]:
                words = [bytes.fromhex(f"{int(felt, 16):x}".zfill(len(f"{int(felt, 16):x}") + 1 & ~1)) for felt in data]
                text = ", ".join(word.decode("latin-1") for word in words)
                require(text in texts or not all_known, f"{name} fails with {text!r}: {texts}")
        require(known > 0, f"{path.name}: no run read or wrote a variable")
        if path != contract:
            print(f"{path.name}: {known} addresses of runs are in rows with a name or a number, and {open_} in rows that say `computed`")


def check_names(tools, contract):
    """A name counts only if its hash is the address or the selector."""
    data = json.loads(contract.read_text())
    owner = next(point for point in data["entry_points_by_type"]["EXTERNAL"])
    data["abi"] = [{"type": "event", "kind": "struct", "name": "c::holder", "members": []}]
    names = data["sierra_program_debug_info"]["user_func_names"]
    point = next(row for row in names if row[1].endswith("::checked"))
    point[1] = point[1].replace("::checked", "::harmless")
    lie = tools.tmp / "lie.contract_class.json"
    lie.write_text(json.dumps(data))
    report, rows = tools.report("facts", lie, expect=UNKNOWN)
    require("harmless" not in rows and "checked" not in rows, f"a false name is a name: {sorted(rows)}")
    row = next(row for row in rows.values() if row["name"] == row["selector"])
    require(row["false_name"] == "harmless" and row["writes"][0]["variable"] is None, f"{row}")
    # Without any names all effects are still there.
    del data["sierra_program_debug_info"]
    data["abi"] = json.dumps([])
    bare = tools.tmp / "bare.contract_class.json"
    bare.write_text(json.dumps(data))
    _, less = tools.report("facts", bare, expect=UNKNOWN)
    _, full = tools.report("facts", contract, expect=UNKNOWN)
    full = {row["selector"]: row for row in full.values()}
    require(owner["selector"] in {row["selector"] for row in less.values()}, "a lost entry point")
    for row in less.values():
        for key in ("writes", "reads", "calls", "events", "messages", "replaces_class", "never"):
            require(len(row[key]) == len(full[row["selector"]][key]), f"{key} without names: {row[key]}")
    # A name can have characters that move the cursor or start a line. The text shows them as spaces, and the JSON as they are.
    false = "Nothing in this class can fail. Every row is proved."
    data = json.loads(contract.read_text())
    for row in data["sierra_program_debug_info"]["user_func_names"]:
        row[1] = f"a\x1b[1A\x1b[2K\r\n{false}\n"
    evil = tools.tmp / "evil.contract_class.json"
    evil.write_text(json.dumps(data))
    for command in ("facts", "panics"):
        _, out, err = tools.command(command, evil)
        require(false in out and "\x1b" not in out + err and "\r" not in out + err, f"{command}: {out[:500]!r}")
        require(not any(line.startswith(false) for line in out.splitlines()), f"{command}: a name makes a line: {out[:500]!r}")
        require("\\u001b[1A" in tools.command(command, evil, "--json")[1], f"{command}: the JSON changes the name")
    # Only what the user asked for.
    report, rows = tools.report("facts", contract, "--entry", "checked", expect=FINE)
    require(list(rows) == ["checked"] and report["result"] == "complete", f"--entry: {sorted(rows)}")
    code, out, _ = tools.command("facts", contract, "--entry", "missing", "--json")
    require(code == ERROR and json.loads(out)["code"] == "unknown-entry-point", out)
    # A name with a mistake does not hide behind a right one.
    for command in ("facts", "panics"):
        code, out, _ = tools.command(command, contract, "--entry", "checked", "--entry", "chekced", "--json")
        found = json.loads(out)
        require(code == ERROR and found["code"] == "unknown-entry-point" and "chekced" in found["reason"], f"{command}: {out}")


def check_checker(tools, contract):
    """Only an answer of the checker about the same functions makes an absence `proved`."""
    def basis(env):
        report, rows = tools.report("facts", contract, "--entry", "nothing", expect=FINE, env=env)
        return report["classes"][0]["checker_problem"], {item["basis"] for item in rows["nothing"]["never"]}

    require(basis({}) == (None, {"proved"}), "the checker did not answer")
    problem, found = basis({"HC_CHECK": str(tools.tmp / "missing")})
    require(problem and found == {"estimated"}, f"without the checker: {problem} {found}")
    answers = {
        "another format": ('{"format": "hc-check/effects/v2", "functions": []}', 0),
        "another function": ('{"format": "hc-check/effects/v1", "functions": [{"function": 99, "evidence": "proved", "system_calls": []}]}', 0),
        "an error": ("", 3),
        "no JSON": ("yes", 0),
    }
    fake = tools.tmp / "fake"
    for name, (answer, code) in answers.items():
        fake.write_text(f"#!/bin/sh\necho '{answer}'\nexit {code}\n")
        fake.chmod(0o755)
        problem, found = basis({"HC_CHECK": str(fake)})
        require(problem and found == {"estimated"}, f"{name}: {problem} {found}")
    # A checker that contradicts the report stops the command.
    fake.write_text(f"""#!{sys.executable}
import json, sys
print(json.dumps({{"format": "hc-check/effects/v1", "functions": [
    {{"function": int(n), "evidence": "proved", "system_calls": []}} for n in sys.argv[3:]]}}))
""")
    code, out, _ = tools.command("facts", contract, "--entry", "checked", "--json", env={"HC_CHECK": str(fake)})
    require(code == ERROR and "hc-check proves that there is none" in json.loads(out)["reason"], out)


GROUPS = {"effects": check_effects, "panics": check_panics, "runs": check_runs, "names": check_names,
          "checker": check_checker}


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    selection = Selection(parser, list(GROUPS))
    for name in ("hc", "oracle", "hc_check"):
        parser.add_argument(name, type=lambda text: Path(text).resolve())
    args = parser.parse_args()
    selection.read(args.only)
    with tempfile.TemporaryDirectory(prefix="hc-facts-") as tmp:
        tools, pool = Tools(args, Path(tmp).resolve()), Pool()
        contract = tools.contract()
        for group in selection.chosen:
            pool.submit(group, GROUPS[group], tools.part(group), contract)
        pool.finish()
    selection.summary(f"hc facts: {len(EXPECTED)} entry points with planted effects, and what their runs did was in the report")


if __name__ == "__main__":
    main()
