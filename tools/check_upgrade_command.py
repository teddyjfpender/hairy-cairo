"""Test `hc upgrade-check`, which compares the storage of two versions of a contract.

`upgrade_cases.py` has pairs of contracts with an expected answer for each variable. All are in one project with two
versions, so the compiler runs twice. Then the old class writes and the new class reads on the same storage: where
the command says `same` or `compatible`, both must read the same, and most of the other pairs must differ. So a wrong
answer in the table does not hide a wrong answer of the command. The other groups test the facts about the classes,
old editions, the choice of contracts, reviewed findings and errors.

Run after building hc and hc-oracle. It needs the pinned Scarb (`make scarb`). `--only` is for work on one part, and
`--list` shows the groups. The gate runs all of them.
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
from _groups import Selection  # noqa: E402
from check_sierra_traces import require  # noqa: E402
from fetch_scarb import executable  # noqa: E402
from upgrade_cases import CASES, HEAD  # noqa: E402

VERSION = "2.22.0"
ROOT = Path(__file__).resolve().parents[1]
TARGET = ROOT / "rs/target/release"
CODES = {"fits": FINE, "changed": FINDING, "unknown": UNKNOWN}
GROUPS = ["cases", "classes", "editions", "choice", "expected", "errors"]
# The answers that promise that every old value reads as before.
SAFE = {"same", "compatible", "new"}

MANIFEST = """[package]
name = "app"
version = "0.1.0"
edition = "EDITION"

[dependencies]
starknet = "2.22.0"

[[target.starknet-contract]]
"""


def project(path: Path, source: str, edition: str = "2024_07") -> Path:
    (path / "src").mkdir(parents=True)
    (path / "Scarb.toml").write_text(MANIFEST.replace("EDITION", edition))
    (path / "src/lib.cairo").write_text(source)
    return path


def files(path: Path) -> dict[str, bytes]:
    """Everything but the lock file, which Scarb writes if there is none."""
    found = (file for file in path.rglob("*") if file.is_file() and file.name != "Scarb.lock")
    return {str(file.relative_to(path)): file.read_bytes() for file in found}


class Test:
    def __init__(self, scratch: Path, hc: Path, oracle: Path):
        self.scratch, self.hc, self.oracle = scratch, str(hc.resolve()), str(oracle.resolve())
        self.env = os.environ | {"HC_ORACLE": self.oracle, "SCARB_OFFLINE": "1"}
        if "HC_SCARB" not in self.env:
            self.env["HC_SCARB"] = str(executable(VERSION))
        self.count = 0

    def hc_run(self, *args, env=None) -> subprocess.CompletedProcess:
        return subprocess.run([self.hc, "upgrade-check", *map(str, args)], capture_output=True, text=True,
                              env=self.env | (env or {}))

    def check(self, old: Path, new: Path, *args) -> dict:
        """The JSON report, after a test that the exit code fits its result."""
        before = [files(old), files(new)]
        done = self.hc_run(old, new, "--json", *args)
        require(done.returncode in CODES.values(), f"{old}: exit {done.returncode}: {done.stderr}")
        report = json.loads(done.stdout)
        envelope(done.stdout, "upgrade-check", done.returncode)
        require(CODES[report["result"]] == done.returncode, f"{report['result']} with exit {done.returncode}")
        require(report["basis"] == "compared", "the report must not say more than compared")
        require([files(old), files(new)] == before, "the command wrote into a project")
        self.count += 1
        return report

    def pair(self, name: str, old: str, new: str, *args, edition: str = "2024_07") -> dict:
        root = self.scratch / name
        return self.check(project(root / "old", old, edition), project(root / "new", new, edition), *args)


def row(report: dict, name: str) -> dict:
    return next(row for row in report["contracts"] if row["name"] == name)


def findings(contract: dict, kind: str) -> dict[str, str]:
    return {finding["name"]: finding["result"] for finding in contract["findings"] if finding["kind"] == kind}


# Cases


def cases(t: Test) -> str:
    names = [case.name for case in CASES]
    require(len(set(names)) == len(names), "two cases have one name")
    sources = [HEAD + "".join(case.source(new) for case in CASES) for new in (False, True)]
    report = t.pair("cases", *sources)
    require([row["name"] for row in report["contracts"]] == sorted(names), "a contract is missing")
    broken = findings(report["contracts"][0], "source") and report["contracts"][0]["findings"]
    require(not broken, f"the compiler refuses the cases: {broken}")
    wrong = []
    for case in CASES:
        found = row(report, case.name)
        got = {variable["name"]: variable["result"] for variable in found["variables"]}
        vague = None in case.want.values()
        good = found["result"] != "fits" if vague else got == case.want
        # A sum that is safe needs answers that are safe, and the other way round.
        safe = set(got.values()) <= SAFE and not found["findings"]
        if not good or (found["result"] == "fits") != safe:
            wrong.append(f"{case.name}: {found['result']} {got}, and not {case.want}: {found['findings']}")
    require(not wrong, "\n".join(wrong))

    # The truth: what the compiled classes read.
    classes = [compiled(t, t.scratch / "cases" / side) for side in ("old", "new")]
    chains = []
    names = selectors(t, classes[0]["Equal"])
    for case in CASES:
        steps = [(classes[0][case.name], "put"), (classes[0][case.name], "look"), (classes[1][case.name], "look")]
        write, old, new = ({"class": str(path), "selector": names[name], "calldata": []} for path, name in steps)
        chains += [[write, old], [write, new]]
    (t.scratch / "chains.json").write_text(json.dumps(chains))
    output = t.scratch / "runs.json"
    subprocess.run([t.oracle, "class-chain", t.scratch / "chains.json", "-o", output], check=True)
    runs = json.loads(output.read_text())["chains"]
    agreed = differed = 0
    for at, case in enumerate(CASES):
        old, new = runs[2 * at], runs[2 * at + 1]
        require(old[0]["status"] == new[0]["status"] == "success", f"{case.name}: the old version cannot write")
        require(old[1]["status"] == "success", f"{case.name}: the old version cannot read what it wrote")
        equal = old[1] == new[1]
        known = {v["name"]: v["result"] for v in row(report, case.name)["variables"]}
        if set(known.values()) <= SAFE:
            # A new variable alone can be the one with the value of an old one.
            require(equal, f"FALSE SAFE {case.name}: {old[1]} reads as {new[1]}, and the report has {known}")
        if case.agree is not None:
            require(equal == case.agree, f"{case.name}: {old[1]} reads as {new[1]}")
            agreed, differed = agreed + equal, differed + (not equal)
    require(agreed >= 35 and differed >= 50, f"only {agreed} pairs agree and {differed} differ")
    return f"{len(CASES)} pairs of contracts, {agreed} read as before and {differed} do not"


def compiled(t: Test, path: Path) -> dict[str, Path]:
    """The classes of a project from Scarb, which is not how the command builds them."""
    done = subprocess.run([t.env["HC_SCARB"], "--offline", "build"], cwd=path, capture_output=True, text=True, env=t.env)
    require(done.returncode == 0, done.stdout[-3000:])
    classes = (path / "target/dev").glob("*.contract_class.json")
    return {file.name.removeprefix("app_").removesuffix(".contract_class.json"): file for file in classes}


def selectors(t: Test, file: Path) -> dict[str, str]:
    done = subprocess.run([t.hc, "facts", file, "--json"], capture_output=True, text=True, env=t.env)
    return {entry["name"]: entry["selector"] for entry in json.loads(done.stdout)["classes"][0]["entry_points"]}


# Facts about the classes

CONTRACT = """
#[starknet::contract]
pub mod Vault {
    #[allow(unused_imports)]
    use starknet::storage::*;
    #[allow(unused_imports)]
    use starknet::{ClassHash, ContractAddress, SyscallResultTrait, get_caller_address};
    #[storage]
    struct Storage { owner: ContractAddress, total: u128, STORAGE }
    #[constructor]
    fn constructor(ref self: ContractState, owner: ContractAddress) { self.owner.write(owner); FIRST }
    #[external(v0)]
    fn total(self: @ContractState) -> u128 { self.total.read() }
    #[external(v0)]
    fn add(ref self: ContractState, more: u128) { self.total.write(self.total.read() + more); }
    ENTRIES
    #[external(v0)]
    fn upgrade(ref self: ContractState, next: ClassHash) {
        assert(get_caller_address() == self.owner.read(), 'NOT_OWNER');
        starknet::syscalls::replace_class_syscall(next).unwrap_syscall();
    }
}
"""


def vault(storage="", first="", entries="", swap=()) -> str:
    source = CONTRACT.replace("STORAGE", storage).replace("FIRST", first).replace("ENTRIES", entries)
    for old, new in swap:
        require(old in source, f"nothing to replace: {old}")
        source = source.replace(old, new)
    return source


GUARD = "        assert(get_caller_address() == self.owner.read(), 'NOT_OWNER');\n"
REPLACE = "        starknet::syscalls::replace_class_syscall(next).unwrap_syscall();\n"
# pedersen(selector!("m"), 3): the address of the entry 3 of a map `m`.
ENTRY = "0x40bb668ea27be842d18fd5c43171e6b7f1594fd213b3f3a75a3b69629b40647"
FEE = "#[external(v0)] fn fee(self: @ContractState) -> u128 { self.fee.read() }"
RAW = """#[external(v0)] fn raw(ref self: ContractState) -> felt252 {
        starknet::syscalls::storage_read_syscall(0, 0x1234.try_into().unwrap()).unwrap_syscall()
    }"""


def classes(t: Test) -> str:
    base = vault()
    report = t.pair("equal", base, base)
    require(report["result"] == "fits" and row(report, "Vault")["classes"]["equal"], "equal sources must fit")
    require([way["entry_point"] for way in row(report, "Vault")["classes"]["upgrade"]["new"]] == ["upgrade"],
            "the report must say who can start the next upgrade")

    # A type of storage that has its own code to find its cells. Without a change in the class, nothing changed.
    path = '''
#[phantom] pub struct Chain<T> {}
'''
    chained = path + vault("chain: crate::Chain<u8>,")
    report = t.pair("own-path", chained, chained)
    rows = {v["name"]: v["result"] for v in row(report, "Vault")["variables"]}
    require(report["result"] == "fits" and rows["chain"] == "same", f"equal classes: {rows}")
    more = path + vault("chain: crate::Chain<u8>,", swap=[("self.total.read() + more", "self.total.read() + more + 1")])
    report = t.check(t.scratch / "own-path/old", project(t.scratch / "own-path/more", more))
    require(findings(row(report, "Vault"), "storage") == {"chain": "unknown"}, f"a type with own code: {report}")

    def one(name, new, kind, want, old=base):
        report = t.pair(name, old, new)
        found = findings(row(report, "Vault"), kind)
        require(found == want, f"{name}: {found}, and not {want}: {row(report, 'Vault')['findings']}")
        require((report["result"] == "fits") == (not want), f"{name}: {report['result']}")

    one("more-code", vault(entries="#[external(v0)] fn twice(self: @ContractState) -> u128 { self.total.read() * 2 }"),
        "entry", {})
    one("removed-entry", vault(swap=[("#[external(v0)]\n    fn add", "fn add")]), "entry", {"add": "removed"})
    one("renamed-entry", vault(swap=[("fn add(", "fn increase(")]), "entry", {"add": "removed"})
    one("other-type", vault(swap=[("more: u128", "more: u64"), ("+ more", "+ more.into()")]), "entry", {"add": "changed"})
    # No other class can follow the new one, or anybody can choose it.
    one("no-upgrade", vault(swap=[(REPLACE, "        let _ = next;\n")]), "upgrade", {"": "changed"})
    one("open-upgrade", vault(swap=[(GUARD, "")]), "upgrade", {"upgrade": "unknown"})
    # An upgrade does not run the constructor.
    one("only-constructor", vault("fee: u128,", "self.fee.write(5);", FEE), "unset", {"fee": "unknown"})
    setter = "\n    #[external(v0)] fn set_fee(ref self: ContractState, fee: u128) { self.fee.write(fee); }"
    one("with-a-setter", vault("fee: u128,", "self.fee.write(5);", FEE + setter), "unset", {})
    # Storage that the struct does not name.
    one("raw-address", vault(entries=RAW), "address", {"raw": "unknown"})
    computed = RAW.replace("(ref self: ContractState)", "(ref self: ContractState, at: felt252)").replace("0x1234", "at")
    one("computed-address", vault(entries=computed), "address", {"raw": "unknown"})
    library = """#[external(v0)] fn other(ref self: ContractState, class: ClassHash) {
        starknet::syscalls::library_call_syscall(class, selector!("x"), array![].span()).unwrap_syscall();
    }"""
    one("library-call", vault(entries=library), "code", {"other": "unknown"})

    # Code that did not change can have written where a variable is now.
    write = """#[external(v0)] fn raw(ref self: ContractState, at: felt252) {
        let _ = at;
        starknet::syscalls::storage_write_syscall(0, ADDRESS.try_into().unwrap(), 7).unwrap_syscall()
    }"""
    known, computed = write.replace("ADDRESS", 'selector!("flag")'), write.replace("ADDRESS", "at")
    for name, entries, kind, entry in (("known", known, "address", "raw"), ("computed", computed, "address", "raw"),
                                       ("library", library, "code", "other")):
        one(f"{name}-and-a-new-variable", vault("flag: u8,", entries=entries), kind, {entry: "unknown"},
            vault(entries=entries))
        more = "#[external(v0)] fn one(self: @ContractState) -> u8 { 1 }"
        one(f"{name}-as-before", vault(entries=entries + more), kind, {}, vault(entries=entries))
    # The old constructor did run.
    first = 'starknet::syscalls::storage_write_syscall(0, selector!("flag").try_into().unwrap(), 7).unwrap_syscall();'
    one("constructor-and-a-new-variable", vault("flag: u8,", first), "address", {"constructor": "unknown"},
        vault(first=first))

    # A write into a cell that was in no variable, also behind the entry of a map, and at a cell that the code computes.
    size = "#[derive(Copy, Drop, Serde, starknet::Store)] pub struct S { a: u8MORE }\n"
    poke = """#[external(v0)] fn raw(ref self: ContractState, at: u8) {
        let _ = at;
        let base = starknet::storage_access::storage_base_address_from_felt252(BASE);
        let to = starknet::storage_access::storage_address_from_base_and_offset(base, OFFSET);
        starknet::syscalls::storage_write_syscall(0, to, 7).unwrap_syscall()
    }"""
    other = "\n    #[external(v0)] fn version(self: @ContractState) -> u8 { 2 }"
    entry = 'core::pedersen::pedersen(selector!("m"), 3)'
    for name, variable, base_of, offset in (
        ("raw-struct", "total_s: crate::S,", 'selector!("total_s")', "1"),
        ("raw-map", "m: Map<felt252, crate::S>,", entry, "1"),
        ("raw-any-entry", "m: Map<felt252, crate::S>,", 'core::pedersen::pedersen(selector!("m"), at.into())', "1"),
        ("raw-computed-cell", "total_s: crate::S,", 'selector!("total_s")', "at"),
    ):
        raw = poke.replace("BASE", base_of).replace("OFFSET", offset)
        before = size.replace("MORE", "") + vault(variable, entries=raw)
        # Without other code, the class is the same, and then it does not matter what anybody calls its cells.
        after = size.replace("MORE", ", b: u8") + vault(variable, entries=raw + other)
        one(name, after, "address", {"raw": "unknown"}, before)
        one(f"{name}-as-before", before.replace("+ more", "+ more + 0"), "address", {}, before)
        plain = size.replace("MORE", "") + vault(variable)
        one(f"{name}-new-code", before, "address", {"raw": "unknown"}, plain)
    # The next cell after a value whose own code stores it. Nobody knows whether the value has it.
    own_code = """#[derive(Copy, Drop)] pub struct Q { n: u8 }
impl QStore of starknet::Store<Q> {
    fn read(address_domain: u32, base: Base) -> starknet::SyscallResult<Q> { Self::read_at_offset(address_domain, base, 0) }
    fn write(address_domain: u32, base: Base, value: Q) -> starknet::SyscallResult<()> { Self::write_at_offset(address_domain, base, 0, value) }
    fn read_at_offset(address_domain: u32, base: Base, offset: u8) -> starknet::SyscallResult<Q> {
        Ok(Q { n: starknet::Store::<u8>::read_at_offset(address_domain, base, offset)? })
    }
    fn write_at_offset(address_domain: u32, base: Base, offset: u8, value: Q) -> starknet::SyscallResult<()> {
        starknet::Store::<u8>::write_at_offset(address_domain, base, offset, value.n)
    }
    fn size() -> u8 { 1 }
}
""".replace(": Base", ": starknet::storage_access::StorageBaseAddress")
    own_code += "#[allow(starknet::store_no_default_variant)]\n#[derive(Copy, Drop, starknet::Store)] pub enum E { VARIANTS }\n"
    behind = """#[external(v0)] fn raw(ref self: ContractState) -> felt252 {
        let base = starknet::storage_access::storage_base_address_from_felt252(selector!("q"));
        match starknet::Store::<crate::E>::read_at_offset(0, base, 1).unwrap() { crate::E::A => 'A', crate::E::B => 'B' }
    }"""
    behind = [own_code.replace("VARIANTS", v) + vault("q: crate::Q,", entries=behind) for v in ("A, B", "B, A")]
    one("behind-own-code", behind[1], "address", {"raw": "unknown"}, behind[0])
    one("behind-own-code-as-before", behind[0].replace("+ more", "+ more + 0"), "address", {}, behind[0])
    # Somebody can compute the hash before, and then the code has only a number.
    fixed = write.replace("ADDRESS", ENTRY)
    look = """#[external(v0)] fn look(self: @ContractState) -> felt252 { self.LOOK.read().into() }"""
    node = "#[starknet::storage_node] pub struct N { pub a: u8 }\n"
    for name, variable, read, want in (("map", "m: Map<felt252, u8>,", "m.entry(3)", "unknown"),
                                       ("node", "n: crate::N,", "n.a", "unknown"), ("plain", "p: u8,", "p", None)):
        one(f"constant-{name}", node + vault(variable, entries=fixed + look.replace("LOOK", read)), "address",
            {"raw": want} if want else {}, node + vault(entries=fixed))
    grows = lambda more: size.replace("MORE", more) + vault("m: Map<felt252, crate::S>,", entries=fixed + (other if more else ""))
    one("constant-longer-entry", grows(", b: u8"), "address", {"raw": "unknown"}, grows(""))
    # The number is the address of an entry, so the finding is about something that happens.
    old, new = (compiled(t, t.scratch / "constant-map" / side)["Vault"] for side in ("old", "new"))
    chain = [{"class": str(path), "selector": selectors(t, path)[entry], "calldata": data}
             for path, entry, data in ((old, "raw", ["0"]), (new, "look", []))]
    (t.scratch / "constant.json").write_text(json.dumps([chain]))
    subprocess.run([t.oracle, "class-chain", t.scratch / "constant.json", "-o", t.scratch / "constant-run.json"], check=True)
    ran = json.loads((t.scratch / "constant-run.json").read_text())["chains"][0]
    require([int(value, 0) for value in ran[1]["values"]] == [7], f"the constant is not the address of the entry: {ran}")
    # A write into the first cell is one into the variable, and the root of a map has no value.
    own = size + vault("total_s: crate::S,", entries=poke.replace("BASE", 'selector!("total_s")').replace("OFFSET", "0"))
    one("raw-own-cell", own.replace("MORE", ", b: u8").replace("+ more", "+ more + 0"), "address", {},
        own.replace("MORE", ""))
    rooted = poke.replace("BASE", 'selector!("m")').replace("OFFSET", "0")
    one("raw-map-root", vault("m: Map<felt252, u8>,", entries=rooted), "address", {"raw": "unknown"},
        vault("m: Map<felt252, u8>,"))

    # An upgrade that is open to everybody is a finding also if it was so before, and in the same class.
    opened = vault(swap=[(GUARD, "")])
    one("open-before", opened.replace("+ more", "+ more + 0"), "upgrade", {"upgrade": "unknown"}, opened)
    one("open-and-equal", opened, "upgrade", {"upgrade": "unknown"}, opened)
    # A condition that everybody passes is no check of the caller.
    for name, guard in (("not-zero", "get_caller_address() != 0.try_into().unwrap()"),
                        ("an-argument", "get_caller_address().into() == Into::<ClassHash, felt252>::into(next)")):
        weak = vault(swap=[("get_caller_address() == self.owner.read()", guard)])
        one(f"guard-{name}", weak, "upgrade", {"upgrade": "unknown"})
    # A list of callers that are not allowed lets everybody else through.
    bans = "banned: ContractAddress, bans: Map<ContractAddress, bool>, roles: Map<ContractAddress, u8>,"
    for name, guard, want in (("ban-list", "!self.bans.read(get_caller_address())", True),
                              ("one-banned", "get_caller_address() != self.banned.read()", True),
                              ("not-a-role", "self.roles.read(get_caller_address()) != 1", True),
                              ("a-list", "self.bans.read(get_caller_address())", False),
                              ("a-role", "self.roles.read(get_caller_address()) == 1", False)):
        pair = [vault(bans, swap=swap) for swap in ((), [("get_caller_address() == self.owner.read()", guard)])]
        one(f"guard-{name}", pair[1], "upgrade", {"upgrade": "unknown"} if want else {}, pair[0])
    # The check needs a variable that is 0 after the upgrade, and only who passes the check can set it.
    admin = "assert(get_caller_address() == self.admin.read(), 'NOT_ADMIN');"
    entries = f"#[external(v0)] fn set_admin(ref self: ContractState, a: ContractAddress) {{ {admin} self.admin.write(a); }}"
    late = lambda guard: vault("admin: ContractAddress,", "self.admin.write(owner);", entries, [(GUARD, guard)])
    one("guard-with-a-new-variable", late(admin), "upgrade", {"upgrade": "unknown"})
    either = "let c = get_caller_address(); assert(c == self.owner.read() || c == self.admin.read(), 'NOT_ADMIN');"
    one("guard-with-an-old-one-too", late(either), "upgrade", {})
    one("guard-with-an-old-variable", late(admin).replace("+ more", "+ more + 0"), "upgrade", {}, late(admin))
    roles = [(GUARD, "assert(self.allowed.read(get_caller_address()), 'NOT_ALLOWED');")]
    one("guard-with-a-new-map", vault("allowed: Map<ContractAddress, bool>,", swap=roles), "upgrade", {"upgrade": "unknown"})
    claim = "self.owner.write(get_caller_address());\n" + GUARD
    one("guard-of-its-own", vault(swap=[(GUARD, claim)]), "upgrade", {"upgrade": "unknown"})

    # Only the constructor sets a member of a node, and another member has a setter.
    member = "#[starknet::storage_node] pub struct N { pub a: u8, pub b: u8 }\n".replace("pub b: u8", "MORE")
    setter = ("#[external(v0)] fn set(ref self: ContractState) { self.n.a.write(1); }"
              " #[external(v0)] fn b(self: @ContractState) -> u8 { READ }")
    node = lambda more, first, read: member.replace("MORE", more) + vault("n: crate::N,", first, setter.replace("READ", read))
    one("only-constructor-of-a-member", node("pub b: u8", "self.n.b.write(5);", "self.n.b.read()"), "unset",
        {"n.b": "unknown"}, node("", "", "0"))
    return "entry points, the next upgrade, hidden addresses and the constructor"


# Old editions


def editions(t: Test) -> str:
    source = """
#[starknet::contract]
mod Old {
    use starknet::ContractAddress;
    #[storage]
    struct Storage { balances: LegacyMap<ContractAddress, u256>, pairs: LegacyMap::<(u8, u8), VALUE>, }
    #[external(v0)]
    fn balance(self: @ContractState, who: ContractAddress) -> u256 { self.balances.read(who) }
}
"""
    report = t.pair("legacy", source.replace("VALUE", "u8"), source.replace("VALUE", "bool"), edition="2023_01")
    got = {v["name"]: v["result"] for v in row(report, "Old")["variables"]}
    require(got == {"balances[ContractAddress]": "same", "pairs[(u8, u8)]": "changed"}, f"a legacy map: {got}")
    new = source.replace("LegacyMap", "starknet::storage::Map").replace("VALUE", "u8")
    new = new.replace("use starknet::ContractAddress;", "use starknet::ContractAddress; use starknet::storage::*;")
    root = t.scratch / "edition"
    old = project(root / "old", source.replace("VALUE", "u8"), "2023_01")
    report = t.check(old, project(root / "new", new, "2024_07"))
    got = {v["name"]: v["result"] for v in row(report, "Old")["variables"]}
    require(set(got.values()) == {"same"}, f"a legacy map and a map of today: {got}")
    # A version of Cairo that the manifest asks for, as in many deployed projects.
    manifest = old / "Scarb.toml"
    manifest.write_text(manifest.read_text().replace("[dependencies]", 'cairo-version = "=2.6.3"\n\n[dependencies]'))
    require(t.check(old, old)["asked_cairo"] == {"old": "=2.6.3", "new": "=2.6.3"}, "the report names the version")
    done = t.hc_run(old, old)
    require("asks for Cairo =2.6.3" in done.stdout and done.returncode == FINE, done.stdout + done.stderr)
    # Comments, conditions and constants that look like storage to a reader of text.
    tricky = """
// #[storage] struct Storage { fake: u8 }
#[starknet::contract]
mod Old {
    use starknet::storage::StoragePointerReadAccess;
    const N: usize = 3;
    #[cfg(test)]
    #[storage]
    struct Storage { only_in_tests: u8 }
    #[cfg(not(test))]
    #[storage]
    struct Storage {
        // y: u8, #[flat]
        x: [u8; N], // z: u8,
        // The compiler does not look at a condition here, so this variable is there.
        #[cfg(test)] always: u8,
    }
    #[external(v0)] fn x(self: @ContractState) -> [u8; N] { self.x.read() }
}
"""
    report = t.pair("tricky", tricky, tricky.replace("N: usize = 3", "N: usize = 1 + 1"))
    got = {v["name"]: v["result"] for v in row(report, "Old")["variables"]}
    require(got == {"x": "changed", "always": "same"}, f"comments, cfg and constants: {got}")
    return "legacy maps, comments, cfg and constants"


# Which contracts

SMALL = "#[starknet::contract] mod NAME { #[storage] struct Storage { x: TYPE } }\n"


def small(name: str, ty: str = "u8") -> str:
    return SMALL.replace("NAME", name).replace("TYPE", ty)


def choice(t: Test) -> str:
    report = t.pair("lost", small("A") + small("B"), small("A") + small("C"))
    got = {(row["name"], row["result"]) for row in report["contracts"]}
    require(got == {("A", "fits"), ("B", "changed"), ("C", "fits")}, f"a lost contract: {got}")
    old, new = t.scratch / "lost/old", t.scratch / "lost/new"
    done = t.hc_run(old, new)
    require("are the same: A\n" in done.stdout and "nothing to compare: C\n" in done.stdout, done.stdout)
    report = t.check(old, new, "--only", "A")
    require(report["result"] == "fits" and len(report["contracts"]) == 1, "--only")
    report = t.check(old, new, "--only", "B=C")
    require(report["result"] == "fits" and row(report, "C")["path"] == {"old": "app::B", "new": "app::C"}, "B=C")
    report = t.pair("moved", small("A"), "mod inner { " + small("A", "bool") + " }")
    require(row(report, "A")["path"]["new"] == "app::inner::A" and report["result"] == "changed", "a moved contract")
    done = t.hc_run(old, new, "--only", "Nobody")
    require(done.returncode == ERROR and "app::A" in done.stderr, f"a wrong name must list the names: {done.stderr}")

    # Two packages build one contract, and one of them with a feature that changes its storage. Both orders of names.
    def workspace(path: Path, user: str, wide: str) -> Path:
        library = MANIFEST.replace("app", "library").replace("EDITION", "2024_07")
        library = library.replace("[dependencies]", "[lib]\n\n[features]\nwide = []\n\n[dependencies]")
        application = MANIFEST.replace("app", user).replace("EDITION", "2024_07")
        application = application.replace('starknet = "2.22.0"', 'starknet = "2.22.0"\nlibrary = { path = "../library",'
                                          ' features = ["wide"] }') + 'build-external-contracts = ["library::C"]\n'
        types = "".join(f"#[cfg({cfg})] type T = {ty};\n" for cfg, ty in (("feature: 'wide'", wide),
                                                                         ("not(feature: 'wide')", "u8")))
        source = types + small("C", "super::T")
        for name, manifest, text in (("library", library, source), (user, application, "pub mod x {}")):
            (path / name / "src").mkdir(parents=True)
            (path / name / "Scarb.toml").write_text(manifest)
            (path / name / "src/lib.cairo").write_text(text)
        (path / "Scarb.toml").write_text(f'[workspace]\nmembers = ["{user}", "library"]\n')
        return path

    for user in ("first", "z_last"):
        old, new = (workspace(t.scratch / f"twice-{user}" / side, user, ty) for side, ty in
                    (("old", "u64"), ("new", "ByteArray")))
        report = t.check(old, new)
        got = row(report, "C")
        require(report["result"] == "unknown" and not got["variables"], f"two builds: {report['contracts']}")
        require(findings(got, "source") == {"old": "unknown", "new": "unknown"}, f"two builds: {got['findings']}")
        require(t.check(old, new, "--package", user)["result"] == "changed", "the build of the application")
        require(t.check(old, new, "--package", "library")["result"] == "fits", "the build of the library")
        # Without the feature in the types, both builds are the same.
        old, new = (workspace(t.scratch / f"same-{user}" / side, user, "u8") for side in ("old", "new"))
        require(t.check(old, new)["result"] == "fits", "two equal builds are one")
    # The old source has a second contract of the library, and only the new manifest names it.
    for side in (old, new):
        with (side / "library/src/lib.cairo").open("a") as file:
            file.write(small("D"))
    with (new / user / "Scarb.toml").open("r+") as file:
        text = file.read().replace('["library::C"]', '["library::C", "library::D"]')
        file.seek(0)
        file.write(text)
    report = t.check(old, new, "--package", user)
    require(findings(row(report, "D"), "source") == {"old": "unknown"}, f"a contract without a build: {report['contracts']}")

    # A library that the old project uses, and whose contract only the new manifest builds.
    def user(path: Path, ty: str, builds: str = "", library: str = "", linked: bool = True,
             more: dict | None = None) -> Path:
        manifest = MANIFEST.replace("EDITION", "2024_07") + builds
        if linked:
            manifest = manifest.replace('starknet = "2.22.0"', 'starknet = "2.22.0"\nlibrary = { path = "../library" }')
        lib = MANIFEST.replace("app", "library").replace("EDITION", "2024_07").replace("[[target.starknet-contract]]", "[lib]")
        for name, text, source in (("app", manifest, small("A")), ("library", lib, library or small("C", ty))):
            (path / name / "src").mkdir(parents=True)
            (path / name / "Scarb.toml").write_text(text)
            (path / name / "src/lib.cairo").write_text(source)
        for name, source in (more or {}).items():
            file = path / f"library/src/{name}.cairo"
            file.parent.mkdir(exist_ok=True)
            file.write_text(source)
        (path / "Scarb.toml").write_text('[workspace]\nmembers = ["app", "library"]\n')
        return path

    builds = 'build-external-contracts = ["library::C"]\n'
    new = user(t.scratch / "unbuilt/new", "ByteArray", builds)
    for name, args, kind in (
        ("dependency", {}, "source"),
        ("feature", {"library": "#[cfg(feature: 'wide')]\n" + small("C")}, "source"),
        ("file", {"library": "#[cfg(feature: 'wide')]\nmod inner;\n" + small("D")}, None),
        # The file of a module that is off, with the contract at another path.
        ("off", {"library": "#[cfg(feature: 'wide')]\nmod inner;\n" + small("D"), "more": {"inner": small("C")}}, "contract"),
        ("off-path", {"library": "#[cfg(feature: 'wide')]\n#[path(\"x/y.cairo\")]\nmod inner;\n" + small("D"),
                      "more": {"x/y": small("C")}}, "contract"),
        ("off-deeper", {"library": "#[cfg(feature: 'wide')]\nmod inner;\n" + small("D"),
                        "more": {"inner": "mod deep;", "inner/deep": small("C")}}, "contract"),
        # Nobody deploys what is only there in tests.
        ("off-test", {"library": "#[cfg(test)]\nmod inner;\n" + small("D"), "more": {"inner": small("C")}}, None),
        ("off-other", {"library": "#[cfg(feature: 'wide')]\nmod inner;\n" + small("D"), "more": {"inner": small("E")}}, None),
        ("deeper", {"library": "mod x { #[cfg(feature: 'wide')] mod y { " + small("C") + " } }"}, "contract"),
        # No target of the old project uses the library.
        ("unread", {"linked": False}, "contract"),
        ("other", {"library": small("D")}, None),
    ):
        report = t.check(user(t.scratch / "unbuilt" / name, "u8", **args), new)
        found = row(report, "C")
        want = {} if kind is None else {"old" if kind == "source" else "": "unknown"}
        require(findings(found, kind or "source") == want, f"unbuilt {name}: {found}")
        require((found["result"] == "fits") == (kind is None), f"unbuilt {name}: {found}")
    # The file of a module that is off is not read, and the new contract is in this module.
    inner = "mod inner { " + small("C") + " }"
    new = user(t.scratch / "unbuilt/new-file", "u8", builds.replace("::C", "::inner::C"), inner)
    report = t.check(t.scratch / "unbuilt/file", new)
    require(findings(row(report, "C"), "source") == {"old": "unknown"}, f"a file that nobody read: {report['contracts']}")
    return "lost, moved and renamed contracts, contracts with two builds, and contracts without a build"


# Reviewed findings


def expected(t: Test) -> str:
    old_source = SMALL.replace("NAME", "A").replace("x: TYPE", "x: u8, y: u8, z: u16")
    report = t.pair("expected", old_source, old_source.replace("y: u8, z: u16", "z: u8"))
    require(findings(row(report, "A"), "storage") == {"y": "removed", "z": "changed"}, f"{report}")
    old, new = t.scratch / "expected/old", t.scratch / "expected/new"
    listed = t.scratch / "expected.txt"

    def result(text, *pair):
        listed.write_text(text)
        return t.check(*(pair or (old, new)), "--accept", listed)

    def lines(report, *reasons):
        found = [finding.get("accept_line") for row in report["contracts"] for finding in row["findings"]]
        require(len(found) == len(reasons) and None not in found, f"the lines to accept: {found}")
        return [f"{line} # {reason}\n" for line, reason in zip(found, reasons)]

    y, z = lines(report, "nobody read it", "all are below 256")
    require(y.startswith("A storage y = removed ") and z.startswith("A storage z = changed "), f"{y}{z}")
    require(result(y)["result"] == "changed", "z is still open")
    both = y + z
    report = result(both)
    require(report["result"] == "fits" and not report["unused_lines"], "both are reviewed")
    require(row(report, "A")["findings"][0]["accepted"]["reason"] == "nobody read it", "the reason is in the report")
    require(row(report, "A")["counts"]["changed"] == 1, "a reviewed change stays a change")
    unused = result(both + "A storage w = removed 0123456789ab # old\n")["unused_lines"]
    require([line["changed"] for line in unused] == [False], "a line that nothing needs")
    require(result(both.replace("z = changed", "z = unknown"))["result"] == "changed", "another result is not reviewed")
    # The line has to hold for a change of this variable only, and not for the next one.
    smaller = project(t.scratch / "expected/smaller", old_source.replace("y: u8, z: u16", "z: bool"))
    report = result(both, old, smaller)
    require(report["result"] == "changed" and [line["changed"] for line in report["unused_lines"]] == [True], f"{report}")
    require("Review it again" in t.hc_run(old, smaller, "--accept", listed).stdout, "the text names an old line")
    require("A storage z = changed " in t.hc_run(old, smaller).stdout, "the text has the line to accept")
    for text in ("A storage y = removed", "A storage y # x", "A storage y = same # x", "A storage y = removed # x",
                 "A source new = unknown 0123456789ab # x"):
        listed.write_text(text)
        done = t.hc_run(old, new, "--accept", listed)
        require(done.returncode == ERROR and "expected.txt:1" in done.stderr, f"{text}: {done.stderr}")
    page, full = t.scratch / "page.md", t.scratch / "full.json"
    done = t.hc_run(old, new, "--markdown", page, "--report", full)
    require(done.returncode == FINDING and "changed" in done.stdout and "is not a proof" in done.stdout, done.stdout)
    require("storage z" in page.read_text() and str(t.scratch) not in page.read_text(), page.read_text())
    require(json.loads(full.read_text())["result"] == "changed", "--report")

    # A source without an answer has no line, also next to one that somebody accepted.
    slot = """#[external(v0)] fn raw(ref self: ContractState, at: felt252) {
        let _ = at;
        starknet::syscalls::storage_write_syscall(0, ADDRESS.try_into().unwrap(), 7).unwrap_syscall(); MORE
    }"""
    def raw(name, address="0x1234", more="", storage=""):
        entries = slot.replace("ADDRESS", address).replace("MORE", more)
        return project(t.scratch / "accept" / name, vault(storage, entries=entries))

    page = t.scratch / "new.md"
    enum = "#[allow(starknet::store_no_default_variant)]\n#[derive(Copy, Drop, starknet::Store)] enum E { A, B }\n"
    late = project(t.scratch / "accept/late", enum + small("A").replace("x: u8", "x: u8, e: super::E"))
    done = t.hc_run(project(t.scratch / "accept/early", small("A")), late, "--markdown", page)
    require("it is new, and its type cannot be read" in page.read_text() and "is E now" not in done.stdout, done.stdout)
    base = project(t.scratch / "accept/base", vault())
    first = raw("first")
    known = "".join(lines(t.check(base, first), "a private slot"))
    require(result(known, base, first)["result"] == "fits", "the finding that somebody read")
    broken = project(t.scratch / "accept/broken", vault("x: Missing,"))
    report = t.check(base, broken)
    require([finding.get("accept_line") for finding in row(report, "Vault")["findings"]] == [None], f"{report['contracts']}")
    require(result(known, base, broken)["result"] == "unknown", "a broken source is accepted")
    # Another address, another code behind the same words, and a new variable at the address.
    twice = "starknet::syscalls::storage_write_syscall(0, 0x99.try_into().unwrap(), 7).unwrap_syscall();"
    for name, args in (("second", {"more": twice}), ("other-value", {"more": "let _: u8 = (at + 1).try_into().unwrap();"}),
                       ("other-variable", {"storage": "flag: u8,"})):
        require(result(known, base, raw(name, **args))["result"] == "unknown", f"an old line covers {name}")
    one, two = raw("computed", "at"), raw("computed-otherwise", "(at + 1)")
    require(result("".join(lines(t.check(base, one), "x")), base, two)["result"] == "unknown", "another computed address")
    named = 'selector!("fee")'
    old = raw("named", named)
    third = raw("named-variable", named, storage="fee: u64,")
    known = "".join(lines(t.check(base, old), "no variable has it"))
    require(result(known, old, third)["result"] == "unknown", "a line from before the variable")
    # Code elsewhere in the contract changes nothing for a finding about this entry point.
    other = vault(entries=slot.replace("ADDRESS", "0x1234").replace("MORE", ""), swap=[("+ more", "+ more + 1")])
    known = "".join(lines(t.check(base, first), "a private slot"))
    require(result(known, base, project(t.scratch / "accept/elsewhere", other))["result"] == "fits", "code elsewhere")
    # An event whose struct changes once more, inside of a type that has the same name.
    told = """#[derive(Drop, Serde, starknet::Store)] pub struct Inner { pub a: u8MORE }
#[starknet::contract] mod V {
    #[storage] struct Storage { x: u8 }
    #[event] #[derive(Drop, starknet::Event)] pub enum Event { Told: Told }
    #[derive(Drop, starknet::Event)] pub struct Told { pub inner: super::Inner }
}"""
    three = [project(t.scratch / "accept" / f"event-{at}", told.replace("MORE", more)) for at, more in
             enumerate(("", ", pub b: u8", ", pub b: u8, pub c: u8"))]
    report = t.check(*three[:2])
    require(set(findings(row(report, "V"), "event")) == {"Told"}, f"an event: {report['contracts']}")
    known = "".join(lines(report, "read"))
    require(result(known, *three[:2])["result"] == "fits", "the event that somebody read")
    require(result(known, three[0], three[2])["result"] == "changed", "an old line covers another form of an event")
    # Two contracts with one name have two marks.
    same = "mod a { " + small("V") + " }\nmod b { " + small("V") + " }\n"
    pair = [project(t.scratch / "accept" / side, text) for side, text in
            (("both-old", same), ("both-new", same.replace("x: u8", "x: ByteArray")))]
    known = lines(t.check(*pair), "a", "b")
    require(known[0].split("#")[0] != known[1].split("#")[0], f"one line for two contracts: {known}")
    require(result(known[0], *pair)["result"] == "changed", "a line covers another contract with this name")
    return "files of --accept, Markdown and reports"


# Errors

# The code of `Near` says nothing about `T`, and `get` reads one.
NEAR = """use starknet::storage_access::StorageBaseAddress;
use starknet::{Store, SyscallResult};
#[derive(Copy, Drop)] pub struct Near<T> { pub base: StorageBaseAddress }
pub impl NearStore<T> of Store<Near<T>> {
    fn read(address_domain: u32, base: StorageBaseAddress) -> SyscallResult<Near<T>> { Ok(Near { base }) }
    fn write(address_domain: u32, base: StorageBaseAddress, value: Near<T>) -> SyscallResult<()> { Ok(()) }
    fn read_at_offset(address_domain: u32, base: StorageBaseAddress, offset: u8) -> SyscallResult<Near<T>> { Ok(Near { base }) }
    fn write_at_offset(address_domain: u32, base: StorageBaseAddress, offset: u8, value: Near<T>) -> SyscallResult<()> { Ok(()) }
    fn size() -> u8 { 1 }
}
#[generate_trait] pub impl NearImpl<T, +Store<T>, +Drop<T>> of NearTrait<T> {
    fn get(self: @Near<T>) -> T { Store::<T>::read_at_offset(0, *self.base, 1).unwrap() }
}
"""
NEAR_USER = """#[allow(starknet::store_no_default_variant)]
#[derive(Copy, Drop, starknet::Store)] pub enum E { VARIANTS }
#[starknet::contract] mod A {
    use near::{Near, NearTrait};
    use starknet::storage::*;
    #[storage] struct Storage { l: Near<super::E> }
    #[external(v0)] fn look(self: @ContractState) -> felt252 {
        match self.l.read().get() { super::E::A => 'A', super::E::B => 'B' }
    }
}
"""


def errors(t: Test) -> str:
    good = project(t.scratch / "good", small("A"))
    broken = project(t.scratch / "broken", small("A") + "fn f() -> u8 { 1_u16 }")
    for pair, side in (((good, broken), "new"), ((broken, good), "old")):
        report = t.check(*pair)
        # The error is in the body of a function, so the variables have an answer. The whole has none.
        require(report["result"] == "unknown" and row(report, "A")["counts"]["same"] == 1, f"{report['contracts']}")
        require(findings(row(report, "A"), "source") == {side: "unknown"}, f"a broken source: {report['contracts']}")
    # A broken `use` of one item leaves the types alone, and an error in a type or a `use` with a star does not.
    for at, (text, shown) in enumerate((("use core::gone::nothing;", True), ("use core::gone::*;", False),
                                        ("struct S { x: Gone }", False), ("const N: u8 = gone();", False),
                                        ("impl I of Gone {}", False), ("fn f(x: Gone) {}", False))):
        report = t.check(good, project(t.scratch / f"error-{at}", small("A") + text))
        require(report["result"] == "unknown", f"an error gives a safe answer: {text}")
        require(bool(row(report, "A")["variables"]) == shown, f"{text}: {report['contracts']}")
    # The type that the broken name stands for is not known.
    needs = "use core::gone::Thing;\n" + small("A").replace("struct Storage", "use super::Thing; #[storage] struct Storage")
    needs = needs.replace("#[storage] use super", "use super").replace("x: u8", "x: Thing")
    report = t.check(good, project(t.scratch / "needs", needs))
    got = [v["result"] for v in row(report, "A")["variables"]]
    require("same" not in got and "compatible" not in got, f"a type without a name: {report['contracts']}")
    pair = [project(t.scratch / name, small("A") + small("B") + "struct S { x: Gone }") for name in ("one", "two")]
    done = t.hc_run(*pair)
    require(done.returncode == UNKNOWN and "the same for: B" in done.stdout, f"one error is one row: {done.stdout}")
    require("app::A" in done.stdout and str(t.scratch) not in done.stdout and "Cairo 2.22.0" in done.stdout, done.stdout)
    # The compiler does not list a contract that it cannot find. So nobody knows that it is new or gone.
    lost = project(t.scratch / "lost-file", "mod gone;\n" + small("B"))
    for pair, side in (((good, lost), "new"), ((lost, good), "old")):
        report = t.check(*pair)
        require(findings(row(report, "A"), "source") == {side: "unknown"}, f"a missing file: {report['contracts']}")
        require(str(t.scratch) not in json.dumps(report["contracts"]), "a message has a private path")
    nothing = project(t.scratch / "no-contract", "fn f() {}")
    require(t.check(nothing, good)["result"] == "unknown", "an old version without a contract")
    require(t.check(good, nothing)["result"] == "changed", "a new version without a contract")
    # An error in the type of a dependency counts too, next to a harmless one in the contract.
    shared = t.scratch / "shared"
    (shared / "src").mkdir(parents=True)
    (shared / "Scarb.toml").write_text('[package]\nname = "shared"\nversion = "0.1.0"\nedition = "2024_07"\n')
    uses = project(t.scratch / "uses", small("A") + "fn f() -> u8 { 1_u16 }")
    with (uses / "Scarb.toml").open("a") as file:
        file.write('\n[dependencies.shared]\npath = "../shared"\n')
    for text, shown in (("pub struct T { pub x: u8 }", True), ("pub struct T { pub x: Gone }", False)):
        (shared / "src/lib.cairo").write_text(text)
        report = t.check(good, uses)
        require(report["result"] == "unknown", "an error gives a safe answer")
        require(bool(row(report, "A")["variables"]) == shown, f"{text}: {report['contracts']}")
    # A build plugin can add storage, and the command does not run it. Only the user can say that it adds none.
    plugin = t.scratch / "helper"
    (plugin / "src").mkdir(parents=True)
    (plugin / "Scarb.toml").write_text('[package]\nname = "helper"\nversion = "0.1.0"\nedition = "2024_07"\n[cairo-plugin]\n')
    (plugin / "Cargo.toml").write_text('[package]\nname = "helper"\nversion = "0.1.0"\nedition = "2021"\n')
    (plugin / "src/lib.rs").write_text("")
    helped = project(t.scratch / "helped", small("A"))
    with (helped / "Scarb.toml").open("a") as file:
        file.write('\n[dependencies.helper]\npath = "../helper"\n')
    report = t.check(good, helped)
    require(findings(row(report, "A"), "source") == {"new": "unknown"}, f"a build plugin: {report['contracts']}")
    require("helper" in row(report, "A")["findings"][0]["text"], "the finding must name the plugin")
    require(t.check(good, helped, "--trust-plugin", "other")["result"] == "unknown", "another plugin is trusted")
    report = t.check(good, helped, "--trust-plugin", "helper")
    require(report["result"] == "fits" and report["trusted_plugins"] == ["helper"], f"a trusted plugin: {report}")
    require("rests on your word" in t.hc_run(good, helped, "--trust-plugin", "helper").stdout, "the text must say it")
    require(t.check(good, good, "--trust-plugin", "helper")["trusted_plugins"] == [], "no plugin, nothing to trust")
    # The plugin can have written a contract in the old version that only the new source shows.
    more = project(t.scratch / "more", small("A") + small("B"))
    report = t.check(helped, more)
    require(findings(row(report, "B"), "source") == {"old": "unknown"}, f"a contract of a plugin: {report['contracts']}")
    require(row(t.check(helped, more, "--trust-plugin", "helper"), "B")["result"] == "fits", "a new contract")
    text = project(t.scratch / "syntax", "#[starknet::contract] mod A { #[storage] struct Storage { x: } }")
    require(t.check(good, text)["result"] == "unknown", "a source with a syntax error")
    done = t.hc_run(good, t.scratch / "nothing")
    require(done.returncode == ERROR and "is not a Scarb project" in done.stderr, done.stderr)
    done = t.hc_run(good, good, env={"HC_ORACLE": "/nothing/hc-oracle"})
    require(done.returncode == ERROR and "HC_ORACLE" in done.stderr, done.stderr)
    # A list in a package of its own leads to cells with values of the type of the contract.
    near = t.scratch / "near"
    (near / "src").mkdir(parents=True)
    (near / "Scarb.toml").write_text(MANIFEST.replace("app", "near").replace("EDITION", "2024_07")
                                     .replace("[[target.starknet-contract]]", "[lib]"))
    (near / "src/lib.cairo").write_text(NEAR)
    pair = []
    for name, variants in (("near-old", "A, B"), ("near-new", "#[default] A, B")):
        pair.append(project(t.scratch / name, NEAR_USER.replace("VARIANTS", variants)))
        with (pair[-1] / "Scarb.toml").open("a") as file:
            file.write('\n[dependencies.near]\npath = "../near"\n')
    report = t.check(*pair)
    require(findings(row(report, "A"), "storage") == {"l": "unknown"}, f"a type in another package: {report['contracts']}")
    return "broken sources, types in other packages and missing programs"


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("hc", type=Path, nargs="?", default=TARGET / "hc")
    parser.add_argument("oracle", type=Path, nargs="?", default=TARGET / "hc-oracle")
    selection = Selection(parser, GROUPS)
    options = parser.parse_args()
    selection.read(options.only)
    with tempfile.TemporaryDirectory(prefix="hc-upgrade-") as scratch:
        test = Test(Path(scratch).resolve(), options.hc, options.oracle)
        done = [globals()[group](test) for group in GROUPS if group in selection]
        selection.summary(f"hc upgrade-check: {test.count} reports. " + ". ".join(done))


if __name__ == "__main__":
    main()
