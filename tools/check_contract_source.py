"""Compare contracts, as they are written in Cairo, with their classes from the pinned compiler.

`hc-check contract-source` derives the wrapper and the storage access of each entry point from the source, and compares
it with the compiled class down to CASM (docs/spec/24-source-to-sierra.md, section 24.8). This tool

* asks it about the 17 pinned example contracts, about ERC20Upgradeable of OpenZeppelin and about our own contracts, and
  compares the answers with conformance/contract-source/coverage.json (`--update` writes the file),
* gives it classes and sources with a change, which it must refuse at the changed entry points and only there,
* runs sequences of calls on one state with the testing host of cairo-lang-runner 2.22.0, and compares every system call
  and result with the evaluator of the source. This part is a comparison and no proof.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, replace
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
from _common import UPSTREAM_VERSION, sha256_file, upstream_crate  # noqa: E402
from check_contract_class import call, compile_class, put  # noqa: E402
from starknet_host_script import require, strings, text  # noqa: E402

FOLDER = ROOT / "conformance/contract-source"
RECORD = FOLDER / "coverage.json"
WRAPPER = FOLDER / "wrapper.cairo"
THEOREM = "HairyCairoChecker.V1.Contract.follows"
CONSTRUCTOR = "1159040026212278395030414237414753050475174923702621880048416706425641521556"
# The edition of a package that names none.
OLDEST = "2023_01"
EXAMPLE = "new_syntax_test_contract__counter_contract"
ERC20 = "erc20__erc_20"
OPENZEPPELIN = "openzeppelin__ERC20Upgradeable"
ZEPPELIN = FOLDER / "openzeppelin"
# The class of the build that shared work on ERC20 is about. Its README says how it was made.
ZEPPELIN_CLASS = "d47967231299940aa582bddb4b1af1891f09abe3428e53a7c4386f112a1f523b"


@dataclass(frozen=True)
class Source:
    """The files of a contract. `modules` has the other files by the paths of their modules."""
    path: Path
    contract: str
    at: str = "crate"
    modules: tuple = ()
    # Without an edition the compiler takes the oldest.
    edition: str | None = None

    def files(self):
        return [(self.at, self.path), *self.modules]

    def options(self):
        return ["--contract", self.contract, "--at", self.at,
                *(str(x) for m, path in self.modules for x in ("--module", m, path))]


def package(name, folder, *modules):
    """Files of a package: `a::b` is in `a/b.cairo`, and the package itself in `lib.cairo`."""
    return ((name, folder / "lib.cairo"), *((f"{name}::{m}", folder / f"{m.replace('::', '/')}.cairo") for m in modules))


COUNTER = Source(FOLDER / "counter.cairo", "counter")
TOKEN = Source(FOLDER / "token.cairo", "token", edition="2024_07")
BRANCHES = Source(FOLDER / "branches.cairo", "branches", at="unit", edition="2024_07")
LEDGER = Source(ROOT / "conformance/contract-class/ledger.cairo", "ledger")
POOL = Source(FOLDER / "pool/pool.cairo", "pool", at="unit", modules=package("parts", FOLDER / "pool/parts", "gate", "purse"),
              edition="2024_07")

# A change of counter.cairo, and the entry points that it changes.
CHANGES = {
    "operands of a difference swapped": ([("total - amount", "amount - total")], {"take"}),
    "a sum for a difference": ([("total - amount", "total + amount")], {"take"}),
    "a write to the other variable": ([("self.last.write(last)", "self.total.write(1)")], {"close"}),
    "a read of the other variable": ([("self.last.read()", "self.total.read().into()")], {"last"}),
    "a write left out": ([("self.last.write(amount.into());", "")], {"take"}),
    "two writes in the other order": ([("self.total.write(rest);\n            self.last.write(amount.into());",
                                       "self.last.write(amount.into());\n            self.total.write(rest);")], {"take"}),
    "a write before the panic": ([("let rest = total - amount;", "self.last.write(1); let rest = total - amount;")],
                                 {"take"}),
    "a write also in the other branch": ([("self.last.write(last);\n            }",
                                          "self.last.write(last);\n            } else { self.last.write(0); }")], {"close"}),
    "the other branch": ([("self.total.read() == 0", "self.total.read() != 0")], {"close"}),
    "another constant": ([("self.total.read() == 0", "self.total.read() == 1")], {"close"}),
    "another result": ([("            rest\n", "            total\n")], {"take"}),
    "a second read": ([("self.total.write(total + amount)",
                       "let _again = self.total.read();\n            self.total.write(total + amount)")], {"add"}),
    "a parameter of another type": ([("first: u128", "first: u64"), ("write(first)", "write(first.into())")],
                                    {"constructor"}),
    "one more parameter": ([("first: u128", "first: u128, _more: felt252")], {"constructor"}),
}
SET = "self.allowances.write((owner, spender), amount);"
ALLOWED = "self.emit(Allowed { owner, spender, amount });"
CREDIT = "self.balances.write(to, self.balances.read(to) + amount);"
DEBIT = "self.balances.write(from, self.balances.read(from) - amount);"
MOVES, SETS = {"send", "send_from"}, {"allow", "send_from"}
# The same for token.cairo: maps, events, the caller and helper functions.
TOKEN_CHANGES = {
    "keys of a read in another order": ([("self.allowances.read((owner, spender))\n        }", "self.allowances.read((spender, owner))\n        }")],
                                        {"allowed"}),
    "keys of a write in another order": ([(SET, SET.replace("owner, spender", "spender, owner"))], SETS),
    "maps nested in another order": ([("Map<ContractAddress, Map<u8, u128>>", "Map<u8, Map<ContractAddress, u128>>"),
                                      (".entry(who).entry(slot)", ".entry(slot).entry(who)"),
                                      (".entry(caller).entry(slot)", ".entry(slot).entry(caller)")], {"noted", "note"}),
    "a wrong key": ([("self.balances.read(to) + amount", "self.balances.read(from) + amount")], MOVES),
    "another map": ([("notes: Map", "remarks: Map"), ("self.notes.", "self.remarks.")], {"noted", "note"}),
    "halves of a word swapped": ([("            self.balances.read(who)\n",
                                   "            let all = self.balances.read(who);\n            u256 { low: all.high, high: all.low }\n")],
                                 {"balance"}),
    "a read before a write that may be to the same cell": (
        [(DEBIT, "let there = self.balances.read(to); " + DEBIT), (CREDIT, "self.balances.write(to, there + amount);")], MOVES),
    "an event left out": ([(ALLOWED, "")], SETS),
    "an event before the write": ([(SET, ALLOWED), (f"{ALLOWED}\n            {ALLOWED}", f"{ALLOWED}\n            {SET}")], SETS),
    "a field of an event left out": ([("owner: ContractAddress,\n        spender: ContractAddress,\n        amount",
                                       "owner: ContractAddress,\n        amount"),
                                      ("Allowed { owner, spender, amount }", "Allowed { owner, amount }")], SETS),
    "fields of an event in another order": ([("spender: ContractAddress,\n        amount: u256,\n    }",
                                              "amount: u256,\n        spender: ContractAddress,\n    }")], SETS),
    "a key of an event as data": ([("#[key]\n        owner", "owner")], SETS),
    "values of an event swapped": ([("Sent { from, to, amount }", "Sent { from: to, to: from, amount }")], MOVES),
    "another name of an event": ([("Sent: Sent", "Moved: Sent")], {"constructor"} | MOVES),
    "a constant for the caller": ([("let caller = get_caller_address();\n            self.move",
                                    "let caller: ContractAddress = Zero::zero();\n            self.move")], {"send"}),
    "the contract for the caller": ([("let caller = get_caller_address();\n            self.notes",
                                      "let caller = starknet::get_contract_address();\n            self.notes")], {"note"}),
    "a test for zero turned round": ([("!to.is_zero()", "to.is_zero()")], MOVES),
    "a test for zero left out": ([("assert(!to.is_zero(), 'to nobody');", "")], MOVES),
    "a test in a helper of the other half": ([("left.high !=", "left.low !=")], {"send_from"}),
    "a helper left out": ([("self.spend(from, caller, amount);", "let _ = caller;")], {"send_from"}),
    "arguments of a helper swapped": ([("self.move(caller, to, amount)", "self.move(to, caller, amount)")], {"send"}),
}
BEFORE = "            Hooks::before(ref self, to, amount);\n"
REPLACE = "            starknet::syscalls::replace_class_syscall(class).unwrap_syscall();\n"
# The same for the contract in pool/, which is made of components.
POOL_CHANGES = {
    "a hook left out": ([(BEFORE, "")], {"fill"}),
    "a hook behind the writes": ([(BEFORE, ""), ("            Hooks::after", BEFORE + "            Hooks::after")], {"fill"}),
    "another hook": ([("fn before(ref self: PurseComponent", "fn after(ref self: PurseComponent")], {"fill"}),
    "a check left out of the hook": ([("            assert(!to.is_zero(), 'to nobody');\n", "")], {"fill"}),
    "another storage variable of the component": ([("self.limit.read()", "self.total.read()")], {"fill"}),
    "a storage variable of the component with another name": (
        [("pub total: u256", "pub sum: u256"), ("self.total.", "self.sum.")], {"fill", "total"}),
    "a call of a component left out": ([("self.gate.open(keeper);\n        self.purse", "self.purse")], {"constructor"}),
    "the check of a component left out": ([("            self.gate.check();\n            self.purse", "            self.purse")], {"fill"}),
    "`#[flat]` left out": ([("        #[flat]\n", "")], {"fill"}),
    "`#[flat]` added": ([("        GateEvent: Gate", "        #[flat]\n        GateEvent: Gate")], {"constructor", "hand_over"}),
    "a variant of the contract with another name": ([("GateEvent", "DoorEvent")], {"constructor", "hand_over"}),
    "a variant of the component with another name": ([("        Added: Added", "        More: Added")], {"fill"}),
    "another constant of a module": ([("'the purse is full'", "'full'")], {"fill"}),
    "zero for the largest number": ([("num::traits::Bounded", "num::traits::Zero"), ("Bounded::MAX", "Zero::zero()")], {"fill"}),
    "another function behind an embedded one": ([("            Purse::total(self)\n", "            Purse::held(self, starknet::get_contract_address())\n")],
                                               {"total"}),
    "another constant of the contract for a component": ([("const UNIT: u8 = 6", "const UNIT: u8 = 7")], {"unit"}),
    "a class that is not checked": ([("            assert(class.is_non_zero(), 'no class');\n", "")], {"swap"}),
    "a class that is not replaced": ([(REPLACE, "")], {"swap"}),
    "a class that is replaced twice": ([(REPLACE, REPLACE + REPLACE)], {"swap"}),
}
ALIAS = "impl GateInner = GateComponent::InnerImpl<ContractState>;"
HOOKS = "    impl Hooks of"
CONFIG_ = "    impl Config of PurseComponent::Config {"
PURSE = {"constructor", "fill", "held", "total", "unit"}
GATED = {"constructor", "fill", "hand_over"}
# A function of a component with the name of the entry point `fill`, and an impl for the contract with a third function of this name.
NAMESAKE = [("fn open(ref self: ComponentState", "fn fill(ref self: ComponentState"), ("self.gate.open(", "self.gate.fill(")]
AGAIN = [("        fn check(self: @ComponentState", "        fn again(ref self: ComponentState<TContractState>, keeper: ContractAddress) {\n            self.fill(keeper);\n        }\n\n        fn check(self: @ComponentState")]


def third(state):
    """Use the trait's parameter in the interface and the concrete state in the impl."""
    def head(ty):
        return f"fn fill(self: {state.format(state=ty)}, keeper: starknet::ContractAddress)"
    return NAMESAKE + [("/// Lets one caller in.\n", f"pub trait IThird<T> {{\n    {head('T')};\n}}\n/// Lets one caller in.\n"),
                       (CONFIG_, f"    impl Third of parts::gate::IThird<ContractState> {{\n        {head('ContractState')} {{}}\n    }}\n\n" + CONFIG_)]


# Changes of pool/ after which the reader still accepts every entry point with the class of the changed source.
POOL_READ = {
    "a function of a component with the name of an entry point": NAMESAKE,
    "the same, and another function of the component calls it": (
        NAMESAKE + AGAIN + [("self.gate.check();\n            self.gate.fill(keeper);", "self.gate.check();\n            self.gate.again(keeper);")]),
    "the same, and the contract never calls it itself": NAMESAKE + AGAIN + [("self.gate.fill(keeper);", "self.gate.again(keeper);")],
}
# Constructs in pool/ that the reader does not know: the change, a part of the reason, and the entry points that use it. An empty
# set stands for all of them. The compiler accepts each source, so a removed declaration has another one behind it.
POOL_UNREAD = {
    "`#[cfg(test)]` on an impl of the hooks": (
        [(HOOKS, "    #[cfg(test)]\n    impl Hooks of PurseComponent::HooksTrait<ContractState> {}\n\n" + HOOKS)], "attribute", set()),
    "`#[cfg(test)]` on a hook": ([("        fn before(ref self: PurseComponent", "        #[cfg(test)]\n        fn before(ref self: PurseComponent")], "cfg", set()),
    "`#[cfg(test)]` on a component": (
        [("#[starknet::component]\npub mod GateComponent", "#[cfg(test)]\n#[starknet::component]\npub mod GateComponent {}\n#[starknet::component]\npub mod GateComponent")],
        "GateComponent", set()),
    "`#[cfg(test)]` on a file": ([("pub mod gate;", "#[cfg(test)]\npub mod gate;\npub mod gate;")], "`gate` twice in module `parts`", set()),
    "`#[cfg(test)]` on an export": ([("pub use gate::", "#[cfg(test)]\npub use purse::PurseComponent as GateComponent;\npub use gate::")], "`GateComponent` twice", set()),
    "`#[cfg(test)]` on a function of a component": (
        [("        fn check(", "        #[cfg(test)]\n        fn check(self: @ComponentState<TContractState>) {}\n\n        fn check(")], "cfg", GATED),
    "`#[cfg(test)]` on a constant": ([("        pub const FULL", "        #[cfg(test)]\n        pub const FULL: felt252 = 'full';\n        pub const FULL")], "cfg", PURSE),
    "an export of everything": ([("pub use gate::GateComponent;", "pub use gate::*;")], "`*`", set()),
    "a macro in a function of a component": (
        [("            self.keeper.write(keeper);", "            self.keeper.write(keeper); let _x: u8 = consteval_int!(1 + 2);")], "macro", {"constructor", "hand_over"}),
    "a second impl for a constant, where the compiler does not look": (
        [("pub mod gate;", "pub mod gate;\nmod spare {\n    impl Spare of super::PurseComponent::Config {\n        const UNIT: u8 = 9;\n    }\n}")], "`Chosen::UNIT`", {"unit"}),
    "the same behind an import of everything": (
        [("pub mod gate;", "pub mod gate;\nmod names {\n    pub use super::PurseComponent::Config as Other;\n}\nmod spare {\n    use super::names::*;\n    pub impl Spare of Other {\n        const UNIT: u8 = 9;\n    }\n}")],
        "`Chosen::UNIT`", {"unit"}),
    "a function for the storage of a component with the name of an entry point": (
        third("starknet::storage::FlattenedStorage<starknet::storage::Mutable<GateComponent::Storage>>"), "two traits have", {"constructor", "hand_over"}),
    "`#[cfg(test)]` on an impl for a constant": (
        [(CONFIG_, "    #[cfg(test)]\n    impl Spare of PurseComponent::Config {\n        const UNIT: u8 = 9;\n    }\n\n" + CONFIG_)], "attribute", set()),
    "an impl of `Drop` for another type": (
        [("pub mod gate;", "pub mod gate;\nmod spare {\n    struct Spare {}\n    impl Dropped of Drop<Spare> {}\n}")], "a condition", GATED),
    "a class that replaces only sometimes": ([(REPLACE, "            if class.is_non_zero() {\n    " + REPLACE + "            }\n")], "", {"swap"}),
    "a result of a replaced class that nobody looks at": ([(REPLACE, REPLACE.replace("starknet::", "let _done = starknet::", 1).replace(".unwrap_syscall()", ""))], "", {"swap"}),
    "`unwrap` for a replaced class": ([(REPLACE, REPLACE.replace("unwrap_syscall", "unwrap"))], "", {"swap"}),
}
# The same for sources that the compiler rejects. The claim is not about them, but the reader sees what is wrong.
STATE_COLLISION = "a function for the state of a component with the name of an entry point"
POOL_INVALID = {
    "a second impl for the hooks": ([(HOOKS, "    impl More of PurseComponent::HooksTrait<ContractState> {}\n\n" + HOOKS)], "needs an impl of", {"constructor", "fill"}),
    "no impl for the hooks": ([("of PurseComponent::HooksTrait<ContractState>", "of PurseComponent::Other<ContractState>")], "impl `Hooks`", set()),
    "a second impl for a constant": ([(CONFIG_, "    impl Spare of PurseComponent::Config {\n        const UNIT: u8 = 9;\n    }\n\n" + CONFIG_)], "`Chosen::UNIT`", {"unit"}),
    "no impl for a constant": ([(CONFIG_, CONFIG_.replace("::Config", "::Other"))], "impl `Config`", set()),
    STATE_COLLISION: (third("@GateComponent::ComponentState<{state}>"), "two traits have", {"constructor", "hand_over"}),
    "a component without `#[substorage(v0)]`": ([("        #[substorage(v0)]\n        gate", "        gate")], "attributes of member `gate`", GATED),
    "the storage of another component": ([("gate: GateComponent::Storage", "gate: PurseComponent::Storage")], "another type than", GATED),
    "the events of another component": ([("GateEvent: GateComponent::Event", "GateEvent: PurseComponent::Event")], "another type than", GATED),
    "an impl for another state": ([(ALIAS, ALIAS.replace("<ContractState>", "<ContractState, Hooks>"))], "self.gate.", GATED),
    "a storage trait that is not imported": ([("    use starknet::storage::StoragePointerReadAccess;\n", "")], "without `use`", {"fill"}),
}
INNER = "#[generate_trait]\n    impl Inner of InnerTrait {"
SENT = "self.emit(Sent { from, to, amount });"
# The same as POOL_UNREAD for token.cairo.
UNREAD = {
    "`#[cfg(test)]` on a storage variable": ([("owner: ContractAddress,\n        balances", "#[cfg(test)]\n        other: ContractAddress,\n        owner: ContractAddress,\n        balances")], "cfg", set()),
    "`#[rename]` on a storage variable": ([("        balances: Map", "        #[rename(\"other\")]\n        balances: Map")], "string in double quotes", set()),
    "`#[flat]` on an event": (
        [("        Sent: Sent", "        #[flat]\n        Sent: Inside"),
         ("    #[derive(Drop, starknet::Event)]\n    struct Sent", "    #[derive(Drop, starknet::Event)]\n    enum Inside {\n        Sent: Sent,\n    }\n\n    #[derive(Drop, starknet::Event)]\n    struct Sent"),
         ("self.emit(Sent { from: Zero::zero(), to: owner, amount: supply });", "self.emit(Inside::Sent(Sent { from: Zero::zero(), to: owner, amount: supply }));"),
         (SENT, "self.emit(Inside::Sent(Sent { from, to, amount }));")], "`Inside`", {"constructor"} | MOVES),
    "`#[cfg(test)]` on a helper": ([("        fn spend", "        #[cfg(test)]\n        fn spend(ref self: ContractState) {}\n\n        fn spend")], "cfg", set()),
    "`#[cfg(test)]` on an impl of helpers": ([(INNER, "#[cfg(test)]\n    #[generate_trait]\n    impl Inner of InnerTrait {}\n\n    " + INNER)], "attribute", set()),
    "`#[cfg(test)]` on a field of an event": ([("        amount: u256,\n    }\n\n    #[constructor]",
                                               "        #[cfg(test)]\n        amount: u256,\n    }\n\n    #[constructor]")], "cfg", set()),
    "an import of everything": ([("use core::num::traits::Zero;", "use core::num::traits::*;")], "`*`", set()),
    "a function with the name of a system function": (
        [("starknet::{ContractAddress, get_caller_address}", "starknet::ContractAddress"),
         ("    #[generate_trait]", "    fn get_caller_address() -> ContractAddress { Zero::zero() }\n\n    #[generate_trait]")],
        "get_caller_address", set()),
    "a method `is_zero` of its own": ([(INNER, INNER.replace("Inner", "Own") + "fn is_zero(self: @ContractState) -> bool { false } }\n    " + INNER)],
                                     "method `is_zero`", {"constructor"} | MOVES),
    "a helper `emit`": ([(INNER, INNER + "\n        fn emit(self: @u8) {}\n")], "`emit`", set()),
    "two helpers of one name": ([(INNER, "#[generate_trait]\n    impl Other of OtherTrait { fn spend(self: @u8) {} }\n\n    " + INNER)], "function `spend`", set()),
    "an impl for a trait of the corelib": (
        [(INNER, "impl Mine of core::num::traits::Zero<Sent> {\n fn zero() -> Sent { Sent { from: Zero::zero(), to: Zero::zero(), amount: 0 } } "
          "fn is_zero(self: @Sent) -> bool { false } fn is_non_zero(self: @Sent) -> bool { true } }\n    " + INNER)], "of impl `Mine`", set()),
}
# Another storage address: the variable has another name, and every entry point that uses it changes.
RENAMED = [("last: felt252,\n    }", "final_: felt252,\n    }"), ("self.last.", "self.final_.")]
IMPL = "#[abi(embed_v0)]\n    impl Counter of super::ICounter<ContractState>"
MARKED = ("\n        fn ", "\n        #[external(v0)]\n        fn ")
# The same entry points, each with an attribute of its own.
PER_ITEM = [(IMPL, "#[generate_trait]\n    #[abi(per_item)]\n    impl Counter of CounterTrait"), MARKED]
# Attributes with which the compiler leaves entry points out without an error: the change, the entry points that the
# class still has, and the reason of the reader.
LEFT_OUT = {
    "an impl without `#[abi(per_item)]`": (
        [(IMPL, "#[generate_trait]\n    impl Counter of CounterTrait"), MARKED], {"constructor"},
        "an entry point without `#[abi(per_item)]` on its impl `Counter`"),
    "`#[cfg(test)]` on an impl": (
        [(IMPL, "#[cfg(test)]\n    " + IMPL)], {"constructor"}, "an attribute of impl `Counter`"),
    "`#[cfg(test)]` on an external function": (
        [*PER_ITEM, ("#[external(v0)]\n        fn close", "#[cfg(test)]\n        #[external(v0)]\n        fn close")],
        {"constructor", "add", "take", "total", "last"}, "attribute `cfg` on function `close`"),
    "`#[cfg(test)]` on the constructor": (
        [("#[constructor]", "#[cfg(test)]\n    #[constructor]")], {"add", "take", "close", "total", "last"},
        "attribute `cfg` on function `constructor`"),
}
# Changes of the hand-written wrapper of the constructor.
WRAPPERS = {
    "calldata that is too long is accepted": [("    assert(core::array::SpanTrait::is_empty(data), 'Input too long for arguments');\n", "")],
    "another text for calldata that is too long": [("Input too long for arguments", "Input too long")],
    "another text for a parameter": [("param #1", "param #2")],
    "a parameter that is not checked": [("Serde::<u128>", "Serde::<felt252>"), ("first.into()", "first")],
    "another text without gas": [("'Out of gas'", "'No gas'")],
    "another storage address": [("649993509", "649993508")],
    "a returned word": [("let mut arr = core::array::ArrayTrait::new();",
                         "let mut arr = core::array::ArrayTrait::new(); arr.append(1);")],
}


def changed(text, pairs):
    for old, new in pairs:
        require(old in text, f"no `{old}` in the source")
        text = text.replace(old, new)
    return text


def rewritten(source, pairs, folder):
    """The source with these changes, in a new folder. Each change is made in every file that has the old text."""
    folder.mkdir(parents=True)
    texts = {m: path.read_bytes().decode() for m, path in source.files()}
    for old, new in pairs:
        require(any(old in t for t in texts.values()), f"no `{old}` in the source")
        texts = {m: t.replace(old, new) for m, t in texts.items()}
    paths = {}
    for at, (m, path) in enumerate(source.files()):
        paths[m] = folder / f"{path.stem}{at}.cairo"
        paths[m].write_bytes(texts[m].encode())
    return replace(source, path=paths[source.at], modules=tuple((m, paths[m]) for m, _ in source.modules))


class Misplaced(ValueError):
    """The files do not make the packages that their module paths say."""


def steps(source, m):
    """The path of a module in the build. `crate` is the package of the contract and gets a name."""
    first, *rest = m.split("::")
    if first == "crate":
        if source.at.split("::")[0] != "crate" or any(x.split("::")[0] == "unit" for x, _ in source.files()):
            raise Misplaced("the package of the contract has no name of its own. Name it with --at instead of `crate`")
        first = "unit"
    return [first, *rest]


def laid_out(source, project):
    """Writes each file of a source where the compiler looks for its module, and says where. Two modules never share a file. Nothing else
    is there, so the compiler finds no file that is not given."""
    places, seen = {}, {}
    for m, path in source.files():
        parts = steps(source, m)
        if not all(re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", x) for x in parts) or parts[0] in ("core", "starknet"):
            raise Misplaced(f"`{m}` is no module of a package")
        if parts[1:] == ["lib"]:
            raise Misplaced(f"the module `{m}` would be in the file of its package, `lib.cairo`")
        # On some systems `a.cairo` and `A.cairo` are the same file.
        for n in range(1, len(parts) + 1):
            if seen.setdefault("::".join(parts[:n]).lower(), parts[:n]) != parts[:n]:
                raise Misplaced(f"the path of the module `{m}` differs only in upper and lower case from another one")
        place = project / parts[0] / ("/".join(parts[1:] or ["lib"]) + ".cairo")
        place.parent.mkdir(parents=True, exist_ok=True)
        # The same bytes: text mode would change a carriage return, and then the checker reads another file than the compiler.
        try:
            with place.open("xb") as out:
                out.write(path.read_bytes())
        except FileExistsError:
            raise Misplaced(f"two files for the module `{m}`") from None
        places[m] = place
    main, crates = steps(source, source.at)[0], sorted({steps(source, m)[0] for m, _ in source.files()})
    roots = "".join(f'{crate} = "{crate}"\n' for crate in crates)
    others = "".join(f'\n[config.global.dependencies.{crate}]\ndiscriminator = "{crate}"\n' for crate in crates if crate != main)
    (project / "cairo_project.toml").write_text(f'[crate_roots]\n{roots}\n[config.global]\nedition = "{source.edition or OLDEST}"\n{others}')
    return places


def built(args, source, project, work):
    """`compile_class` for the contract of a source in the folder that `laid_out` made."""
    contract = "::".join([*steps(source, source.at), source.contract])
    artifact = project / "class.json"
    artifact.write_text(call(args.runner, "class", "--allow-warnings", "--contract", contract, project))
    return compile_class(args, artifact, work)


def build(args, source, work):
    """`compile_class` for exactly the files of a source. They make one package or several, and the package of the contract is the main one."""
    if source.edition is None and not source.modules:
        return compile_class(args, source.path, work)
    project = work.with_name(work.name + "-project")
    laid_out(source, project)
    return built(args, source, project, work)


def same_files(places, answer):
    """The files that the compiler read have the digests that the checker reports."""
    there = {m: sha256_file(place) for m, place in places.items()}
    if there != answer["source_sha256"]:
        raise Misplaced("the official compiler and the checker did not read the same files")


def verdict(args, source, job, work, seconds=None, official=None):
    """The answer of the checker, and the row of each entry point by its name. `seconds` is the time that it may take. With `official`, the class of
    the official compiler for the same files, the checker makes the cross-check too."""
    def files(job, name):
        return [*(job[k] for k in ("sierra", "casm", "cert", "costs")), put(work / name, {k: job[k] for k in ("external", "constructor", "l1_handler")})]
    cross = ["--official", *files(official, "official.json")] if official else []
    done = subprocess.run([args.checker, "contract-source", source.path, *files(job, "entries.json"), *source.options(), *cross, "--json"],
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, timeout=seconds)
    require(done.returncode in (0, 1) and not done.stderr, f"hc-check contract-source failed: {done.stderr[-600:]}")
    answer = json.loads(done.stdout)
    rows = {row["name"]: row for row in answer["entries"]}
    accepted = [row for row in rows.values() if row["result"] == "accepted"]
    require(answer["format"] == "hc-check/contract-source/v1" and answer["theorem"] == THEOREM, "another report")
    require(len(rows) == len(answer["entries"]) and bool(accepted) == (done.returncode == 0)
            and (answer["result"] == "accepted") == bool(accepted), "the answer does not fit its rows")
    if answer["scope"] == "every-entry-point":
        require(len(accepted) == len(rows) == len(job["external"]) + len(job["constructor"]), "a wrong scope")
        require(not job["l1_handler"] and not answer["unread"] and not answer["not_in_source"], "a wrong scope")
    reasons = [answer.get("reason", ""), *answer["unread"].values(), *(row.get("reason", "") for row in rows.values())]
    require(all("$" not in why for why in reasons), f"internal name in a refusal: {reasons}")
    require(answer["limits"]["status"] == "experimental", "the answer does not name its limits")
    require(answer["cross_check"]["ran"] == bool(official) and ("did not run" in answer["cross_check"]["meaning"]) != bool(official),
            "the answer does not say whether the cross-check ran")
    return answer, rows


def example(name):
    """An example of the compiler. Some use components from other files of their package."""
    file, contract = name.split("__")
    folder = upstream_crate("cairo-lang-starknet") / "cairo_level_tests"
    path = folder / f"contracts/{file}.cairo"
    parts = ("contracts", "components", *(f"components::{x}" for x in ("erc20", "mintable", "ownable", "upgradable")))
    modules = package("cairo_level_tests", folder, *parts) if "use crate::components::" in path.read_text() else ()
    return Source(path, contract, at=f"cairo_level_tests::contracts::{file}", modules=modules)


def zeppelin():
    """ERC20Upgradeable of OpenZeppelin with the files that it uses."""
    names = {"openzeppelin_token": ("token", "erc20", "erc20::erc20", "erc20::snip12_utils", "erc20::snip12_utils::permit"),
             "openzeppelin_access": ("access", "ownable", "ownable::ownable"),
             "openzeppelin_upgrades": ("upgrades", "upgradeable"),
             "openzeppelin_interfaces": ("interfaces", "token", "token::erc20", "access", "access::ownable", "utils", "utils::nonces",
                                         "utils::snip12", "upgrades"),
             "openzeppelin_utils": ("utils", "cryptography", "cryptography::nonces", "cryptography::snip12", "execution")}
    modules = sum((package(name, ZEPPELIN / f"packages/{folder}/src", *rest) for name, (folder, *rest) in names.items()), ())
    return Source(ZEPPELIN / "packages/presets/src/erc20.cairo", "ERC20Upgradeable", at="openzeppelin_presets::erc20", modules=modules)


def unit(args, name, work):
    """One contract of the coverage record."""
    if name in OWN:
        source = OWN[name]
        job, built = build(args, source, work / name)
    else:
        if name == OPENZEPPELIN:
            source, artifact, pin = zeppelin(), ROOT / "conformance/openzeppelin-erc20/class.json", ZEPPELIN_CLASS
        else:
            source, artifact = example(name), upstream_crate("cairo-lang-starknet") / f"test_data/{name}.contract_class.json"
            pin = json.loads((ROOT / "docs/spec/class-binding-fixtures.json").read_text())[UPSTREAM_VERSION][name]["original_sha256"]
        require(sha256_file(artifact) == pin, f"{name} is not the pinned class")
        job, built = compile_class(args, artifact, work / name)
    answer, rows = verdict(args, source, job, work / name)
    require(answer["source_sha256"] == {m: sha256_file(path) for m, path in source.files()}, f"{name}: other files")
    row = {"source_sha256": answer["source_sha256"],
           "entry_points": sum(map(len, json.loads(built.read_text())["entry_points_by_type"].values())),
           "upstream_code": job["upstream_code"],
           "accepted": {n: {k: r[k] for k in ("kind", "price")} for n, r in rows.items() if r["result"] == "accepted"},
           "refused": {n: r["reason"] for n, r in rows.items() if r["result"] != "accepted"}}
    if answer["unread"]:
        row["unread"] = answer["unread"]
    if not rows:
        row["reason"] = answer["reason"]
    return row, (source, built, rows, job)


def controls(args, name, cases, work):
    """Every change must be refused where it is, in both directions, and nowhere else. The reader leaves out the same entry points as before."""
    original = OWN[name]
    base, _ = build(args, original, work / f"{name}-clean")
    clean = verdict(args, original, base, work / f"{name}-clean")[1]
    names, out = set(clean), {n for n, r in clean.items() if r["result"] != "accepted"}

    def one(row):
        at, (case, (pairs, wrong)) = row
        folder = work / f"{name}-change{at}"
        source = rewritten(original, pairs, work / f"{name}-source{at}")
        job, _ = build(args, source, folder)
        for given, target, place in ((original, job, folder), (source, base, source.path.parent)):
            rows = verdict(args, given, target, place)[1]
            refused = {n for n, r in rows.items() if r["result"] != "accepted"} - out
            require(set(rows) == names and refused == wrong, f"{case}: refused {sorted(refused)}, expected {sorted(wrong)}")
            require(all(rows[n]["reason"].startswith("sierra: ") for n in wrong), f"{case}: refused for another reason")
        rows = verdict(args, source, job, folder)[1]
        require(all(r["result"] == "accepted" for n, r in rows.items() if n not in out), f"{case}: the changed pair is refused: {rows}")
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        list(pool.map(one, enumerate(cases.items())))
    return len(cases)


SPENDS = {"transfer_from", "transferFrom"}
GIVES, RENOUNCES = {"transfer_ownership", "transferOwnership"}, {"renounce_ownership", "renounceOwnership"}
OWNS = {"owner"} | GIVES | RENOUNCES
ONLY = "self.assert_only_owner();"
SWAP = "            starknet::syscalls::replace_class_syscall(new_class_hash).unwrap_syscall();"
MOVES = {"transfer"} | SPENDS
# Changes of the sources of OpenZeppelin. The class stays the pinned one, because these files are not enough to compile them.
ZEPPELIN_CHANGES = {
    "the keys of the allowance in the other order": (
        [("ERC20_allowances.write((owner, spender)", "ERC20_allowances.write((spender, owner)")], {"approve"} | SPENDS),
    "the allowance is not spent": ([("            self._spend_allowance(sender, caller, amount);\n", "")], SPENDS),
    "the owner and the spender swapped": (
        [("self._spend_allowance(sender, caller, amount)", "self._spend_allowance(caller, sender, amount)")], SPENDS),
    "an infinite allowance is spent": ([("current_allowance != Bounded::MAX", "current_allowance != 0")], SPENDS),
    "the other balance": ([("let to_balance = self.ERC20_balances.read(to)", "let to_balance = self.ERC20_balances.read(from)")], MOVES),
    "no check of the receiver": ([("            assert(!recipient.is_zero(), Errors::TRANSFER_TO_ZERO);\n", "")], MOVES),
    "the parties of the event swapped": (
        [("self.emit(Transfer { from, to, value: amount })", "self.emit(Transfer { from: to, to: from, value: amount })")], MOVES),
    "an event that is not flat": ([("        #[flat]\n        ERC20Event:", "        ERC20Event:")], {"approve"} | MOVES),
    "another caller": ([("            let sender = starknet::get_caller_address();\n            self._transfer(sender, recipient",
                         "            let sender = starknet::get_contract_address();\n            self._transfer(sender, recipient")], {"transfer"}),
    "an owner who is not checked": (
        [(f"{ONLY}\n            self._transfer_ownership(new_owner);", "self._transfer_ownership(new_owner);")], GIVES),
    "anyone can renounce": ([(f"{ONLY}\n            self._transfer_ownership(Zero::zero());", "self._transfer_ownership(Zero::zero());")], RENOUNCES),
    "the pending owner in the check": (
        [("let owner = self.Ownable_owner.read();", "let owner = self.Ownable_pending_owner.read();")], GIVES | RENOUNCES | {"upgrade"}),
    "zero as an owner": ([("            assert(!new_owner.is_zero(), Errors::ZERO_ADDRESS_OWNER);\n", "")], GIVES),
    "the pending owner stays": ([("            self.Ownable_pending_owner.write(Zero::zero());\n", "")], GIVES | RENOUNCES),
    "the owners of the event swapped": (
        [("OwnershipTransferred { previous_owner, new_owner }", "OwnershipTransferred { previous_owner: new_owner, new_owner: previous_owner }")], GIVES | RENOUNCES),
    "the owner is another variable": ([("Ownable::owner(self)", "OwnableTwoStep::pending_owner(self)")], {"owner"}),
    "another number of decimals": ([("DEFAULT_DECIMALS: u8 = 18", "DEFAULT_DECIMALS: u8 = 6")], {"decimals"}),
    "another number of decimals in the impl": ([("DECIMALS: u8 = ERC20Component::DEFAULT_DECIMALS", "DECIMALS: u8 = 6")], {"decimals"}),
    "an upgrade by anyone": ([("            self.ownable.assert_only_owner();\n            self.upgradeable", "            self.upgradeable")], {"upgrade"}),
    "an upgrade before the check": (
        [("self.ownable.assert_only_owner();\n            self.upgradeable.upgrade(new_class_hash);",
          "self.upgradeable.upgrade(new_class_hash);\n            self.ownable.assert_only_owner();")], {"upgrade"}),
    "an upgrade to zero": ([("            assert(new_class_hash.is_non_zero(), Errors::INVALID_CLASS);\n", "")], {"upgrade"}),
    "an upgrade without an event": ([("            self.emit(Upgraded { class_hash: new_class_hash });\n", "")], {"upgrade"}),
    "the event before the upgrade": ([(f"{SWAP}\n", ""), ("            self.emit(Upgraded { class_hash: new_class_hash });\n",
                                                          f"            self.emit(Upgraded {{ class_hash: new_class_hash }});\n{SWAP}\n")], {"upgrade"}),
    "an upgrade that replaces nothing": ([(f"{SWAP}\n", "")], {"upgrade"}),
    "two upgrades": ([(SWAP, f"{SWAP}\n{SWAP}")], {"upgrade"}),
}
CONFIG = "pub impl DefaultConfig of ERC20Component::ImmutableConfig {"
MODULE = "#[starknet::component]\npub mod UpgradeableComponent {"
CALL = "starknet::syscalls::replace_class_syscall(new_class_hash).unwrap_syscall();"
# Changes with which the reader cannot tell what these sources mean, a part of the reason, and the entry points that it refuses. An impl is looked for
# in all given files, also where the compiler would not look.
ZEPPELIN_UNREAD = {
    "a second impl for the decimals": ([(CONFIG, "pub impl More of ERC20Component::ImmutableConfig {\n    const DECIMALS: u8 = 6;\n}\n" + CONFIG)], "`Immutable::DECIMALS`", {"decimals"}),
    "a second impl for the decimals in a module that nobody uses": (
        [(CONFIG, "mod more {\n    impl More of super::ERC20Component::ImmutableConfig {\n        const DECIMALS: u8 = 6;\n    }\n}\n" + CONFIG)], "`Immutable::DECIMALS`", {"decimals"}),
    "a trait of the same name in front of the one for the decimals": (
        [(CONFIG, "pub trait ImmutableConfig {\n    const DECIMALS: u8;\n}\n" + CONFIG.replace("ERC20Component::", ""))], "`Immutable::DECIMALS`", {"decimals"}),
    "a function in the trait for the decimals": ([("        const DECIMALS: u8;\n    }", "        const DECIMALS: u8;\n        fn more() {}\n    }")], "`Immutable::DECIMALS`", {"decimals"}),
    "an impl of `Drop`": ([(MODULE, "impl More<T> of Drop<T> {}\n" + MODULE)], "a condition", OWNS),
    "an impl of `Destruct` under another name": (
        [(MODULE, "use core::traits::Destruct as Other;\nimpl More<T> of Other<T> {\n    fn destruct(self: T) nopanic {}\n}\n" + MODULE)], "a condition", OWNS),
    "a condition that the state is not `Drop`": ([("+Drop<TContractState>", "-Drop<TContractState>")], "", None),
    "a condition on another trait": ([("+Drop<TContractState>", "+Copy<TContractState>")], "a condition", OWNS),
    "a condition on `Drop` with a name": ([("+Drop<TContractState>", "impl D: Drop<TContractState>")], "a condition", OWNS),
    "another method `upgrade` for every type": (
        [(MODULE, "impl More<T> of openzeppelin_interfaces::upgrades::IUpgradeable<T> {\n    fn upgrade(ref self: T, new_class_hash: starknet::ClassHash) {}\n}\n" + MODULE)],
        "`upgrade`", {"upgrade"}),
    "another method `unwrap_syscall`": ([(MODULE, "trait More<T> {\n    fn unwrap_syscall(self: T);\n}\n" + MODULE)], "", {"upgrade"}),
    "another function for the system call": ([(CALL, "super::replace_class_syscall(new_class_hash).unwrap_syscall();"), (MODULE, "fn replace_class_syscall(x: starknet::ClassHash) -> starknet::SyscallResult<()> {\n    Ok(())\n}\n" + MODULE)],
                                            "", {"upgrade"}),
    "a result of the system call that nobody looks at": ([(CALL, "let _done = starknet::syscalls::replace_class_syscall(new_class_hash);")], "", {"upgrade"}),
    "a class hash that is another type": ([("use starknet::{ClassHash, SyscallResultTrait};", "use starknet::{EthAddress as ClassHash, SyscallResultTrait};")], "", {"upgrade"}),
}


def zeppelin_controls(args, job, work):
    """A changed source of OpenZeppelin is refused where it is changed, and nowhere else."""
    base = {n for n, r in verdict(args, zeppelin(), job, work / OPENZEPPELIN)[1].items() if r["result"] == "accepted"}
    cases = [(case, pairs, "sierra: ", wrong) for case, (pairs, wrong) in ZEPPELIN_CHANGES.items()]
    cases += [(case, pairs, reason, wrong) for case, (pairs, reason, wrong) in ZEPPELIN_UNREAD.items()]

    def one(row):
        at, (case, pairs, reason, wrong) = row
        source = rewritten(zeppelin(), pairs, work / f"zeppelin-source{at}")
        answer, rows = verdict(args, source, job, source.path.parent)
        wrong = wrong or base
        refused = {n for n in base if n not in rows or rows[n]["result"] != "accepted"}
        require(refused == wrong, f"{case}: refused {sorted(refused)}, expected {sorted(wrong)}")
        said = [rows[n]["reason"] if n in rows else answer["reason"] for n in refused]
        require(all(reason in x and x.startswith("sierra: " if reason == "sierra: " else "source: ") for x in said), f"{case}: refused for another reason: {said}")
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        list(pool.map(one, enumerate(cases)))
    return len(ZEPPELIN_CHANGES), len(ZEPPELIN_UNREAD)


def unread(args, original, cases, work, valid=True):
    """The reader refuses what it does not read, says what it is, and still accepts every entry point that does not use it. The compiler
    builds each source if it is `valid`, and rejects it if not."""
    name = f"unread-{original.contract}-{valid}"
    base, _ = build(args, original, work / name)
    names = {n for n, r in verdict(args, original, base, work / name)[1].items() if r["result"] == "accepted"}

    def one(row):
        at, (case, (pairs, reason, wrong)) = row
        source = rewritten(original, pairs, work / f"{name}{at}")
        targets = [base]
        try:
            targets.append(build(args, source, work / f"{name}{at}/class")[0])
        except ValueError as error:
            require(not valid and "Compilation failed" in str(error), f"{case}: {error}")
            if case == STATE_COLLISION:
                require(all(part in str(error) for part in ("E2046", "InnerTrait::fill", "IThird::fill")),
                        f"{case}: the compiler did not report ambiguous receivers: {error}")
        require(valid == (len(targets) == 2), f"{case}: the compiler accepts it")
        for target in targets:
            answer, rows = verdict(args, source, target, source.path.parent)
            refused = {n for n in names if n not in rows or rows[n]["result"] != "accepted"}
            require(refused == (wrong or names), f"{case}: refused {sorted(refused)}")
            said = [answer.get("reason", ""), *answer["unread"].values(), *(r.get("reason", "") for r in rows.values())]
            hit = [r for r in said if reason in r and ("outside the fragment" in r or "not valid Cairo" in r)]
            require(hit, f"{case}: not refused for `{reason}`: {said}")
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        list(pool.map(one, enumerate(cases.items())))
    return len(cases)


def literal_globs(args, work):
    """A wildcard changes only the entries that use the changed public literal."""
    text = """pub mod limits {
    pub const LIMIT: u128 = 7;
    pub const MIN: u8 = 2;
}
#[starknet::contract]
mod c {
    use super::limits::*;
    #[storage]
    struct Storage {}
    #[external(v0)]
    fn high(self: @ContractState) -> u128 { LIMIT }
    #[external(v0)]
    fn low(self: @ContractState) -> u8 { MIN }
}
"""
    def at(name, value):
        path = work / f"glob-{name}.cairo"
        path.write_text(value)
        return Source(path, "c", at="sample", edition="2024_07")

    good = [at("plain", text), at("edited", text.replace("= 7;", "= 8;"))]
    jobs = [build(args, source, work / source.path.stem)[0] for source in good]
    for i, source in enumerate(good):
        for j, job in enumerate(jobs):
            answer, rows = verdict(args, source, job, work)
            require(set(rows) == {"high", "low"} and rows["low"]["result"] == "accepted"
                    and (rows["high"]["result"] == "accepted") == (i == j)
                    and (answer["scope"] == "every-entry-point") == (i == j), f"glob {i} vs {j}: {answer}")
    for i, source in enumerate(good):
        answer, _ = verdict(args, source, jobs[i], work, official=jobs[i])
        require(answer["scope"] == "every-entry-point", f"glob {i} with official class: {answer}")
    refused = [
        ("pub const LIMIT", "const LIMIT"),
        ("pub const MIN", "#[cfg(test)] pub const MIN"),
        ("pub mod limits", "#[cfg(test)] pub mod limits"),
        ("pub const MIN", "pub const LIMIT: u128 = 7; pub const MIN"),
        ("pub const MIN", "pub use super::elsewhere::Other; pub const MIN"),
        ("pub const MIN", "pub fn unused() {} pub const MIN"),
        ("= 2;", "= 256;"),
        ("= 2;", "= 1 + 1;"),
        ("#[storage]", "const LIMIT: u128 = 7; #[storage]"),
        ("#[storage]", "use super::limits::LIMIT; #[storage]"),
        ("#[storage]", "use super::limits::*; #[storage]"),
        ("use super", "pub use super"),
        ("#[starknet::contract]", "pub mod limits {} #[starknet::contract]"),
        ("#[starknet::contract]", "pub use elsewhere::limits; #[starknet::contract]"),
    ]
    for i, (old, new) in enumerate(refused):
        require(text.count(old) == 1, old)
        source = at(str(i), text.replace(old, new))
        answer, _ = verdict(args, source, jobs[0], work)
        require(answer["result"] == "refused" and "`*`" in answer["reason"], f"glob {old} to {new}: {answer}")
    return len(refused)


def still_read(args, work):
    """Every entry point of a source of `POOL_READ` is accepted with its own class."""
    def one(row):
        at, (case, pairs) = row
        source = rewritten(POOL, pairs, work / f"read{at}")
        answer, rows = verdict(args, source, build(args, source, work / f"read{at}/class")[0], source.path.parent)
        require(answer["scope"] == "every-entry-point" and GATED <= rows.keys(), f"{case}: {rows}")
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        list(pool.map(one, enumerate(POOL_READ.items())))
    return len(POOL_READ)


def split(choice, rest, x, number):
    """The change that repeats the text behind a choice in each branch. There the number is a `felt252`."""
    return [(f"{choice}\n            {rest}", f"if self.a.read() {{ let {x} = self.b.read(); {rest} }} else {{ let {x}: felt252 = {number}; {rest} }}")]


# Sources that an earlier version of the reader accepted with the class of another contract: the file, the change that gives this
# other contract, and a part of the reason for the refusal. Without a reason the reader understands the source now: it is accepted with its own
# class and refused with the other one.
MISREAD = {
    "a tuple with a variable that a later element changes": (
        "tuple", [("let (p, _q) = (a, { a = 5; self.v.read() });", "let _q = self.v.read(); let p = a;"), ("mut a", "a")], "a tuple next to a system call"),
    "an impl that Cairo looks for in the component": ("hook_scope", [("{ x }", "{ y }"), ("{ 7 }", "{ x }"), ("{ y }", "{ 7 }")], "needs an impl of"),
    "an impl for another type": ("hook_type", [("{ x }", "{ y }"), ("{ 7 }", "{ x }"), ("{ y }", "{ 7 }")], "`Hooks::am`"),
    "a hash for the key of a map": ("key_hash", [("(state, 7)", "(state, value.contract_address.into())")], "`IODispatcher`"),
    "a number with the type of the other branch": (
        "branch", split("let x = if self.a.read() { self.b.read() } else { 200 };", """let y = x + 100;
            if y == 44 { 1 } else { 2 }""", "x", "200"), None),
    "a fee with the type of the other branch": (
        "fee", split("let fee = if self.a.read() { self.b.read() } else { 3 };", """let left = fee - 5;
            self.w.write(1);
            if left == 0 { 1 } else { 2 }""", "fee", "3"), None),
    "a number in front of the branch that gives its type": (
        "outer", [("let y =", "let y: felt252 ="), ("{ self.b.read() }", "{ self.b.read().into() }")], None),
    "a number with a type from text that no run reaches": ("unreached", [("let x =", "let x: felt252 ="), ("            self.b.write(x);\n", "")], None),
    "a module that is there twice, for a constant": ("twice_constant", [("X: u8 = 2", "X: u8 = 1")], "`a` twice in module `unit`"),
    "a module that is there twice, for a component": ("twice_component", [("self.v.write(0)", "self.v.write(x)")], "`a` twice in module `unit`"),
    "a module that is there twice, for a file": ("twice_file", [("            2\n", "            1\n")], "`a` twice in module `unit`"),
}
HANDLER = ("    #[abi(embed_v0)]\n    impl K ", "    #[l1_handler]\n    fn told(ref self: ContractState, from_address: felt252, y: u128) {\n"
           "        self.w.write(y);\n    }\n\n    #[abi(embed_v0)]\n    impl K ")


def misread(args, work):
    """No source of `MISREAD` is accepted with the other class, and with its own one only if the reader knows what it means. An entry point that the source does not
    show is named."""
    def made(name, pairs, folder):
        place = FOLDER / "misread" / name
        source = (Source(place / "a/c.cairo", "k", at="unit::a::c", modules=package("unit", place), edition="2024_07") if place.is_dir() else
                  Source(place.with_suffix(".cairo"), "k", at="unit", edition="2024_07"))
        source = rewritten(source, pairs, work / folder)
        return source, *build(args, source, work / folder / "class")
    for at, (case, (name, pairs, reason)) in enumerate(MISREAD.items()):
        (source, own, first), (_, other, second) = made(name, [], f"misread{at}"), made(name, pairs, f"meant{at}")
        require(json.loads(Path(own["casm"]).read_text())["bytecode"] != json.loads(Path(other["casm"]).read_text())["bytecode"],
                f"{case}: the same class")
        for job in (own, other):
            answer, rows = verdict(args, source, job, source.path.parent)
            row = rows.get("f", answer)
            if reason is None and job is own:
                require(row["result"] == "accepted", f"{case}: {row}")
            else:
                require(row["result"] == "refused" and (reason or "sierra: ") in row["reason"], f"{case}: {row}")
    clean = [("    #[abi(embed_v0)]\n    impl Embedded = crate::c::StealImpl<ContractState>;\n", ""), ("    #[cfg(test)]\n    mod nothing {}\n", "")]
    source, job, _ = made("handler", clean, "handled")
    require(verdict(args, source, job, source.path.parent)[0]["scope"] == "every-entry-point", "a contract without an L1 handler")
    answer, rows = verdict(args, source, made("handler", [*clean, HANDLER], "handler")[1], source.path.parent)
    require(rows["f"]["result"] == "accepted" and answer["scope"] == "accepted-entry-points"
            and [x["kind"] for x in answer["not_in_source"]] == ["l1_handler"], f"an L1 handler: {answer}")
    source = made("handler", [], "unknown")[0]
    answer, rows = verdict(args, source, job, source.path.parent)
    require(rows["f"]["result"] == "accepted" and answer["scope"] == "accepted-entry-points" and "crate::c" in answer["unread"], f"a component: {answer}")
    return len(MISREAD)


def crossed(args, work):
    """The cross-check takes an entry point away if the official class is not accepted for it, and changes nothing else. Here the class of another
    source stands for the one that the official compiler makes from a source that the reader misunderstands."""
    base, _ = build(args, TOKEN, work / "cross")
    alone, plain = verdict(args, TOKEN, base, work / "cross")
    same, rows = verdict(args, TOKEN, base, work / "cross", official=base)
    require(rows == plain and same["scope"] == alone["scope"] == "every-entry-point", f"the same class twice: {same}")
    for at, (case, (pairs, wrong)) in enumerate(TOKEN_CHANGES.items()):
        source = rewritten(TOKEN, pairs, work / f"cross{at}")
        other, _ = build(args, source, work / f"cross{at}/class")
        answer, rows = verdict(args, TOKEN, base, source.path.parent, official=other)
        require({n for n, r in rows.items() if r["result"] == "refused" and r["reason"].startswith("cross-check") and "price" not in r} == wrong
                and all(rows[n] == plain[n] for n in set(plain) - wrong) and answer["scope"] == "accepted-entry-points", f"cross-check, {case}: {rows}")
        # The other way round: the cross-check cannot save what is refused.
        rows = verdict(args, TOKEN, other, source.path.parent, official=base)[1]
        require({n for n, r in rows.items() if r["result"] == "refused" and r["reason"].startswith("sierra: ")} == wrong, f"cross-check, {case}: {rows}")
    # An official class with one more entry point, and one that is broken.
    source = rewritten(TOKEN, [("    #[constructor]", "    #[l1_handler]\n    fn told(ref self: ContractState, from_address: felt252) {}\n\n    #[constructor]")], work / "crossed-more")
    more, _ = build(args, source, work / "crossed-more/class")
    answer, rows = verdict(args, TOKEN, base, source.path.parent, official=more)
    require(answer["scope"] == "accepted-entry-points" and [x["kind"] for x in answer["cross_check"]["not_in_source"]] == ["l1_handler"], f"an L1 handler: {answer}")
    answer, rows = verdict(args, TOKEN, base, source.path.parent, official=base | dict(costs=more["costs"]))
    require(answer["result"] == "refused" and all("OBL-COST-BIND" in r["reason"] for r in rows.values()), f"a broken class: {answer}")
    cross_check_tool(args, work)
    return len(TOKEN_CHANGES)


def cross_check_tool(args, work):
    """The tool that compiles the files itself. Without the files of the components there is nothing to compile."""
    _, artifact = build(args, POOL, work / "crossed-tool")

    def tool(source, *more, artifact=artifact, env=None):
        edition = ["--edition", source.edition] if source.edition else []
        return subprocess.run([sys.executable, ROOT / "tools/cross_check_contract.py", *(x for k in ("hc", "oracle", "checker", "runner", "hs") for x in (f"--{k}", getattr(args, k))),
                               source.path, artifact, *source.options(), *edition, *more], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, env=env)
    done = tool(POOL, "--require-cross-check")
    require(done.returncode == 0 and json.loads(done.stdout)["cross_check"]["ran"], f"the tool for the cross-check: {done.stderr[-600:]}")
    says = json.loads(done.stdout)["cross_check"]["build"]
    require(says["edition"] == POOL.edition and says["packages"] == ["parts", "unit"] and says["contract"] == "unit::pool", f"what the tool says about its build: {says}")
    part = replace(POOL, modules=())
    done = tool(part)
    require("no cross-check" in done.stderr and not json.loads(done.stdout)["cross_check"]["ran"], "a cross-check without all files")
    done = tool(part, "--require-cross-check")
    require(done.returncode == 1 and done.stderr.startswith("error: ") and not done.stdout, "a cross-check that is required and cannot run")
    # A file with two contracts, without an edition. The second one can also need the `cfg` of a contract build.
    folder = work / "crossed-files"
    folder.mkdir()
    two, marked, bad, root = (folder / f"{n}.cairo" for n in ("two", "marked", "bad", "root"))
    more = "#[starknet::contract]\nmod other {\n    #[storage]\n    struct Storage {}\n}\n"
    two.write_text(COUNTER.path.read_text() + "\n" + more)
    marked.write_text(COUNTER.path.read_text() + '\n#[cfg(target: "starknet-contract")]\n' + more)
    source = replace(COUNTER, path=two, at="unit")
    _, other = build(args, Source(marked, "other", at="unit", edition="2024_07"), folder / "other")
    require(not any(json.loads(other.read_text())["entry_points_by_type"].values()), "the second contract of a file")
    _, first = build(args, COUNTER, folder / "first")
    done = tool(source, "--require-cross-check", artifact=first)
    require(done.returncode == 0 and json.loads(done.stdout)["cross_check"]["build"]["edition"] == "2023_01"
            and json.loads(done.stdout)["scope"] == "every-entry-point", f"a file with two contracts: {done.stderr[-600:]}{done.stdout[-600:]}")
    # Paths for which the class would come from another file than the one of the contract. No note is enough here, the tool has to fail.
    bad.write_text(COUNTER.path.read_text() + "\nmod lib;\nfn wrong() -> NoSuchType {}\n")
    root.write_text("mod a;\nmod A;\n")
    for source, reason in {Source(bad, "counter", modules=(("unit", COUNTER.path),)): "no name of its own",
                           Source(bad, "counter", at="unit", modules=(("unit::lib", COUNTER.path),)): "the file of its package",
                           Source(bad, "counter", at="unit::a", modules=(("unit", root), ("unit::A", COUNTER.path))): "upper and lower case",
                           Source(bad, "counter", at="unit::a::b", modules=(("unit::A", COUNTER.path),)): "upper and lower case",
                           Source(bad, "counter", at="unit", modules=(("unit", COUNTER.path),)): "two files",
                           Source(bad, "counter", at="unit", modules=(("unit::../unit::lib", COUNTER.path),)): "no module of a package",
                           Source(COUNTER.path, "counter", at="unit", modules=(("core", COUNTER.path),)): "no module of a package"}.items():
        done = tool(source, artifact=first)
        require(done.returncode == 1 and done.stderr.startswith("error: ") and reason in done.stderr and not done.stdout, f"{reason}: {done.stderr[-600:]}{done.stdout[-600:]}")
    done = tool(COUNTER, artifact=first, env=os.environ | {"HC_CORELIB": str(folder / "corelib/src")})
    require(done.returncode == 1 and "corelib" in done.stderr and not done.stdout, f"another corelib: {done.stderr[-600:]}")
    places = laid_out(TOKEN, folder / "changed")
    answer = {"source_sha256": {TOKEN.at: sha256_file(TOKEN.path)}}
    same_files(places, answer)
    places[TOKEN.at].write_bytes(TOKEN.path.read_bytes() + b"\n")
    try:
        same_files(places, answer)
    except Misplaced:
        return
    raise ValueError("a file that changed after the build is not seen")


def left_out(args, work):
    """The compiler leaves entry points out without an error. The reader must refuse such a source, with its own class and
    with the class that has them all, and accept the same entry points with an attribute each."""
    base, _ = build(args, COUNTER, work / "whole")
    names = set(verdict(args, COUNTER, base, work / "whole")[1])
    selectors = json.loads(call(args.runner, "selectors", *sorted(names)))
    known = dict(zip(selectors, sorted(names), strict=True))

    def make(at, pairs):
        source = rewritten(COUNTER, pairs, work / f"left{at}")
        job, _ = build(args, source, work / f"left{at}/class")
        return source, job, {known[row[0]] for kind in ("external", "constructor") for row in job[kind]}
    source, job, there = make("none", PER_ITEM)
    answer, rows = verdict(args, source, job, source.path.parent)
    require(there == names == set(rows) and answer["scope"] == "every-entry-point", f"with `#[abi(per_item)]`: {answer}")
    for at, (name, (pairs, left, reason)) in enumerate(LEFT_OUT.items()):
        source, job, there = make(at, pairs)
        require(there == left, f"{name}: the class has {sorted(there)}")
        for target in (job, base):
            answer, rows = verdict(args, source, target, source.path.parent)
            require(not rows and reason in answer["reason"], f"{name}: {answer}")
    return len(LEFT_OUT)


def wrappers(args, work):
    """A wrapper written by hand is accepted like the generated one, and refused with a change."""
    clean = WRAPPER.read_text()
    for at, (name, pairs) in enumerate(({"no change": []} | WRAPPERS).items()):
        folder = work / f"wrapper{at}"
        folder.mkdir()
        (folder / "wrapper.cairo").write_text(changed(clean, pairs))
        files = {k: str(folder / f"{k}.json") for k in ("sierra", "casm", "cert", "costs")}
        prices = put(folder / "prices.json", {"0": 10000})
        call(args.oracle, "compile", "--edition", "2024_07", "--allow-warnings", folder / "wrapper.cairo", "-o", files["sierra"])
        call(args.oracle, "gas-costs", "--entry-costs", prices, files["sierra"], "-o", files["costs"])
        call(args.hc, "compile", "--entry-costs", prices, "--claims", "registry", "--require-complete", "--costs",
             files["costs"], "--receipt", folder / "receipt.json", "--cert-v1", files["cert"], "--gas-meta",
             folder / "meta.json", "-o", files["casm"], files["sierra"])
        job = files | dict(external=[], constructor=[[CONSTRUCTOR, 0, 0]], l1_handler=[])
        row = verdict(args, COUNTER, job, folder)[1]["constructor"]
        if pairs:
            require(row["result"] == "refused" and row["reason"].startswith("sierra: "), f"wrapper, {name}: {row}")
        else:
            require(row["result"] == "accepted", f"the wrapper by hand: {row}")
    return len(WRAPPERS)


BIG = 2**128 - 1
OWN = {"branches": BRANCHES, "counter": COUNTER, "ledger": LEDGER, "pool": POOL, "token": TOKEN}
# Other contracts that `counter_contract` calls: instances of the same class with this counter. One more row in the entry
# table of the class sends `decrease_allowed` to its `get_counter`, so they answer `true`, `false` and no `bool`.
OTHERS = {"allows": 1, "forbids": 0, "neither": 2}
CLASS_HASH = 1
RUNS = {
    "counter": [
        [("constructor", [5]), ("add", [7]), ("total", []), ("take", [2]), ("last", []), ("take", [11]), ("total", []),
         ("last", []), ("close", [9]), ("last", []), ("take", [10]), ("close", [9]), ("last", []), ("total", [])],
        [("constructor", [BIG]), ("add", [1]), ("add", [0]), ("total", []), ("take", [BIG]), ("add", [BIG]), ("total", [])],
        [("constructor", []), ("constructor", [1, 2]), ("constructor", [2**128]), ("total", []), ("total", [0]),
         ("add", [2**251]), ("add", []), ("close", [2**251 + 17 * 2**192]), ("last", []), ("close", [1, 1])],
    ],
    EXAMPLE: [
        [("constructor", [40, 99]), ("increase_counter", [2]), ("get_counter", []), ("decrease_counter", [1]),
         ("get_counter", []), ("increase_counter", [BIG]), ("get_counter", []), ("increase_counter", []),
         ("increase_counter", [1, 1]), ("get_counter", [3]), ("constructor", [1]), ("constructor", [1, 2, 3])],
        [("constructor", [40, "allows"]), ("decrease_counter", [15]), ("get_counter", []), ("decrease_counter", [25]),
         ("get_counter", []), ("decrease_counter", [1]), ("decrease_counter", [0]), ("increase_counter", [3]),
         ("decrease_counter", [2]), ("get_counter", [])],
        [("constructor", [40, "forbids"]), ("decrease_counter", [15]), ("decrease_counter", [BIG]), ("get_counter", [])],
        [("constructor", [40, "neither"]), ("decrease_counter", [15]), ("get_counter", [])],
    ],
    # A third part of a call is the caller. It is 12 otherwise.
    ERC20: [
        [("constructor", [1, 2, 18, 1000, 0, 12]), ("get_name", []), ("get_symbol", []), ("get_decimals", []),
         ("get_total_supply", []), ("balance_of", [12]), ("transfer", [13, 30, 0]), ("balance_of", [12]), ("balance_of", [13]),
         ("transfer", [13, 971, 0]), ("transfer", [0, 1, 0]), ("transfer", [12, 5, 0]), ("balance_of", [12]),
         ("transfer", [13, 1, 0], 0), ("approve", [14, 50, 0]), ("allowance", [12, 14]), ("allowance", [14, 12]),
         ("transfer_from", [12, 15, 20, 0], 14), ("allowance", [12, 14]), ("balance_of", [15]),
         ("transfer_from", [12, 15, 31, 0], 14), ("transfer_from", [12, 15, 1, 0], 13), ("increase_allowance", [14, 7, 1]),
         ("allowance", [12, 14]), ("decrease_allowance", [14, 8, 0]), ("allowance", [12, 14]),
         ("decrease_allowance", [14, 0, 2]), ("approve", [0, 1, 0]), ("transfer", [2**251, 1, 0]), ("transfer", [13, 1])],
        [("constructor", [1, 2, 18, BIG, BIG, 12]), ("approve", [14, BIG, BIG]), ("transfer_from", [12, 15, 1, 1], 14),
         ("allowance", [12, 14]), ("balance_of", [12]), ("balance_of", [15]), ("increase_allowance", [14, 1, 0]),
         ("approve", [14, BIG, 0]), ("transfer_from", [12, 14, BIG, 0], 14), ("allowance", [12, 14]), ("balance_of", [14])],
        [("constructor", [1, 2, 18, 5, 0, 0]), ("constructor", [1, 2, 256, 5, 0, 3]), ("get_total_supply", [])],
    ],
    "token": [
        [("constructor", [12, 100, 1]), ("balance", [12]), ("send", [13, 101, 0]), ("balance", [12]), ("balance", [13]),
         ("send", [0, 1, 0]), ("send", [12, 3, 0]), ("balance", [12]), ("allow", [14, 9, 0]), ("allowed", [12, 14]),
         ("allowed", [14, 12]), ("send_from", [12, 13, 4, 0], 14), ("allowed", [12, 14]), ("send_from", [12, 13, 6, 0], 14),
         ("allow", [14, 0, BIG]), ("send_from", [12, 13, 6, 0], 14), ("allowed", [12, 14]), ("note", [3, 44]),
         ("note", [3, 45], 13), ("noted", [12, 3]), ("noted", [13, 3]), ("noted", [3, 12]), ("note", [256, 1])],
        [("constructor", [0, 1, 0]), ("constructor", [2**251 - 1, BIG, BIG]), ("balance", [2**251 - 1])],
    ],
    "pool": [
        [("constructor", [12, 100, 0]), ("fill", [13, 40, 0]), ("fill", [13, 101, 0]), ("fill", [0, 1, 0]), ("fill", [14, 5, 0], 13),
         ("held", [13]), ("total", []), ("unit", []), ("hand_over", [13]), ("fill", [13, 1, 0]), ("fill", [13, 1, 0], 13),
         ("held", [13]), ("hand_over", [0]), ("hand_over", [0], 13), ("total", []), ("swap", [0]), ("swap", [CLASS_HASH + 1]), ("swap", [2**251]), ("swap", [CLASS_HASH])],
        [("constructor", [12, BIG, BIG]), ("fill", [13, BIG, BIG]), ("fill", [13, 1, 0]), ("total", [])],
        [("constructor", [12, BIG, BIG]), ("fill", [13, 5, BIG]), ("fill", [13, 0, 1]), ("total", []), ("fill", [2**251, 0, 1])],
    ],
    "branches": [
        [("set", [on, 20]), *((n, []) for n in ("operand", "wrapped", "pair")),
         *((n, [x]) for n in ("through", "nested", "product", "block", "either", "guarded", "unreached", "returned", "written", "through") for x in (0, 1, 3, 156))]
        for on in (0, 1)
    ] + [[("set", [0, 156]), ("operand", []), ("wrapped", []), ("pair", []), ("nested", [3]), ("set", [0, 145]), ("nested", [3]), ("nested", [1])]],
    # The constructor has byte arrays, which the reader does not know. Its writes are taken from the run.
    OPENZEPPELIN: [
        [("constructor", [0, 84, 1, 0, 84, 1, 1000, 0, 12, 99]), ("total_supply", []), ("totalSupply", []), ("decimals", []),
         ("balance_of", [12]), ("transfer", [13, 30, 0]), ("balanceOf", [12]), ("balance_of", [13]), ("transfer", [13, 971, 0]),
         ("transfer", [0, 1, 0]), ("transfer", [12, 5, 0]), ("transfer", [13, 1, 0], 0), ("transfer", [13, 0, 0], 15),
         ("approve", [14, 50, 0]), ("allowance", [12, 14]), ("allowance", [14, 12]), ("transfer_from", [12, 15, 20, 0], 14),
         ("allowance", [12, 14]), ("balance_of", [15]), ("transferFrom", [12, 15, 31, 0], 14), ("transferFrom", [12, 15, 1, 0], 14),
         ("transfer_from", [12, 15, 1, 0], 13), ("transfer_from", [12, 0, 1, 0], 14), ("approve", [0, 1, 0]), ("approve", [1, 1, 0], 0),
         ("transfer", [2**251, 1, 0]), ("transfer", [13, 1]), ("total_supply", [])],
        [("constructor", [0, 84, 1, 0, 84, 1, BIG, BIG, 12, 99]), ("approve", [14, BIG, BIG]), ("transfer_from", [12, 15, 1, 1], 14),
         ("allowance", [12, 14]), ("balance_of", [12]), ("balance_of", [15]), ("approve", [14, BIG, 0]),
         ("transfer_from", [12, 14, BIG, 0], 14), ("allowance", [12, 14]), ("transfer", [15, BIG, 5]), ("balance_of", [15])],
        [("constructor", [0, 84, 1, 0, 84, 1, 5, 0, 12, 99]), ("owner", []), ("transfer_ownership", [98]), ("transfer_ownership", [98], 99),
         ("owner", []), ("transferOwnership", [0], 98), ("transferOwnership", [97], 98), ("renounce_ownership", [], 98),
         ("renounce_ownership", [], 97), ("owner", []), ("renounceOwnership", [], 97), ("renounceOwnership", [], 0)],
        [("constructor", [0, 84, 1, 0, 84, 1, 5, 0, 12, 99]), ("upgrade", [CLASS_HASH]), ("upgrade", [0], 99), ("upgrade", [2**251], 99),
         ("upgrade", [CLASS_HASH + 1], 99), ("upgrade", [], 99), ("transferOwnership", [98], 99), ("upgrade", [CLASS_HASH], 99),
         ("renounceOwnership", [], 98), ("renounceOwnership", [], 0), ("upgrade", [CLASS_HASH], 98)],
        [("constructor", [0, 84, 1, 0, 84, 1, 5, 0, 12, 99]), ("upgrade", [CLASS_HASH], 99)],
    ],
    "hello_starknet__hello_starknet": [
        [("get_balance", []), ("increase_balance", [5]), ("increase_balance", [6]), ("get_balance", []),
         ("increase_balance", [0]), ("get_balance", [])],
    ],
}


def answering(args, artifact, work):
    """The class with `decrease_allowed`, its table for the runner, the deployments and the addresses of `OTHERS`."""
    code = json.loads(artifact.read_text())
    asked, get, constructor = json.loads(call(args.runner, "selectors", "decrease_allowed", "get_counter", "constructor"))
    require(constructor == CONSTRUCTOR, "another selector of the constructor")
    table = code["entry_points_by_type"]["EXTERNAL"]
    (row,) = [r for r in table if int(r["selector"], 16) == int(get)]
    table.append(row | {"selector": hex(int(asked))})
    table.sort(key=lambda r: int(r["selector"], 16))
    tuples = [strings([salt, CLASS_HASH, [value, 0], 0]) for salt, value in enumerate(OTHERS.values())]
    places = json.loads(call(args.runner, "addresses", put(work / "others.json", tuples)))
    deploy = dict(address="77", caller="12", calls=[["Deploy", str(10**8), [[c], [salt], data, ["1"]]] for salt, c, data, _ in tuples])
    known = [dict(hash=str(CLASS_HASH), entries=[asked], constructor=True)]
    return put(work / "answering.json", code), known, [deploy], dict(zip(OTHERS, map(int, places), strict=True))


def replay(source, job):
    """Gives the calls in the file `job` to the evaluator of the source, which compares them. It prints how many it compared."""
    return subprocess.run(["lake", "env", "lean", "--run", ROOT / "tools/check_contract_source.lean", job, source.contract,
                           *(str(x) for file in source.files() for x in file)],
                          cwd=ROOT / "checker", stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)


def runs(args, name, found, work):
    """Sequences of calls of a class, with much gas, and at the limit of the withdrawal of the wrapper."""
    source, artifact, rows, _ = found
    known, first_steps, places = [], [], {}
    if name == EXAMPLE:
        artifact, known, first_steps, places = answering(args, artifact, work)
    if name in (OPENZEPPELIN, "pool"):
        # The class that `upgrade` and `swap` can choose.
        known = [dict(hash=str(CLASS_HASH), entries=[], constructor=False)]
    table = {n: ("constructor" if r["kind"] == "constructor" else r["selector"]) for n, r in rows.items()}
    given = [[(n, [places.get(x, x) for x in data], *caller) for n, data, *caller in run] for run in RUNS[name]]
    read = {n for n, r in rows.items() if r["result"] == "accepted"}
    plan = [[(n, data, 10**8, *caller) for n, data, *caller in run] for run in given]
    for run in given:
        first = {n: data for n, data, *_ in reversed(run)}
        plan.append([(n, data, 10000 + rows[n]["price"] + extra) for n, data in first.items() if n in read
                     for extra in (-1, 0, 10**5) if rows[n]["price"] + extra >= 0])
    steps = [[dict(address="77", caller=str(caller[0]) if caller else "12", entry=table[n], calldata=strings(d), gas=g)
              for n, d, g, *caller in run] for run in plan]
    episodes = [dict(tx={}, blocks=[], steps=first_steps + run, watch=dict(addresses=["77"], keys=[])) for run in steps]
    path = put(work / f"{name}.scenario.json", dict(classes=known, episodes=episodes))
    seen = [e["steps"] for e in json.loads(call(args.runner, "run", artifact, path))]
    for shown in seen:
        for step in shown[:len(first_steps)]:
            made = [c[5][0] for c in step["calls"] if c[4] == "done"]
            require(made == [[str(a)] for a in places.values()], f"{name}: the other contracts are not there: {step}")
        del shown[:len(first_steps)]
    job = [[dict(name=n, calldata=strings(d), gas=g, price=rows[n].get("price"), **{k: s[k] for k in ("calls", "data", "ending")})
            for (n, d, g, *_), s in zip(run, shown, strict=True)] for run, shown in zip(plan, seen, strict=True)]
    flat = [c for run in job for c in run if c["name"] in read]

    def again(calls):
        return replay(source, put(work / f"{name}.job.json", calls))
    done = again(job)
    require(done.returncode == 0 and int(done.stdout) == len(flat), f"{name}: {done.stderr[-600:]}")
    # The comparison notices another result of the last call that returned a word.
    at, last = [(r, k) for r, run in enumerate(job) for k, c in enumerate(run) if c["name"] in read and c["ending"] == "returned" and c["calls"]][-1]
    job[at][last] = job[at][last] | {"ending": "panicked"}
    require(again(job).returncode == 1, f"{name}: a wrong ending is not noticed")
    dry = sum(c["data"] == [str(text("Out of gas"))] and not c["calls"] for c in flat)
    require({c["name"] for c in flat if c["ending"] == "returned"} == read, f"{name}: an entry point never returns")
    writes = {c["name"] for c in flat if c["ending"] == "returned" and any(x[0] == "StorageWrite" for x in c["calls"])}
    require(name != EXAMPLE or writes == {"constructor", "increase_counter", "decrease_counter"}, f"{name}: only {writes} write")
    ends = {"returned": sum(c["ending"] == "returned" for c in flat), "dry": dry}
    require(ends["returned"] and dry, f"{name}: no call that returns, or none without gas")
    return len(flat), ends["returned"], sum(len(c["calls"]) for c in flat)


def tools(doc, options=()):
    """The options of this tool and of the other two for contracts, with the programs that they run. `options` are more of them."""
    parser = argparse.ArgumentParser(description=doc.splitlines()[0])
    parser.add_argument("--hc", type=Path, default=ROOT / "rs/target/release/hc")
    parser.add_argument("--oracle", type=Path, default=ROOT / "rs/target/release/hc-oracle")
    parser.add_argument("--checker", type=Path, default=ROOT / "checker/.lake/build/bin/hc-check")
    parser.add_argument("--runner", type=Path, default=ROOT / "build/runners/release/host-run")
    parser.add_argument("--hs", type=Path, required=True)
    parser.add_argument("--update", action="store_true", help="write the record")
    for flag, settings in options:
        parser.add_argument(flag, **settings)
    args = parser.parse_args()
    for name in ("hc", "oracle", "checker", "runner", "hs"):
        setattr(args, name, getattr(args, name).resolve())
    args.jobs = max(1, int(os.environ.get("HC_CHECK_JOBS", "2")))
    os.environ |= {"HC_HS": str(args.hs), "HC_CHECK": str(args.checker), "HC_ORACLE": str(args.oracle)}
    os.environ.setdefault("HC_CORELIB", str(Path.home() / f".cache/hairy-cairo/cairo-{UPSTREAM_VERSION}/corelib/src"))
    return args


def main():
    args = tools(__doc__)
    pins = json.loads((ROOT / "docs/spec/class-binding-fixtures.json").read_text())[UPSTREAM_VERSION]
    with tempfile.TemporaryDirectory() as folder:
        work = Path(folder)
        names = [*sorted(pins), OPENZEPPELIN, *OWN]
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            found = dict(zip(names, pool.map(lambda n: unit(args, n, work), names), strict=True))
        record = {"format": "hc-contract-source-coverage/v1", "cairo": UPSTREAM_VERSION,
                  "examples": {n: found[n][0] for n in sorted(pins)}, "public": {OPENZEPPELIN: found[OPENZEPPELIN][0]},
                  "own": {n: found[n][0] for n in OWN}}
        if args.update:
            RECORD.write_text(json.dumps(record, indent=1, sort_keys=True) + "\n")
        require(json.loads(RECORD.read_text()) == record, f"{RECORD.relative_to(ROOT)} is out of date. Run this tool with --update")
        rows = record["examples"].values()
        whole = sum(len(r["accepted"]) == r["entry_points"] for r in rows)
        print(f"example contracts: {sum(len(r['accepted']) for r in rows)} of {sum(r['entry_points'] for r in rows)} entry "
              f"points agree with their source down to CASM, and all of them in {whole} of {len(rows)} contracts")
        row = record["public"][OPENZEPPELIN]
        print(f"ERC20Upgradeable of OpenZeppelin: {len(row['accepted'])} of {row['entry_points']} entry points")
        cases = CHANGES | {"another storage address": (RENAMED, {"take", "close", "last"})}
        count = sum(controls(args, name, cases, work) for name, cases in
                    {"counter": cases, "token": TOKEN_CHANGES, "pool": POOL_CHANGES}.items())
        print(f"controls: {count} changed contracts and {wrappers(args, work)} changed wrappers are refused")
        count, more = zeppelin_controls(args, found[OPENZEPPELIN][1][3], work)
        print(f"controls: {count} changed sources of OpenZeppelin are refused, and {more} that the reader cannot decide")
        print(f"attributes: {left_out(args, work)} sources are refused in which the compiler leaves entry points out")
        print(f"meaning: {misread(args, work)} sources that were once accepted with another class are not any more, and an L1 handler and an unknown component are named")
        print(f"cross-check: {crossed(args, work)} other classes in the place of the official one take exactly the changed entry points away")
        print(f"wildcards: checked two compiled classes, their crossed inputs and {literal_globs(args, work)} refusals")
        print(f"namesakes: {still_read(args, work)} sources with a function of a component that has the name of an entry point are read")
        count = unread(args, TOKEN, UNREAD, work) + unread(args, POOL, POOL_UNREAD, work)
        print(f"constructs: {count} valid sources are refused where they use what is not read, and "
              f"{unread(args, POOL, POOL_INVALID, work, valid=False)} invalid ones")
        for name in RUNS:
            calls, returned, system = runs(args, name, found[name][1], work)
            print(f"{name}: {calls} calls of the class agree with the source, {returned} of them return, with {system} system calls")


if __name__ == "__main__":
    try:
        main()
    except ValueError as error:
        sys.exit(f"error: {error}")
