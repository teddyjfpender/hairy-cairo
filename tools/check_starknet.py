"""Compare native Starknet source expansion with the pinned plugin and Scarb classes.

Usage:
  python3 -I tools/check_starknet.py PATH_TO_HC_SYNTAX
  python3 -I tools/check_starknet.py PATH_TO_HC_SYNTAX --project PATH --contracts TARGET/dev
  python3 -I tools/check_starknet.py PATH_TO_HC_SYNTAX --project PATH --compile-project --hs HC_HS --oracle HC_ORACLE

--contracts compares selectors, ABI names, mutability, and events to existing
Scarb artifacts. --compile-project separately checks native ordinary Sierra
wrappers and compares two CASM compilers on the same native Sierra. This does
not build deployable classes or establish equivalence to Scarb's Sierra.
Set HC_SCARB_METADATA only for trusted offline Scarb metadata.
"""
from __future__ import annotations

import argparse
from collections import Counter
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import UPSTREAM_VERSION, upstream_crate  # noqa: E402

TARGET = ("--target-cairo", UPSTREAM_VERSION)


def require(ok: bool, message: str) -> None:
    if not ok:
        raise ValueError(message)


def run(binary: Path, mode: str, path: Path, error: str | None = None) -> str:
    p = subprocess.run([binary, *TARGET, mode, path], capture_output=True, text=True, timeout=120)
    if error:
        require(p.returncode > 0 and error in p.stderr and not p.stdout,
                f"{path}: expected {error}, got exit {p.returncode}, {p.stderr.strip()}")
    else:
        require(p.returncode == 0, f"{path}: {mode} failed ({p.returncode}): {p.stderr.strip()}")
    return p.stdout


def inventory(binary: Path, source: Path) -> dict:
    data = json.loads(run(binary, "--starknet", source))
    require(data["stage"] == "source-expansion", f"{source}: invalid inventory stage")
    targets = {unit["name"] for unit in data["components"]}
    for contract in data["contracts"]:
        name = contract["name"]
        for link in contract["bindings"]:
            require(link["target"] in targets, f"{name}: unresolved component")
            require(link["storage"] in contract["storage"], f"{name}: missing substorage")
            require(link["event"] in contract["events"], f"{name}: missing event")
        selectors = [int(entry["selector"]) for entry in contract["entries"]]
        require(len(selectors) == len(set(selectors)), f"{name}: duplicate selector")
    return data


def match_class(unit: dict, contract_class: dict) -> None:
    """Match independently counted selectors and ABI entries, including nested interfaces."""
    name = unit["name"]
    entries = unit["entries"]
    expected = Counter((kind.lower(), int(item["selector"], 0))
                       for kind, group in contract_class["entry_points_by_type"].items() for item in group)
    actual = Counter((e["kind"], int(e["selector"])) for e in entries)
    require(actual == expected, f"{name}: selector or entry point kind differs")

    abi = contract_class["abi"]
    if isinstance(abi, str):
        abi = json.loads(abi)
    active = {item["interface_name"] for item in abi if item["type"] == "impl"}
    interfaces = {item["name"] for item in abi if item["type"] == "interface"}
    require(active <= interfaces, f"{name}: unresolved ABI interface")
    methods = [item for group in abi
               for item in (group["items"] if group["type"] == "interface" and group["name"] in active
                            else [group])
               if item["type"] in {"constructor", "function", "l1_handler"}]
    expected = Counter(("external" if m["type"] == "function" else m["type"], m["name"],
                        m.get("state_mutability") == "view", tuple(i["name"] for i in m["inputs"]))
                       for m in methods)
    actual = Counter((e["kind"], e["name"], e["view"], tuple(e["inputs"])) for e in entries)
    require(actual == expected, f"{name}: ABI entry point name, kind, parameter order or mutability differs")

    events = [e for e in abi if e["type"] == "event" and e["name"] == name + "::Event"]
    require(len(events) == 1, f"{name}: expected one root ABI event")
    variants = events[0].get("variants", [])
    require([v["name"] for v in variants] == unit["events"], f"{name}: ABI event variants differ")
    payloads = {v["name"]: v["type"] for v in variants}
    for link in unit["bindings"]:
        require(payloads.get(link["event"]) == link["target"] + "::Event",
                f"{name}: component event payload differs")


def compare(report: dict, directory: Path) -> None:
    """Use Scarb's exact module paths, never just the final module name."""
    base = directory.resolve()
    classes: dict[str, Path] = {}
    manifests = sorted(base.glob("*.starknet_artifacts.json"))
    require(bool(manifests), f"{directory}: no Scarb Starknet artifact manifest")
    for manifest in manifests:
        for item in json.loads(manifest.read_text(encoding="utf-8"))["contracts"]:
            name = item["module_path"]
            require(name not in classes, f"{name}: ambiguous Scarb artifact")
            path = (base / item["artifacts"]["sierra"]).resolve()
            require(path.is_relative_to(base) and path.name.endswith(".contract_class.json"),
                    f"{name}: unexpected class artifact path")
            classes[name] = path
    contracts = report["contracts"]
    require(bool(contracts), "no contracts found in source project")
    require(Counter(unit["name"] for unit in contracts) == Counter(classes.keys()),
            "source contract paths and Scarb artifact paths differ")
    for unit in contracts:
        match_class(unit, json.loads(classes[unit["name"]].read_text(encoding="utf-8")))


def check_expansion(binary: Path, path: Path, expected: list[str]) -> None:
    expanded = run(binary, "--expand", path)
    require("component!(" not in expanded, f"{path}: unexpanded component macro")
    for name in expected:
        require(name in expanded, f"{path}: missing generated declaration {name}")
    pretty = path.with_suffix(".expanded.cairo")
    pretty.write_text(expanded, encoding="utf-8")
    run(binary, "--check", pretty)


def pinned(binary: Path, tmp: Path) -> tuple[int, int]:
    root = upstream_crate("cairo-lang-starknet") / "src" / "plugin" / "plugin_test_data"
    passed = rejected = 0
    fixtures = [
        root / owner / name
        for owner, files in (
            ("contracts", ("with_component", "with_component_diagnostics")),
            ("components", ("component", "diagnostics", "embeddable_as", "no_body", "no_storage")),
        )
        for name in files
    ]
    for fixture in fixtures:
        raw = fixture.read_text(encoding="utf-8")
        for i, section in enumerate(re.split(r"^//! > =+\s*$", raw, flags=re.M)):
            parts = dict(re.findall(r"^//! > (\w+)\n(.*?)(?=^//! > |\Z)", section, re.M | re.S))
            if "cairo_code" not in parts:
                continue
            path = tmp / f"{fixture.name}_{i}.cairo"
            path.write_text(parts["cairo_code"], encoding="utf-8")
            if fixture.name == "no_body":
                # Let normal module discovery finish before testing the plugin.
                (tmp / "test_component.cairo").touch()
            if re.search(r"^error\[", parts["expected_diagnostics"], re.M):
                run(binary, "--starknet", path, "E2200")
                rejected += 1
                continue
            data = inventory(binary, path)
            if fixture.parent.name == "components":
                require(data["components"] and not data["contracts"], f"{path}: missing component")
                expected = re.findall(r"#\[embeddable_as\((\w+)\)\]", parts["cairo_code"])
                check_expansion(binary, path, ["struct ComponentState", "trait HasComponent",
                                                *(f"pub impl {name}" for name in expected)])
                passed += 1
                continue
            expected = re.findall(r"\bimpl (HasComponentImpl_\w+)\b", parts["generated_cairo_code"])
            actual = [link["impl"] for unit in data["contracts"] for link in unit["bindings"]]
            require(expected and expected == actual, f"{path}: generated component implementations differ")
            check_expansion(binary, path, expected + ["struct ContractState", "struct ComponentState",
                                                      "trait HasComponent", "fn get_component_mut", "fn emit"])
            passed += 1
    require((passed, rejected) == (5 if UPSTREAM_VERSION == "2.19.6" else 6, 23),
            f"unexpected pinned fixture counts {passed}/{rejected}")
    return passed, rejected


PART = """#[starknet::component]
pub mod Counter {
    #[storage]
    pub struct Storage { pub n: u32 }
}
"""
API = """#[starknet::interface]
pub trait IView<T> {
    fn read(self: @T) -> u32;
}
"""
APP = """mod counter;
mod api;
#[starknet::contract]
mod Example {
    use super::counter::Counter as Alias;
    component!(path: Alias, storage: count, event: Changed,);
    #[storage]
    struct Storage { #[substorage(v0)] count: Alias::Storage }
    #[event]
    #[derive(Drop, starknet::Event)]
    enum Event { #[flat] Changed: Alias::Event }
    #[constructor]
    fn constructor(ref self: ContractState) {}
    #[abi(embed_v0)]
    impl View of super::api::IView<ContractState> {
        fn read(self: @ContractState) -> u32 { 7 }
    }
}
"""


def package(binary: Path, tmp: Path) -> int:
    """Use an independent, multi-file Scarb package, including malformed variants."""
    project = tmp / "package"
    src = project / "src"
    src.mkdir(parents=True)
    (project / "Scarb.toml").write_text(
        '[package]\nname = "demo"\nversion = "0.1.0"\nedition = "2024_07"\n'
        '[dependencies]\nstarknet = ">=2.0.0"\n[[target.starknet-contract]]\n',
        encoding="utf-8")
    (src / "counter.cairo").write_text(PART, encoding="utf-8")
    (src / "api.cairo").write_text(API, encoding="utf-8")
    lib = src / "lib.cairo"
    lib.write_text(APP, encoding="utf-8")
    report = inventory(binary, project)
    unit, = report["contracts"]
    link, = unit["bindings"]
    iface, = report["interfaces"]
    require(unit["name"] == "demo::Example" and link["target"] == "demo::counter::Counter"
            and link["storage"] == "count" and link["event"] == "Changed", "component alias failed")
    require(iface["name"] == "demo::api::IView" and len(iface["entries"]) == 1,
            "missing cross-file interface")
    require([(e["kind"], e["name"], e["view"]) for e in unit["entries"]]
            == [("constructor", "constructor", False), ("external", "read", True)], "embedded method missing")
    require(iface["entries"][0]["selector"] == unit["entries"][1]["selector"], "interface selector mismatch")
    check_expansion(binary, src / "api.cairo", ["trait IViewDispatcherTrait", "struct IViewDispatcher",
                                               "struct IViewSafeLibraryDispatcher", "SyscallResult"])
    changes = [
        ("Changed: Alias::Event", "Changed: u32", "E2041"),
        ("Changed: Alias::Event", "Changed", "E2041"),
        ("#[derive(Drop, starknet::Event)]", "", "E2311"),
        ("#[substorage(v0)]", "#[substorage(v1)]", "E2200"),
        ("path: Alias", "path: Alias::<u32>", "E2017"),
        ("#[storage]", "component!(path: Alias, storage: count, event: Changed); #[storage]", "E2118"),
        ("#[event]", "", "E2200"),
        ("#[storage]", "", "E2200"),
        ("fn constructor", "fn other", "E2200"),
        ("fn constructor", "fn constructor<T>", "E2200"),
        ("ref self: ContractState", "ref state: ContractState", "E2200"),
        ("#[constructor]", "#[l1_handler]", "E2200"),
        ("#[constructor]", "#[external(v0)] #[raw_output]", "E2200"),
    ]
    for old, new, error in changes:
        lib.write_text(APP.replace(old, new), encoding="utf-8")
        run(binary, "--starknet", project, error)
    return len(changes)


WRAPPERS = """#[starknet::interface]
pub trait ICounter<T> {
    fn set(ref self: T, x: u32);
    fn get(self: @T) -> u32;
}
#[starknet::contract]
pub mod Counter {
    use starknet::storage::{StoragePointerReadAccess, StoragePointerWriteAccess};
    #[storage] struct Storage { n:u32 }
    #[abi(embed_v0)]
    impl CounterImpl of super::ICounter<ContractState> {
        fn set(ref self: ContractState,x: u32) { self.n.write(x); }
        fn get(self: @ContractState) -> u32 { self.n.read() }
    }
    #[external(v0)]
    fn increment(ref self:ContractState,ref value:u32) -> u32 {
        value += 1;
        value + self.n.read()
    }
    #[external(v0)] #[raw_output]
    fn data(self:@ContractState)->Span<felt252> { array![3, 8].span() }
    pub fn exercise() -> (u32,felt252,felt252,felt252,felt252) {
        let out = __wrapper__CounterImpl__set(array![42].span());
        let read = __wrapper__CounterImpl__get(array![].span());
        let changed = __wrapper__increment(array![6].span());
        let raw = __wrapper__data(array![].span());
        (out.len(), *read[0], *changed[0], *changed[1], *raw[1])
    }
    pub fn missing() { let _ = __wrapper__CounterImpl__set(array![].span()); }
    pub fn extra() { let _ = __wrapper__CounterImpl__get(array![3].span()); }
}
fn main()->(u32,felt252,felt252,felt252,felt252) { Counter::exercise() }
"""


DISPATCH = """#[starknet::interface]
pub trait IOps<T> {
    fn fetch(self: @T, key: u32) -> felt252;
    fn set(ref self: T, key: u32, value: felt252);
}
pub fn fetch(addr:starknet::ContractAddress, key:u32) -> felt252 {
    IOpsDispatcher { contract_address:addr }.fetch(key)
}
pub fn read_safe(addr:starknet::ContractAddress, key:u32) -> starknet::SyscallResult<felt252> {
    IOpsSafeDispatcher { contract_address:addr }.fetch(key)
}
pub fn put(hash:starknet::ClassHash, key:u32) {
    IOpsLibraryDispatcher { class_hash:hash }.set(key, 13);
}
pub fn put_safe(hash:starknet::ClassHash, key:u32)->starknet::SyscallResult<()> {
    IOpsSafeLibraryDispatcher { class_hash:hash }.set(key, 13)
}
pub fn inspect_reply(addr:starknet::ContractAddress, key:u32) -> felt252 {
    let input = array![key.into()];
    let payload = starknet::syscalls::call_contract_syscall(addr, 15, input.span()).unwrap_err();
    let mut view = payload.span();
    let tag = view.pop_front().expect('missing');
    if *tag != 0 { panic(payload); };
    *view.pop_front().unwrap()
}
"""


STORAGE = """#[starknet::component]
pub mod Counter {
    #[storage]
    pub struct Storage { pub count: u32 }
}
#[starknet::contract]
pub mod Numbers {
    use super::Counter;
    use starknet::storage::{StoragePointerReadAccess, StoragePointerWriteAccess, StorageMapWriteAccess,
        StorageMapReadAccess, StoragePathEntry, Map};
    component!(path: Counter, storage: counter, event: Count);
    #[derive(Copy, Drop, starknet::Store)]
    struct Record { active:bool, pair:(u32, u256) }
    #[storage]
    struct Storage {
        #[substorage(v0)] counter: Counter::Storage,
        signed: i32,
        active: bool,
        owner: starknet::EthAddress,
        wide: u256,
        balances: Map<felt252, u64>,
        nested: Map<u32, Map<felt252, u16>>,
        record: Record,
        optional: Option<Record>,
    }
    #[event] #[derive(Drop, starknet::Event)] enum Event { Count: Counter::Event }
    #[external(v0)]
    pub fn write(ref self: ContractState, value:u32) {
        self.counter.count.write(value);
        self.signed.write(-17);
        self.active.write(true);
        self.owner.write(0x200000000000000000000000000000017_felt252.try_into().unwrap());
        self.wide.write(0x10000000000000000000000000000000a);
        self.balances.write(33, 600);
        self.nested.entry(1).write(5, 9);
        self.nested.entry(2).write(5, 11);
        self.record.write(Record { active:true, pair:(13, 0x200000000000000000000000000000004) });
        assert(self.optional.read().is_none(), 'missing default');
        self.optional.write(Some(Record { active:false, pair:(7, 0x300000000000000000000000000000002) }));
        let Record { active, pair:(n, word) } = self.optional.read().unwrap();
        assert(!active && n == 7 && word.low == 2 && word.high == 3, 'optional fields');
        self.optional.write(None);
        assert(self.optional.read().is_none(), 'optional reset');
    }
    #[external(v0)]
    pub fn read(self: @ContractState) -> (u32, i32, bool, u256, u64, u64, u16, u16) {
        let Record { active, pair:(n, word) } = self.record.read();
        assert(active && n == 13 && word.low == 4 && word.high == 2, 'packed fields');
        let owner: felt252 = self.owner.read().into();
        assert(owner == 0x200000000000000000000000000000017, 'stored address');
        (self.counter.count.read(), self.signed.read(), self.active.read(), self.wide.read(),
        self.balances.read(33), self.balances.read(34),
        self.nested.entry(1).read(5), self.nested.entry(2).read(5))
    }
}
fn main()->(u32, i32, bool, u256, u64, u64, u16, u16) {
    let mut state = Numbers::unsafe_new_contract_state();
    Numbers::write(ref state, 42);
    Numbers::read(@state)
}
fn environment()->(starknet::ContractAddress,starknet::ContractAddress,u64,u64,u64,felt252) {
    (starknet::get_caller_address(), starknet::get_contract_address(), starknet::get_block_number(),
     starknet::get_block_timestamp(), starknet::get_block_info().block_number, starknet::get_tx_info().nonce)
}
"""


def checked(*args: str | Path, timeout: int = 120) -> str:
    proc = subprocess.run(args, capture_output=True, text=True, timeout=timeout)
    require(proc.returncode == 0, f"{args[0]} {args[1]} failed: {proc.stderr.strip()}")
    return proc.stdout


def compile_program(hs: Path, oracle: Path, src: Path, tmp: Path, flags: tuple[str, ...] = (),
                    *, timeout: int = 120) -> Path:
    sierra, casm, upstream = [tmp / name for name in ("program.json", "local.json", "reference.json")]
    checked(hs, "compile-cairo", src, "-o", sierra, "--casm", casm, "--frontend", "native",
            *TARGET, *flags, timeout=timeout)
    checked(oracle, "casm", sierra, "-o", upstream, *flags, timeout=timeout)
    actual, expected = (json.loads(path.read_text()) for path in (casm, upstream))
    for field in ("instructions", "bytecode"):
        require(expected[field] == actual[field], f"{src}: CASM {field} mismatch")
    return sierra


def check_wrappers(report: dict, program: dict) -> int:
    """Check the exact generated paths, including local names of embedded impl aliases."""
    root = Counter(e["wrapper"] for u in report["contracts"] if not u["dependency"] for e in u["entries"])
    optional = Counter(e["wrapper"] for u in report["contracts"] if u["dependency"] for e in u["entries"])
    require(bool(root), "no contract entry points found in the root package")
    wrappers = [fn for fn in program["funcs"] if "::__wrapper__" in fn["id"]["debug_name"]]
    actual = Counter(fn["id"]["debug_name"] for fn in wrappers)
    require(root <= actual <= root + optional,
            f"missing wrappers {list(root - actual)}, unexpected wrappers {list(actual - root - optional)}")
    for fn in wrappers:
        signature = fn["signature"]
        args, outputs = ([ty["debug_name"] for ty in signature[side]] for side in ("param_types", "ret_types"))
        span = "core::array::Span::<core::felt252>"
        require(args and outputs and args[-1] == span and outputs[-1] == f"core::panics::PanicResult::<({span},)>"
                and args[:-1] == outputs[:-1] and {"GasBuiltin", "System"} <= set(args[:-1]),
                f"{fn['id']['debug_name']}: unexpected wrapper signature {signature}")
    return len(wrappers)


def compile_project(hs: Path, oracle: Path, src: Path, report: dict, tmp: Path) -> None:
    sierra = compile_program(hs, oracle, src, tmp, timeout=900)
    program = json.loads(sierra.read_text(encoding="utf-8"))
    count = check_wrappers(report, program)
    print(f"Native ordinary Sierra: {len(program['funcs'])} functions, {count} verified wrapper signatures, "
          f"{len(program['statements'])} statements")
    del program
    artifact = json.loads((tmp / "local.json").read_text(encoding="utf-8"))
    print(f"CASM on native Sierra matches cairo-lang {UPSTREAM_VERSION} for "
          f"{len(artifact['instructions'])} instructions and {len(artifact['bytecode'])} bytecode words")


def execute_wrappers(hs: Path, oracle: Path, tmp: Path) -> None:
    """Call generated wrappers via a Cairo harness in the containing module."""
    src = tmp / "wrapped.cairo"
    src.write_text(WRAPPERS, encoding="utf-8")
    sierra = compile_program(hs, oracle, src, tmp)
    for entry, status, expected in (
        ("main", "success", [0, 42, 7, 49, 8]),
        ("missing", "panic", [int.from_bytes(b"Failed to deserialize param #1", "big")]),
        ("extra", "panic", [int.from_bytes(b"Input too long for arguments", "big")]),
    ):
        result = json.loads(checked(oracle, "run", sierra, "--entry", "::" + entry))
        require(result["status"] == status and list(map(int, result["values"])) == expected,
                f"{entry}: unexpected wrapper response {result}")


def execute_dispatch(hs: Path, oracle: Path, tmp: Path) -> None:
    """Undeployed targets give deterministic host errors for both kinds of dispatch."""
    src = tmp / "dispatch.cairo"
    src.write_text(DISPATCH, encoding="utf-8")
    sierra = compile_program(hs, oracle, src, tmp)
    for entry, errors in (
        ("fetch", [b"CONTRACT_NOT_DEPLOYED", b"ENTRYPOINT_FAILED"]),
        ("inspect_reply", [b"CONTRACT_NOT_DEPLOYED", b"ENTRYPOINT_FAILED"]),
        ("read_safe", None),
        ("put", [b"CLASS_HASH_NOT_DECLARED"]),
        ("put_safe", None),
    ):
        result = json.loads(checked(oracle, "run", sierra, "--entry", "::" + entry, "--arg", "1", "--arg", "9"))
        values = list(map(int, result["values"]))
        if errors is not None:
            require(result["status"] == "panic" and values == [int.from_bytes(e, "big") for e in errors],
                    f"{entry}: incorrect dispatcher panic")
        else:
            # A returned Err is the tag followed by array start and end pointers.
            length = 2 if entry == "read_safe" else 1
            require(result["status"] == "success" and len(values) == 3 and values[0] == 1
                    and values[2] - values[1] == length, f"{entry}: incorrect safe dispatcher result")


EVENTS = """#[starknet::component]
pub mod Counter {
    #[storage] pub struct Storage {}
    #[derive(Drop, starknet::Event)]
    pub struct Changed { #[key] pub index: u32, pub quantity: u256 }
    #[event] #[derive(Drop, starknet::Event)]
    pub enum Event { Changed: Changed }
    pub fn record<C, +Drop<C>, +HasComponent<C>>(ref self: ComponentState<C>) {
        self.emit(Changed { index: 13, quantity: 17 });
    }
}
#[starknet::contract]
pub mod App {
    use super::Counter;
    component!(path: Counter, storage: count, event: CounterEvent);
    #[storage] pub struct Storage { #[substorage(v0)] pub count: Counter::Storage }
    #[derive(Drop, starknet::Event)] pub struct Other { pub value: u64 }
    #[event] #[derive(Drop, starknet::Event)]
    pub enum Event { #[flat] CounterEvent: Counter::Event, Other: Other }
    #[external(v0)]
    pub fn fire(ref self: ContractState) {
        Counter::record(ref self.count);
        self.emit(Other { value: 19 });
        self.emit(Event::Other(Other { value: 21 }));
    }
}
fn main() -> (felt252, felt252, felt252, felt252, u32, u32) {
    let item = Counter::Changed { index:13, quantity:0x100000000000000000000000000000011 };
    let inner: Counter::Event = item.into();
    let event: App::Event = inner.into();
    let mut keys = array![];
    let mut data = array![];
    starknet::Event::append_keys_and_data(@event, ref keys, ref data);
    let mut ks = keys.span();
    let mut ds = data.span();
    let value = starknet::Event::<App::Event>::deserialize(ref ks, ref ds).unwrap();
    match value {
        App::Event::CounterEvent(Counter::Event::Changed(c)) =>
            (*keys.at(0), *keys.at(1), *data.at(0), *data.at(1), c.index, ks.len()),
        App::Event::Other(_) => panic!("unexpected variant"),
    }
}
fn tagged() -> (u64,u32,u32) {
    let item = App::Event::Other(App::Other { value:37 });
    let mut keys = array![];
    let mut data = array![];
    starknet::Event::append_keys_and_data(@item, ref keys, ref data);
    let mut ks = keys.span();
    let mut ds = data.span();
    let value = starknet::Event::<App::Event>::deserialize(ref ks, ref ds).unwrap();
    match value {
        App::Event::CounterEvent(_) => panic!("unexpected variant"),
        App::Event::Other(o) => (o.value, ks.len(), ds.len()),
    }
}
fn emit_events() -> u32 {
    let mut state = App::unsafe_new_contract_state();
    App::fire(ref state);
    7
}
"""


def execute_events(syntax: Path, hs: Path, oracle: Path, tmp: Path) -> None:
    """Check the event wire layout, flat fallback and the actual emitter syscall."""
    src = tmp / "events.cairo"
    src.write_text(EVENTS, encoding="utf-8")
    check_expansion(syntax, src, ["impl ContractStateEventEmitter", "impl ChangedIsEvent",
                                  "impl EventIntoEvent0", "impl EventIntoEvent1"])
    # selector!("Changed"), verified with the pinned Scarb plugin. A flat
    # component variant must not prepend its own selector.
    changed = 0x6B509EC4B01924719CEF447B6ABA95B203FE19AE6E96554BECEE93DD9C926B
    for flags in ((), ("--no-gas",)):
        sierra = compile_program(hs, oracle, src, tmp, flags)
        for entry, expected in (("main", [changed, 13, 17, 1, 13, 2]), ("tagged", [37, 0, 0]), ("emit_events", [7])):
            status = "success"
            if flags and entry == "emit_events":
                status, expected = "panic", [int.from_bytes(b"Syscall out of gas", "big")]
            result = json.loads(checked(oracle, "run", sierra, "--entry", "::" + entry, *flags))
            require(result["status"] == status and list(map(int, result["values"])) == expected,
                    f"{entry}: unexpected event result {result}")
    for bad in ("struct Payload<T> { item: T }", "enum Envelope<T> { Item: T }",
                "struct Payload { #[nested] item: u32 }", "enum Envelope { #[serde] Item: u32 }"):
        src.write_text("#[derive(starknet::Event)] " + bad, encoding="utf-8")
        run(syntax, "--expand", src, "E2200")


PACKED = """#[starknet::contract]
pub mod App {
    use starknet::storage::{StoragePointerReadAccess, StoragePointerWriteAccess};
    use starknet::storage_access::StorePacking;
    #[derive(Copy, Drop)]
    struct Tick { n: u32 }
    impl TickPack of StorePacking<Tick, felt252> {
        fn pack(value: Tick) -> felt252 { value.n.into() + 11 }
        fn unpack(value: felt252) -> Tick { Tick { n:(value-11).try_into().unwrap() } }
    }
    #[derive(Copy, Drop)]
    struct Wrapped<T> { item: T }
    impl WrappedPack<T> of StorePacking<Wrapped<T>, T> {
        fn pack(value: Wrapped<T>) -> T { value.item }
        fn unpack(value: T) -> Wrapped<T> { Wrapped { item:value } }
    }
    #[derive(Copy, Drop, starknet::Store)]
    struct Record { weight: u8, pair: Wrapped<(u16,u32)>, tick: Tick }
    #[storage] struct Storage { record: Record }
    #[external(v0)]
    pub fn test(ref self: ContractState)->(u8,u16,u32,u32) {
        self.record.write(Record {weight: 7,pair: Wrapped {item:(41,83)},tick:Tick{n:17}});
        let Record {weight,pair,tick}=self.record.read();
        let (a,b)=pair.item;
        (weight,a,b,tick.n)
    }
}
use starknet::SyscallResultTrait;
fn main()->(u8,u16,u32,u32,felt252,felt252,felt252,felt252) {
    let mut state=App::unsafe_new_contract_state();
    let (a,b,c,d)=App::test(ref state);
    let slot=starknet::storage_access::storage_base_address_from_felt252(selector!("record"));
    let inspect = |i:u8| {
        let address = starknet::storage_access::storage_address_from_base_and_offset(slot, i);
        starknet::syscalls::storage_read_syscall(0, address).unwrap_syscall()
    };
    (a,b,c,d,inspect(0),inspect(1),inspect(2),inspect(3))
}
"""


def execute_packing(hs: Path, oracle: Path, tmp: Path) -> None:
    """Read raw cells as well as typed values so matching pack/unpack errors cannot cancel."""
    src = tmp / "packed.cairo"
    src.write_text(PACKED, encoding="utf-8")
    sierra = compile_program(hs, oracle, src, tmp)
    result = json.loads(checked(oracle, "run", sierra))
    require(result["status"] == "success" and list(map(int, result["values"])) == [7, 41, 83, 17, 7, 41, 83, 28],
            f"incorrect packed representation or field offsets: {result}")
    for bad, message in (
        ("fn unpack(value: u32) -> Tick { Tick { n:value } }", "expected core::felt252"),
        ("fn read(value: felt252) -> Tick { Tick { n:0 } }", "invalid StorePacking method"),
    ):
        src.write_text(re.sub(r"fn unpack\(value: felt252\).*", bad, PACKED), encoding="utf-8")
        sierra.unlink(missing_ok=True)
        p = subprocess.run([hs, "compile-cairo", src, "-o", sierra, *TARGET], capture_output=True, text=True, timeout=120)
        require(p.returncode > 0 and message in p.stderr and not sierra.exists(),
                f"expected packing rejection {message}: {p.stderr.strip()}")


CUSTOM_HASH = """#[starknet::contract]
pub mod App {
    use starknet::storage::{Map, StoragePath, StoragePathEntry, StoragePointerReadAccess,
                           StoragePointerWriteAccess};
    use core::hash::{Hash, HashStateTrait};
    #[derive(Copy, Drop)]
    struct Key { x: u32, y: u32 }
    impl KeyHash<S, +HashStateTrait<S>, +Drop<S>> of Hash<Key, S> {
        fn update_state(state: S, value: Key) -> S {
            state.update(value.y.into()).update(value.x.into()).update(17)
        }
    }
    #[storage] struct Storage { accounts: Map<Key, u64> }
    #[external(v0)]
    pub fn test(ref self: ContractState) -> (u64, u64) {
        let key = Key { x: 9, y: 27 };
        let mut cached: Option<(StoragePath, StoragePath)> = None;
        if key.x != key.y {
            cached = Some((self.accounts.entry(key), self.accounts.entry(Key { x:27, y:9 })));
        }
        let (here, other) = cached.unwrap();
        here.write(43);
        (here.read(), other.read())
    }
}
use starknet::SyscallResultTrait;
use core::pedersen::pedersen;
fn main() -> (u64, u64, felt252) {
    let mut state = App::unsafe_new_contract_state();
    let (a,b) = App::test(ref state);
    let hashed = pedersen(pedersen(pedersen(selector!("accounts"), 27), 9), 17);
    let base = starknet::storage_access::storage_base_address_from_felt252(hashed);
    let slot = starknet::storage_access::storage_address_from_base(base);
    let cell = starknet::syscalls::storage_read_syscall(0, slot).unwrap_syscall();
    (a, b, cell)
}
"""


def execute_hash(hs: Path, oracle: Path, tmp: Path) -> None:
    """A custom Hash implementation controls key order and can add more updates."""
    src = tmp / "custom.cairo"
    src.write_text(CUSTOM_HASH, encoding="utf-8")
    sierra = compile_program(hs, oracle, src, tmp)
    result = json.loads(checked(oracle, "run", sierra))
    require(result["status"] == "success" and list(map(int, result["values"])) == [43, 0, 43],
            f"incorrect custom storage key digest: {result}")


COMPONENT_DEPENDENCY = """#[starknet::component]
pub mod Counter {
    #[storage] pub struct Storage { pub count: u32 }
}

#[starknet::component]
pub mod Reader {
    use super::Counter;
    use starknet::storage::{StoragePointerReadAccess, StoragePointerWriteAccess};
    #[storage] pub struct Storage {}
    pub fn set<C, +Drop<C>, +HasComponent<C>, impl Partner: Counter::HasComponent<C>>(
        ref self: ComponentState<C>, n: u32,
    ) {
        let mut target = get_dep_component_mut!(ref self, Partner);
        target.count.write(n);
    }
    pub fn view<C, +HasComponent<C>, impl Partner: Counter::HasComponent<C>>(
        self: @ComponentState<C>,
    ) -> u32 {
        let target = get_dep_component!(self, Partner);
        target.count.read()
    }
}

#[starknet::contract]
pub mod App {
    use super::{Reader, Counter};
    component!(path: Reader, storage: reader, event: ReaderEvent);
    component!(path: Counter, storage: counter, event: CounterEvent);
    #[storage] pub struct Storage {
        #[substorage(v0)] pub reader: Reader::Storage,
        #[substorage(v0)] pub counter: Counter::Storage,
    }
    #[event] #[derive(Drop, starknet::Event)] pub enum Event {
        #[flat] ReaderEvent: Reader::Event,
        #[flat] CounterEvent: Counter::Event,
    }
    #[external(v0)]
    pub fn test(ref self: ContractState) -> u32 {
        Reader::set(ref self.reader, 37);
        Reader::view(@self.reader)
    }
}
fn main() -> u32 {
    let mut state = App::unsafe_new_contract_state();
    App::test(ref state)
}
"""


EMBEDDED = """#[starknet::interface]
pub trait ICounter<T> {
    fn assign(ref self: T, value: u32);
    fn current(self: @T) -> u32;
}
#[starknet::component]
pub mod Counter {
    use super::ICounter;
    use starknet::storage::{StoragePointerReadAccess, StoragePointerWriteAccess};
    #[storage] pub struct Storage { value: u32 }
    #[embeddable_as(CounterImpl)]
    impl Internal<TContractState, +HasComponent<TContractState>> of ICounter<ComponentState<TContractState>> {
        fn assign(ref self: ComponentState<TContractState>, value: u32) {
            self.value.write(value);
        }
        fn current(self: @ComponentState<TContractState>) -> u32 {
            self.value.read()
        }
    }
}
#[starknet::contract]
pub mod App {
    use super::{Counter as Alias, ICounter};
    component!(path: Alias, storage: counter, event: CounterEvent);
    #[abi(embed_v0)]
    impl MyCounter = Alias::CounterImpl<ContractState>;
    #[storage] struct Storage {
        #[substorage(v0)] counter: Alias::Storage,
    }
    #[event] #[derive(Drop, starknet::Event)] enum Event {
        #[flat] CounterEvent: Alias::Event,
    }
    pub fn test() -> (u32, u32) {
        let mut state = unsafe_new_contract_state();
        MyCounter::assign(ref state, 72);
        let a = state.current();
        state.assign(19);
        (a, MyCounter::current(@state))
    }
}
fn main()->(u32,u32) { App::test() }
"""


def execute_embedded(syntax: Path, hs: Path, oracle: Path, tmp: Path) -> None:
    src = tmp / "embedded.cairo"
    src.write_text(EMBEDDED, encoding="utf-8")
    report = inventory(syntax, src)
    contract, = report["contracts"]
    require([(e["name"], e["view"]) for e in contract["entries"]] == [("assign", False), ("current", True)],
            "embedded ABI did not preserve the component methods")
    check_expansion(syntax, src, ["pub impl CounterImpl", "HasComponent::get_component_mut",
                                  "__wrapper__MyCounter__assign", "__wrapper__MyCounter__current"])
    renamed = (EMBEDDED.replace("#[abi(embed_v0)]", "use Alias::CounterImpl as Direct;")
               .replace(" = Alias::CounterImpl", " = Direct"))
    for text in (EMBEDDED, renamed):
        src.write_text(text, encoding="utf-8")
        sierra = compile_program(hs, oracle, src, tmp)
        program = json.loads(sierra.read_text(encoding="utf-8"))
        if text == EMBEDDED:
            check_wrappers(report, program)
        else:
            require(not any("::__wrapper__" in fn["id"]["debug_name"] for fn in program["funcs"]),
                    "exposed a local implementation alias without #[abi(embed_v0)]")
        result = json.loads(checked(oracle, "run", sierra))
        require(result["status"] == "success" and list(map(int, result["values"])) == [72, 19],
                f"incorrect embedded component call {result}")
    # Scarb's ABI plugin needs a module name to locate the generated trait.
    src.write_text(renamed.replace("as Direct;", "as Direct;\n    #[abi(embed_v0)]"), encoding="utf-8")
    run(syntax, "--starknet", src, "E0006")


def execute_component_dependency(syntax: Path, hs: Path, oracle: Path, tmp: Path) -> None:
    src = tmp / "dependent.cairo"
    src.write_text(COMPONENT_DEPENDENCY, encoding="utf-8")
    check_expansion(syntax, src, ["HasComponent::get_contract", "HasComponent::get_contract_mut",
                                  "Partner::get_component", "Partner::get_component_mut"])
    sierra = compile_program(hs, oracle, src, tmp)
    result = json.loads(checked(oracle, "run", sierra))
    require(result["status"] == "success" and list(map(int, result["values"])) == [37],
            f"dependent component read after update returned {result}")
    for bad in ("get_dep_component_mut!(self, Partner)", "get_dep_component!(self)",
                "get_dep_component!(self, 1)"):
        src.write_text("fn invoke() { " + bad + "; }", encoding="utf-8")
        run(syntax, "--expand", src, "E2200")


NESTED_STORAGE = """#[starknet::contract]
pub mod Tables {
    use starknet::storage::{StoragePointerReadAccess, StoragePointerWriteAccess, StorageMapWriteAccess,
        StorageMapReadAccess, StoragePathEntry, Map};
    use starknet::storage_access::{storage_base_address_from_felt252, storage_address_from_base};
    use starknet::syscalls::storage_read_syscall;
    use starknet::SyscallResultTrait;
    #[starknet::storage_node]
    struct Row {
        #[rename("size")] count: u64,
        entries: Map<u32, u32>,
    }
    #[starknet::storage_node]
    struct Container {
        #[flat] row: Row,
        child: Row,
    }
    #[storage] struct Storage {
        #[rename("cells")] rows: Map<u32, Container>,
        first: Row,
    }
    pub fn run() -> (u64, u64, u32, u64, u64, felt252) {
        let mut state = unsafe_new_contract_state();
        let row = state.rows.entry(7);
        row.row.count.write(29);
        row.child.count.write(11);
        row.child.entries.write(2, 73);
        state.first.count.write(51);
        let view: starknet::storage::StoragePath<Container> = row.into();
        let k = core::pedersen::pedersen(selector!("cells"), 7);
        let key = core::pedersen::pedersen(k, selector!("size"));
        let slot = storage_address_from_base(storage_base_address_from_felt252(key));
        let value = storage_read_syscall(0, slot).unwrap_syscall();
        (view.row.count.read(), view.child.count.read(), view.child.entries.read(2),
         state.rows.entry(8).row.count.read(), state.first.count.read(), value)
    }
}
fn main() -> (u64, u64, u32, u64, u64, felt252) { Tables::run() }
"""


def execute_storage_nodes(syntax: Path, hs: Path, oracle: Path, tmp: Path) -> None:
    """Also read via the independently derived raw slot so a consistent wrong hash fails."""
    src = tmp / "nodes.cairo"
    src.write_text(NESTED_STORAGE, encoding="utf-8")
    sierra = compile_program(hs, oracle, src, tmp)
    result = json.loads(checked(oracle, "run", sierra))
    require(result["status"] == "success" and list(map(int, result["values"])) == [29, 11, 73, 0, 51, 29],
            f"incorrect nested storage path {result}")
    for old, new in (
        ("struct Row", "#[derive(starknet::Store)] struct Row"),
        ("struct Row", "#[starknet::storage_node] struct Row"),
        ("#[flat]", '#[flat] #[rename("extra")]'),
        ("#[flat]", "#[flat(1)]"),
        ('#[rename("size")]', "#[rename(count)]"),
    ):
        src.write_text(NESTED_STORAGE.replace(old, new), encoding="utf-8")
        run(syntax, "--starknet", src, "E2200")


DIRECT_STORAGE = """use starknet::{Store, SyscallResultTrait};
use starknet::storage_access::storage_base_address_from_felt252;

#[derive(Copy, Drop, starknet::Store)]
struct Point { flag: bool, value: u256 }

fn check() -> felt252 {
    let base = storage_base_address_from_felt252(67);
    match Store::<felt252>::read(0, base) {
        Result::Ok(value) => value,
        Result::Err(data) => *data.at(0),
    }
}
fn main() -> (felt252, u8, bool, u256, felt252, u8, u64, felt252) {
    let base = storage_base_address_from_felt252(67);
    Store::write(0, base, 41_felt252).unwrap_syscall();
    let first: felt252 = Store::read(0, base).expect('read');
    let p = Point { flag: true, value: u256 { low: 7, high: 3 } };
    Store::write_at_offset(0, base, 1, p).unwrap_syscall();
    let q = Store::<Point>::read_at_offset(0, base, 1).unwrap_syscall();
    let cell: felt252 = Store::read_at_offset(0, base, 3).unwrap_syscall();
    Store::write_at_offset(0, base, 5, Some(73_u64)).unwrap_syscall();
    let w: Option<u64> = Store::read_at_offset(0, base, 5).unwrap_syscall();
    (first, Store::<Point>::size(), q.flag, q.value, cell,
     Store::<Option<u64>>::size(), w.unwrap(), check())
}
"""


def execute_direct_store(hs: Path, oracle: Path, tmp: Path) -> None:
    """Direct Store returns errors to its caller. The accessor API unwraps them."""
    src = tmp / "direct.cairo"
    src.write_text(DIRECT_STORAGE, encoding="utf-8")
    for flags in ((), ("--no-gas",)):
        sierra = compile_program(hs, oracle, src, tmp, flags)
        entry = ("--entry", "::check") if flags else ()
        result = json.loads(checked(oracle, "run", sierra, *entry, *flags))
        expected = ([int.from_bytes(b"Syscall out of gas", "big")] if flags
                    else [41, 3, 1, 7, 3, 3, 2, 73, 41])
        require(result["status"] == "success" and list(map(int, result["values"])) == expected,
                f"incorrect direct Store result {result}")
    for old, new, diagnostic in (
        ("Store::read(0, base)", "Store::read(0)", "E2030"),
        ("Store::read(0, base)", "Store::read(domain: 0, base: base)", "E2124"),
        ("Store::<Point>::size()", "Store::<Point, u8>::size()", "E2163"),
    ):
        src.write_text(DIRECT_STORAGE.replace(old, new), encoding="utf-8")
        sierra.unlink(missing_ok=True)
        p = subprocess.run([hs, "compile-cairo", src, "-o", sierra, *TARGET], capture_output=True, text=True, timeout=120)
        require(p.returncode > 0 and diagnostic in p.stderr and not sierra.exists(),
                f"expected Store rejection {diagnostic}: {p.stderr.strip()}")


BYTE_STORAGE = """use starknet::{Store, SyscallResultTrait};
use starknet::storage_access::{storage_base_address_from_felt252, storage_address_from_base};
use starknet::syscalls::{storage_write_syscall, storage_read_syscall};

fn inspect() -> (felt252, felt252, felt252) {
    let base = storage_base_address_from_felt252(88);
    let slot = storage_address_from_base(base);
    let (ptr, _, _) = core::poseidon::hades_permutation(slot.into(), 0, 'ByteArray');
    let data = storage_address_from_base(storage_base_address_from_felt252(ptr));
    storage_write_syscall(0, slot, 0x100000000).unwrap_syscall();
    let bad_len = Store::<ByteArray>::read(0, base).unwrap_err();
    storage_write_syscall(0, slot, 31).unwrap_syscall();
    storage_write_syscall(0, data, 0x100000000000000000000000000000000000000000000000000000000000000).unwrap_syscall();
    let bad_word = Store::<ByteArray>::read(0, base).unwrap_err();
    storage_write_syscall(0, slot, 1).unwrap_syscall();
    storage_write_syscall(0, data, 256).unwrap_syscall();
    let bad_tail = Store::<ByteArray>::read(0, base).unwrap_err();
    (*bad_len.at(0), *bad_word.at(0), *bad_tail.at(0))
}

fn main() -> (u8, bool, u32, felt252, u8, u8, u32) {
    let base = storage_base_address_from_felt252(33);
    let value: ByteArray = "0123456789abcdefghijklmnopqrstuvwxyz";
    Store::write(0, base, value).unwrap_syscall();
    let got: ByteArray = Store::read(0, base).unwrap_syscall();
    let size = storage_read_syscall(0, storage_address_from_base(base)).unwrap_syscall();
    let expected: ByteArray = "0123456789abcdefghijklmnopqrstuvwxyz";
    Store::<ByteArray>::write_at_offset(0, base, 0, "").unwrap_syscall();
    let empty = Store::<ByteArray>::read_at_offset(0, base, 0).unwrap_syscall();
    (Store::<ByteArray>::size(), got == expected, got.len(), size, got[30], got[31], empty.len())
}

fn across() -> (u32, u8, u8, felt252) {
    let base = storage_base_address_from_felt252(42);
    let value: ByteArray = "PAYLOAD";
    Store::write(0, base, value).unwrap_syscall();
    let got: ByteArray = Store::read(0, base).unwrap_syscall();
    let (ptr, _, _) = core::poseidon::hades_permutation(42, 1, 'ByteArray');
    let data = storage_address_from_base(storage_base_address_from_felt252(ptr));
    (got.len(), got[7935], got[7936], storage_read_syscall(0, data).unwrap_syscall())
}
"""


def execute_byte_storage(hs: Path, oracle: Path, tmp: Path) -> None:
    """Check a full 256-word page followed by a partial word in a different page."""
    src = tmp / "byte_storage.cairo"
    src.write_text(BYTE_STORAGE.replace("PAYLOAD", "b" * (31 * 256 - 1) + "YZ"), encoding="utf-8")
    sierra = compile_program(hs, oracle, src, tmp)
    errors = [b"Invalid ByteArray length", b"Invalid value", b"Invalid pending word"]
    for entry, expected in (
        ("main", [1, 1, 36, 36, ord("u"), ord("v"), 0]),
        ("across", [7937, ord("Y"), ord("Z"), ord("Z")]),
        ("inspect", [int.from_bytes(e, "big") for e in errors]),
    ):
        result = json.loads(checked(oracle, "run", sierra, "--entry", "::" + entry))
        require(result["status"] == "success" and list(map(int, result["values"])) == expected,
                f"ByteArray storage {entry} returned {result}")


def execute_storage(hs: Path, oracle: Path, tmp: Path) -> None:
    """Run the source-level helper in the pinned VM, including actual storage effects."""
    project = tmp / "storage"
    project.mkdir()
    (project / "cairo_project.toml").write_text(
        '[crate_roots]\nprobe = "."\n[config.global]\nedition = "2024_07"\n', encoding="utf-8")
    src = project / "lib.cairo"
    src.write_text(STORAGE, encoding="utf-8")
    for flags in ((), ("--no-gas",)):
        sierra = compile_program(hs, oracle, project, tmp, flags)
        result = json.loads(checked(oracle, "run", sierra, *flags))
        if flags:
            # --no-gas gives the syscall handler a zero budget. Propagate
            # its actual error array, including the felt reason.
            status, output = "panic", [int.from_bytes(b"Syscall out of gas", "big")]
        else:
            prime = 2**251 + 17 * 2**192 + 1
            status, output = "success", [42, prime - 17, 1, 10, 1, 600, 0, 9, 11]
            info = json.loads(checked(oracle, "run", sierra, "--entry", "::environment"))
            require(info["status"] == "success" and list(map(int, info["values"])) == [0] * 6,
                    "unexpected execution-info fields")
        require(result["status"] == status and list(map(int, result["values"])) == output,
                f"unexpected VM result on storage fixture: {result}")
    for source, message in (
        (STORAGE.replace("pub count: u32", "count: u32"), "private struct member"),
        (STORAGE.replace("ref self: ContractState", "self: @ContractState").replace("write(ref state", "write(@state"),
         "E0002"),
        (STORAGE.replace("StorageMapReadAccess, StoragePathEntry", "StoragePathEntry"), "E0002"),
        (STORAGE.replace("self.wide.read()", "self.wide.read(1)"), "E2030"),
    ):
        src.write_text(source, encoding="utf-8")
        sierra.unlink(missing_ok=True)
        p = subprocess.run([hs, "compile-cairo", project, "-o", sierra, *TARGET], capture_output=True, text=True, timeout=120)
        require(p.returncode > 0 and message in p.stderr and not sierra.exists(),
                f"expected storage rejection {message}: {p.stderr.strip()}")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("syntax", type=Path)
    parser.add_argument("--project", type=Path)
    parser.add_argument("--compile-project", action="store_true",
                        help="compile all native project roots, inspect wrappers and cross-check CASM")
    parser.add_argument("--contracts", type=Path, help="Scarb profile directory containing artifact manifests")
    parser.add_argument("--hs", type=Path, help="hc-hs for storage execution checks")
    parser.add_argument("--oracle", type=Path, help="hc-oracle for CASM and VM checks")
    args = parser.parse_args()
    if args.contracts and not args.project:
        parser.error("--contracts requires --project")
    if bool(args.oracle) != bool(args.hs):
        parser.error("use --hs and --oracle together")
    if args.compile_project and not (args.project and args.hs):
        parser.error("--compile-project requires --project, --hs and --oracle")
    metadata = os.environ.pop("HC_SCARB_METADATA", None)
    with tempfile.TemporaryDirectory(prefix="hc-starknet-") as d:
        passed, rejected = pinned(args.syntax, Path(d))
        extra = package(args.syntax, Path(d))
        if args.hs:
            execute_wrappers(args.hs, args.oracle, Path(d))
            execute_dispatch(args.hs, args.oracle, Path(d))
            execute_events(args.syntax, args.hs, args.oracle, Path(d))
            execute_embedded(args.syntax, args.hs, args.oracle, Path(d))
            execute_component_dependency(args.syntax, args.hs, args.oracle, Path(d))
            execute_hash(args.hs, args.oracle, Path(d))
            execute_packing(args.hs, args.oracle, Path(d))
            execute_storage_nodes(args.syntax, args.hs, args.oracle, Path(d))
            execute_direct_store(args.hs, args.oracle, Path(d))
            execute_byte_storage(args.hs, args.oracle, Path(d))
            execute_storage(args.hs, args.oracle, Path(d))
            print("Native wrappers, component calls, events and storage passed CASM and VM checks, "
                  "including zero-budget syscall errors and invalid accesses")
    print(f"Cairo {UPSTREAM_VERSION} Starknet source expansion: {passed} plugin fixtures, "
          f"{rejected} plugin diagnostics, 1 Scarb package and {extra} malformed variants passed")
    if args.project:
        if metadata is not None:
            os.environ["HC_SCARB_METADATA"] = metadata
        report = inventory(args.syntax, args.project)
        units = report["contracts"]
        counts = [sum(len(unit[k]) for unit in units) for k in ("bindings", "storage", "events", "entries")]
        print(f"Source inventory: {len(units)} contracts, {len(report['components'])} components, "
              f"{len(report['interfaces'])} interfaces, {counts[0]} bindings, "
              f"{counts[1]} storage fields, {counts[2]} event variants, {counts[3]} entry points")
        if args.contracts:
            compare(report, args.contracts)
            print(f"{len(units)} Scarb classes match entry point selectors, ABI names, argument order and mutability, "
                  "event variants and component payloads")
        if args.compile_project:
            with tempfile.TemporaryDirectory(prefix="hc-starknet-project-") as d:
                compile_project(args.hs, args.oracle, args.project, report, Path(d))


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, KeyError, TypeError, subprocess.TimeoutExpired) as exc:
        sys.exit(f"error: {exc}")
