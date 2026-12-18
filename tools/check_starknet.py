"""Compare native Starknet source expansion with the pinned plugin and Scarb classes.

Usage:
  python3 -I tools/check_starknet.py PATH_TO_HC_SYNTAX
  python3 -I tools/check_starknet.py PATH_TO_HC_SYNTAX --project PATH --contracts TARGET/dev

The optional comparison checks selectors, ABI names, mutability, and event
bindings. It does not compile contract bodies or compare Sierra or CASM.
Only the caller's source project and existing class artifacts are read.
"""
from __future__ import annotations

import argparse
from collections import Counter
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import UPSTREAM_VERSION, upstream_crate  # noqa: E402


def require(ok: bool, message: str) -> None:
    if not ok:
        raise ValueError(message)


def run(binary: Path, mode: str, path: Path, error: str | None = None) -> str:
    p = subprocess.run([binary, mode, path], capture_output=True, text=True, timeout=120)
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
    expected = Counter(("external" if m["type"] == "function" else m["type"],
                        m["name"], m.get("state_mutability") == "view") for m in methods)
    actual = Counter((e["kind"], e["name"], e["view"]) for e in entries)
    require(actual == expected, f"{name}: ABI entry point name, kind or mutability differs")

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
    root = upstream_crate("cairo-lang-starknet") / "src" / "plugin" / "plugin_test_data" / "contracts"
    passed = rejected = 0
    for filename in ("with_component", "with_component_diagnostics"):
        raw = (root / filename).read_text(encoding="utf-8")
        for i, section in enumerate(re.split(r"^//! > =+\s*$", raw, flags=re.M)):
            parts = dict(re.findall(r"^//! > (\w+)\n(.*?)(?=^//! > |\Z)", section, re.M | re.S))
            if "cairo_code" not in parts:
                continue
            path = tmp / f"{filename}_{i}.cairo"
            path.write_text(parts["cairo_code"], encoding="utf-8")
            if re.search(r"^error\[", parts["expected_diagnostics"], re.M):
                run(binary, "--starknet", path, "E2200")
                rejected += 1
                continue
            data = inventory(binary, path)
            expected = re.findall(r"\bimpl (HasComponentImpl_\w+)\b", parts["generated_cairo_code"])
            actual = [link["impl"] for unit in data["contracts"] for link in unit["bindings"]]
            require(expected and expected == actual, f"{path}: generated component implementations differ")
            check_expansion(binary, path, expected + ["struct ContractState", "struct ComponentState",
                                                      "trait HasComponent", "fn get_component_mut", "fn emit"])
            passed += 1
    require((passed, rejected) == (3, 10), f"unexpected pinned fixture counts {passed}/{rejected}")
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
    ]
    for old, new, error in changes:
        lib.write_text(APP.replace(old, new), encoding="utf-8")
        run(binary, "--starknet", project, error)
    return len(changes)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("syntax", type=Path)
    parser.add_argument("--project", type=Path)
    parser.add_argument("--contracts", type=Path, help="Scarb profile directory containing artifact manifests")
    args = parser.parse_args()
    if args.contracts and not args.project:
        parser.error("--contracts requires --project")
    with tempfile.TemporaryDirectory(prefix="hc-starknet-") as d:
        passed, rejected = pinned(args.syntax, Path(d))
        extra = package(args.syntax, Path(d))
    print(f"Cairo {UPSTREAM_VERSION} Starknet source expansion: {passed} plugin fixtures, "
          f"{rejected} plugin diagnostics, 1 Scarb package and {extra} malformed variants passed")
    if args.project:
        report = inventory(args.syntax, args.project)
        units = report["contracts"]
        counts = [sum(len(unit[k]) for unit in units) for k in ("bindings", "storage", "events", "entries")]
        print(f"Source inventory: {len(units)} contracts, {len(report['components'])} components, "
              f"{len(report['interfaces'])} interfaces, {counts[0]} bindings, "
              f"{counts[1]} storage fields, {counts[2]} event variants, {counts[3]} entry points")
        if args.contracts:
            compare(report, args.contracts)
            print(f"{len(units)} Scarb classes match entry point selectors, ABI names and mutability, "
                  "event variants and component payloads")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, KeyError, TypeError, subprocess.TimeoutExpired) as exc:
        sys.exit(f"error: {exc}")
