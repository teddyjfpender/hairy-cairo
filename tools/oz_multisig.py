"""Bind a reviewed signer registry history to one source tree and stock class.

See bench/ecosystem/sources.json (OpenZeppelin/cairo-contracts) and prepare.py
for the release and the sole allowed private build edit.
"""
import os
from pathlib import Path
import re

from registry_history import EVENTS, FIELDS, INFO, INTERFACE, SIGNERS, cells, check_history, history
from storage_layout import UPSTREAM_VERSION, decode, digest, encode, install, layout, require, run, sha256_file, syntax

CONTRACT = "MultisigAccountUpgradeable"
REVISION = "bba6a71b15b2cd9b9a215b145aa49af8a6043a45"
SOURCE = "f8601d74288dc56efd2bb88ba302b2d1a324bc9d54e5c45d06cb2dcf4a157acf"
AUDITED = "bc75da8414381980ec8e8b1afbbc40426819b95731de6a59c9e866feb940dde7"
IDENTITY = dict(class_hash="0x03578e680233ccc25d05c0cd792f19e2deea7f6c319fa7cbd3027f860f8385ca",
                sierra_class_sha256="395ad781d8787e230ffb7c6951d899ad37b89228d7a1043598f39fb08fe6d836",
                compiled_class_sha256="2558bb9f53c84f2f5591517e852021f44b899a9cc4a3727a0c8b612e5436ca44")
SCENARIO = "1b11eeaf479caadc0d7b73e30d044c8f23df73916e1169f6612a1d25058e5992"
STOCK = "69f5b1cca35eb55f3d840a740aa37e7f44e15d9b6d9a38671a49ec5d9b0546b8"


def snapshot(root, expected):
    def fail(error):
        raise error

    require(root.is_dir() and not root.is_symlink(), "expected a regular OpenZeppelin checkout")
    paths = []
    for folder, dirs, files in os.walk(root, onerror=fail):
        base = Path(folder)
        if base == root:
            dirs[:] = [d for d in dirs if d not in (".git", "target")]
            files = [f for f in files if f != ".git"]
        # Keep the manifest's line-oriented digest unambiguous.
        require(not any("\n" in name or "\r" in name or (base / name).is_symlink() for name in dirs + files)
                and all((base / name).is_file() for name in files), "expected a regular OpenZeppelin source tree")
        paths.extend(base / name for name in files)
    contents = {p.relative_to(root).as_posix(): p.read_bytes() for p in sorted(paths)}
    table = "".join(f"{digest(data)}  {name}\n" for name, data in contents.items())
    require(digest(table.encode()) == expected, f"OpenZeppelin tree differs from {REVISION} profile")
    return contents


def stage(manifest, package):
    require(manifest.name == "Scarb.toml", "expected OpenZeppelin root Scarb.toml")
    for name, data in snapshot(manifest.parent, SOURCE).items():
        dest = package / name
        dest.parent.mkdir(parents=True, exist_ok=True)
        if dest.name == "Scarb.toml":
            data = re.sub(rb'(?m)^(\s*allowed-libfuncs-list\.name\s*=\s*)"experimental"', rb'\1"audited"', data)
        dest.write_bytes(data)
    snapshot(package, AUDITED)


def declarations(work, oracle, package):
    """Check the reviewed substorage names and representations in the pinned source."""
    paths = package / "packages"
    contract = syntax(work, oracle, paths / "presets/src/multisig_account.cairo")
    directory = paths / "account/src/multisig_account"
    component = syntax(work, oracle, directory / "multisig_account.cairo")
    packed = syntax(work, oracle, directory / "storage_utils.cairo")
    src5 = syntax(work, oracle, paths / "introspection/src/src5.cairo")
    for name, kind in (("multisig_account", "MultisigAccountComponent"), ("src5", "SRC5Component")):
        require(f"#[substorage(v0)]pub{name}:{kind}::Storage" in contract["Member"],
                f"unexpected substorage for {name}")
    for name, typ in FIELDS.items():
        source = src5 if name == INTERFACE else component
        require(f"pub{name}:{typ}" in source["Member"], f"unexpected storage member {name}")
    require("#[derive(Drop)]pubstructSignersInfo{pubquorum:u32,pubsigners_count:u32,}" in packed["ItemStruct"]
            and "constTWO_POW_32:NonZero<u128>=0x100000000;" in packed["ItemConstant"]
            and any("ofStorePacking<SignersInfo,u128>" in impl
                    and "quorum.into()*TWO_POW_32.into()+signers_count.into()" in impl
                    for impl in packed["ItemImpl"]), "unexpected SignersInfo packing")


def registry(work, oracle):
    paths = [path for path in cells(2, SIGNERS) if path != INFO]
    fields, slots = layout(work, oracle, CONTRACT, {**FIELDS, INFO: "u128"}, paths)
    for field in fields:
        name = field["name"]
        component = "src5" if name == INTERFACE else "multisig_account"
        field["path"] = f"{CONTRACT}.Storage.{component}.{name}"
        if name == INFO:
            field.update(type="SignersInfo", packed_as="u128",
                         packing=dict(signers_count="bits 0..31", quorum="bits 32..63"))
    return fields, slots


def scenario():
    commands = encode(dict(calls=[req for req, _, _ in history()], include_effects=True))
    require(digest(commands) == SCENARIO, "multisig input changed")
    return commands


def selectors(work, oracle):
    names = {req["name"] for req, _, _ in history()} | set(EVENTS)
    return {name: run(work, oracle, "storage-base", name).decode().strip() for name in sorted(names)}


def replay(args, work, cls, casm, slots):
    commands = scenario()
    path = work / "calls.json"
    path.write_bytes(commands)
    run(work, args.oracle, "class-inputs", cls, "-o", "decoded")
    report = decode(run(work, args.runner, "contract", "decoded/input.sierra.json",
                        "--class", cls, "--stock", casm, "--entry-costs", "decoded/input.entries.json",
                        "--scenario", path))
    checked = check_history(report, slots, selectors(work, args.oracle))
    require(path.read_bytes() == commands, "scenario changed")
    require(digest(encode(report)) == STOCK, "multisig stock report changed")
    return dict(input_sha256=SCENARIO, stock_sha256=STOCK, calls=checked)


def check_pair(cls, casm):
    require(sha256_file(cls) == IDENTITY["sierra_class_sha256"]
            and sha256_file(casm) == IDENTITY["compiled_class_sha256"], "unexpected multisig class pair")


def export_registry(args, work):
    if args.cls:
        check_pair(args.cls, args.casm)
    package = work / "package"
    stage(args.manifest, package)
    scarb = install(UPSTREAM_VERSION, verify_only=True)
    binaries = dict(scarb=scarb, oracle=args.oracle, runner=args.runner)
    hashes = {name: sha256_file(path) for name, path in binaries.items()}
    declarations(work, args.oracle, package)
    fields, slots = registry(work, args.oracle)
    run(package, scarb, "--offline", "--release", "build", "-p", "openzeppelin_presets",
        "--target-kinds", "starknet-contract", with_cache=True)
    cls = package / "target/release" / f"openzeppelin_presets_{CONTRACT}.contract_class.json"
    casm = work / "stock.json"
    require(run(work, args.oracle, "class-hash", cls).decode().strip() == IDENTITY["class_hash"],
            "unexpected multisig class hash")
    run(work, args.oracle, "class-casm", cls, "-o", casm)
    check_pair(cls, casm)
    observations = replay(args, work, cls, casm, slots)
    check_pair(cls, casm)
    if args.cls:
        require(args.cls.read_bytes() == cls.read_bytes() and args.casm.read_bytes() == casm.read_bytes(),
                "provided class pair differs from the fresh build")
    snapshot(package, AUDITED)
    snapshot(args.manifest.parent, SOURCE)
    require(all(sha256_file(path) == hashes[name] for name, path in binaries.items()), "tool changed")
    return dict(format="hc-oz-multisig/v1", production=False,
                package=dict(name="openzeppelin_presets", version="4.0.1", contract=CONTRACT, revision=REVISION,
                             source_sha256=SOURCE, audited_tree_sha256=AUDITED),
                toolchain=dict(cairo=UPSTREAM_VERSION, scarb=UPSTREAM_VERSION, sha256=hashes),
                identity=IDENTITY, fields=fields, slots=slots, observations=observations,
                scope=dict(compiler="Release Sierra with audited libfuncs, oracle CASM, reviewed component storage",
                           runtime="Fixed stock history from empty storage with ordered effects and outcomes",
                           unknown=["other keys or calls", "source semantics", "authorization", "deployment"]))
