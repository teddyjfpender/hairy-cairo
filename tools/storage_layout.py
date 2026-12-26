"""Bind direct Starknet storage and selected map cells to one fresh Scarb build.

Scarb supplies the concrete types and storage trait expansion. The trusted Cairo oracle
resolves the default field selectors and map paths. Optional stock VM observations
check the numeric keys and values on specific calls. See docs/reference/storage-layout.md.
"""
from __future__ import annotations

import argparse
from collections import defaultdict
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
import tomllib

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
from _common import UPSTREAM_VERSION, sha256_file  # noqa: E402
from fetch_scarb import install  # noqa: E402
from storage_observations import TYPES, compare, decimal, prepare, require  # noqa: E402

MAPS = {
    "Map<ContractAddress,u256>": (["ContractAddress"], "u256"),
    "Map<(ContractAddress,ContractAddress),u256>": (["ContractAddress", "ContractAddress"], "u256"),
    "Map<u32,felt252>": (["u32"], "felt252"),
    "Map<felt252,bool>": (["felt252"], "bool"),
    "Map<felt252,u32>": (["felt252"], "u32"),
}
IDENT = r"[a-zA-Z_][a-zA-Z0-9_]{0,134}"


def digest(data):
    return sha256(data).hexdigest()


def encode(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False).encode()


def decode(data):
    def unique(items):
        result = dict(items)
        require(len(result) == len(items), "duplicate JSON key")
        return result

    def reject(value):
        raise ValueError(f"expected exact integers, got {value}")

    return json.loads(data, object_pairs_hook=unique, parse_float=reject, parse_constant=reject)


def run(work, binary, *args, with_cache=False):
    env = {k: v for k, v in os.environ.items() if not k.startswith(("SCARB", "CAIRO_", "HC_"))}
    if with_cache and "SCARB_CACHE" in os.environ:
        env["SCARB_CACHE"] = str(Path(os.environ["SCARB_CACHE"]).resolve())
    result = subprocess.run([binary, *args], cwd=work, capture_output=True, env=env, timeout=90)
    if result.returncode:
        reason = (result.stderr or result.stdout).decode(errors="replace").strip()
        raise ValueError(f"{binary.name} {args[0]} failed: {reason[:500]}")
    return result.stdout


def snapshot(manifest):
    require(manifest.name == "Scarb.toml", "expected Scarb.toml")
    root = manifest.parent
    source = root / "src"
    require(not source.is_symlink() and set(source.iterdir()) == {source / "lib.cairo"},
            "expected only src/lib.cairo")
    files = {}
    for name in ("Scarb.toml", "src/lib.cairo", "Scarb.lock"):
        path = root / name
        if name == "Scarb.lock" and not os.path.lexists(path):
            continue
        require(not path.is_symlink() and path.is_file(), f"expected a regular {name}")
        files[name] = path.read_bytes()
    return files


def package(files):
    """No workspace, scripts, plug-ins, dependency resolution or target overrides."""
    config = tomllib.loads(files["Scarb.toml"].decode())
    info = config.get("package", {})
    require(set(config) == {"package", "dependencies", "target"}
            and set(info) == {"name", "version", "edition"}
            and re.fullmatch(IDENT, info["name"]) and info["edition"] == "2024_07"
            and config["dependencies"] == {"starknet": UPSTREAM_VERSION}
            and encode(config["target"]) == encode({"starknet-contract": [{"casm": True}]}),
            f"expected a single 2024_07 Starknet {UPSTREAM_VERSION} package with casm = true")
    return info


def syntax(work, oracle, source):
    """Recover tokens without comments or whitespace using hc-meta/syntax/v1."""
    paths, tree = work / "list.json", work / "syntax.json"
    paths.write_bytes(encode([str(source)]))
    run(work, oracle, "syntax", paths, "-o", tree)
    syntax_file = decode(tree.read_bytes())
    node_file, = syntax_file["files"]
    require(syntax_file["format"] == "hc-meta/syntax/v1" and node_file["broken"] is False,
            f"expected a valid syntax tree for {source.name}")
    raw, nodes = source.read_bytes(), iter(node_file["nodes"])
    spans = defaultdict(list)

    def visit():
        row = next(nodes, None)
        require(row is not None, "missing syntax node")
        index, start, end, count = row
        text = "".join(visit() for _ in range(count)) if count else raw[start:end].decode()
        spans[syntax_file["kinds"][index]].append(text)
        return text

    visit()
    require(next(nodes, None) is None, "extra syntax nodes")
    return spans


def declarations(source):
    modules = source["ItemModule"]
    require(len(modules) == 1 and source["SyntaxFile"] == modules,
            "expected a single contract module")
    module = re.match(r"#\[starknet::contract\]mod(" + IDENT + r")\{", modules[0])
    allowed = {"ItemModule", "ItemUse", "ItemStruct"}
    require(module and all(k in allowed for k in source if k.startswith("Item"))
            and not any("Macro" in k or k == "TerminalAs" for k in source)
            and all(u.startswith("usestarknet::") and "*" not in u for u in source["ItemUse"]),
            "unsupported declarations, macros, aliases or imports")
    fields = {}
    for text in source["Member"]:
        name, _, typ = text.partition(":")
        require(re.fullmatch(IDENT, name) and not name.startswith("__") and name not in fields,
                f"invalid, reserved or repeated field {name}")
        require(typ in TYPES or typ in MAPS, f"unsupported storage type for {name}: {typ}")
        fields[name] = typ
    require(0 < len(fields) <= 64, "expected 1 to 64 storage fields")
    storage = "#[storage]structStorage{" + ",".join(source["Member"]) + "}"
    require([s.replace(",}", "}") for s in source["ItemStruct"]] == [storage],
            "expected direct default storage without attributes or custom packing")
    return module[1], fields


def expansion(generated, fields):
    """Check both generated storage types and the selector used for every member."""
    def trim(text):
        return re.sub(r",([}>])", r"\1", text)

    for suffix in ("", "Mut"):
        base = "StorageStorageBase" + suffix
        members, names, selectors = [], [], []
        for name, typ in fields.items():
            typ = f"starknet::storage::Mutable<{typ}>" if suffix else typ
            members.append(name + ":starknet::storage::StorageBase<" + typ + ">")
            names.append(f"{name}:__{name}_value__")
            selectors.append(f'let__{name}_value__=starknet::storage::StorageBase{{'
                             f'__base_address__:selector!("{name}"),}};')
        decl = "#[derive(Drop,Copy)]#[doc(hidden)]struct" + base + "{" + ",".join(members) + "}"
        require([trim(t) for t in generated["ItemStruct"]].count(decl) == 1,
                f"different generated {base} types")
        header = f"#[doc(hidden)]implStorageStorage{suffix}Implofstarknet::storage::StorageTrait{suffix}<Storage>"
        body = "->" + base + "{" + "".join(selectors) + base + "{" + ",".join(names) + "}}}"
        impls = [x for x in generated["ItemImpl"] if x.startswith(header)]
        require(len(impls) == 1 and trim(impls[0]).endswith(trim(body)),
                f"different generated {base} selectors")


def layout(work, oracle, module, fields, bindings):
    records, slots, occupied = [], {}, set()

    def derive(name, *keys, key_type="ContractAddress"):
        options = [] if key_type == "ContractAddress" else ["--key-type", key_type]
        value = run(work, oracle, "storage-base", name, *options, *keys).decode().strip()
        return int(decimal(value, 2**251 - 256 if keys else 2**250))

    def add(path, typ, base, keys):
        limbs = ["low", "high"] if typ == "u256" else ["value"]
        cells = [{"key": str(base + i), "limb": limb} for i, limb in enumerate(limbs)]
        require(path not in slots and all(cell["key"] not in occupied for cell in cells),
                f"duplicate or overlapping storage path {path}")
        occupied.update(cell["key"] for cell in cells)
        slots[path] = dict(value_type=typ, map_keys=keys, cells=cells)

    for name, typ in fields.items():
        selector = derive(name)
        key_types, value_type = MAPS.get(typ, ([], typ))
        records.append(dict(name=name, path=f"{module}.Storage.{name}", type=typ,
                            base_key=str(selector), key_types=key_types,
                            width=2 if value_type == "u256" else 1))
        if typ not in MAPS:
            add(name, typ, selector, [])
    for path in sorted(bindings):
        name, *keys = path.split(":")
        require(fields.get(name) in MAPS, f"invalid map path {path}")
        key_types, value_type = MAPS[fields[name]]
        require(len(keys) == len(key_types), f"invalid map path {path}")
        keys = [decimal(key, TYPES[typ]) for key, typ in zip(keys, key_types, strict=True)]
        add(path, value_type, derive(name, *keys, key_type=key_types[0]), keys)
    return records, slots


def observe(args, work, cls, casm, slots):
    calls = args.calls.read_bytes()
    commands, traces = prepare(decode(calls), slots)
    (work / "calls.json").write_bytes(encode(commands))
    run(work, args.oracle, "class-inputs", cls, "-o", "decoded")
    report = decode(run(work, args.runner, "contract", "decoded/input.sierra.json",
                        "--class", cls, "--stock", casm, "--entry-costs", "decoded/input.entries.json",
                        "--scenario", "calls.json"))
    names = {call["name"] for call in commands["calls"]}
    selectors = {name: run(work, args.oracle, "storage-base", name).decode().strip() for name in names}
    checked = compare(report, commands, traces, selectors)
    require(args.calls.read_bytes() == calls, "calls changed")
    return dict(input_sha256=digest(calls), calls=checked)


def export(args, work):
    start = snapshot(args.manifest)
    info = package(start)
    scarb = install(UPSTREAM_VERSION, verify_only=True)
    binaries = dict(scarb=scarb, oracle=args.oracle)
    if args.calls:
        binaries["runner"] = args.runner
    hashes = {name: sha256_file(path) for name, path in binaries.items()}
    root = work / "package"
    (root / "src").mkdir(parents=True)
    for name, data in start.items():
        (root / name).write_bytes(data)
    module, fields = declarations(syntax(work, args.oracle, root / "src/lib.cairo"))
    run(root, scarb, "--offline", "build")
    expanded = work / "expanded.cairo"
    expanded.write_bytes(run(root, scarb, "--offline", "expand", "--target-kind",
                             "starknet-contract", "-e", "stdout"))
    expansion(syntax(work, args.oracle, expanded), fields)
    declarations_out, slots = layout(work, args.oracle, module, fields, args.key)

    target = root / "target/dev"
    name = info["name"] + "_" + module
    cls = target / (name + ".contract_class.json")
    casm = target / (name + ".compiled_contract_class.json")
    require(list(target.glob("*.contract_class.json")) == [cls]
            and list(target.glob("*.compiled_contract_class.json")) == [casm], "expected one class pair")
    sierra, compiled = cls.read_bytes(), casm.read_bytes()
    identity = run(work, args.oracle, "class-hash", cls).decode().strip()
    require(re.fullmatch(r"0x[0-9a-f]{64}", identity), "class without a known Sierra hash")
    run(work, args.oracle, "class-casm", cls, "-o", "stock.json")
    require(encode(decode(compiled)) == encode(decode((work / "stock.json").read_bytes())),
            "compiler class output differs from the oracle")
    observations = observe(args, work, cls, casm, slots) if args.calls else None

    require(start == snapshot(args.manifest) and all((root / name).read_bytes() == data
            for name, data in start.items()), "source or lockfile changed")
    if args.cls:
        require(args.cls.read_bytes() == sierra and args.casm.read_bytes() == compiled,
                "provided class pair differs from the fresh build")
    require(sierra == cls.read_bytes() and compiled == casm.read_bytes(), "fresh class changed")
    require(all(sha256_file(path) == hashes[name] for name, path in binaries.items()), "tool changed")
    files = {name: digest(data) for name, data in snapshot(root / "Scarb.toml").items()}
    return dict(format="hc-storage-layout/v1", production=False,
                package=dict(**info, contract=module, source_sha256=digest(encode(files)), files=files),
                toolchain=dict(cairo=UPSTREAM_VERSION, scarb=UPSTREAM_VERSION, sha256=hashes),
                identity=dict(class_hash=identity, sierra_class_sha256=digest(sierra),
                              compiled_class_sha256=digest(compiled)),
                fields=declarations_out, slots=slots, observations=observations,
                scope=dict(compiler="Scarb expansion and pinned oracle selectors and map derivation",
                           checked="Fresh class pair, both storage expansions and oracle CASM equality",
                           runtime="Complete ordered storage for listed calls" if observations else "No VM run",
                           unknown=["unobserved accesses", "custom Store or Hash", "source semantics",
                                    "caller authorization", "deployment"]))


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("manifest", type=Path)
    parser.add_argument("--oracle", type=Path, default=ROOT / "rs/target/release/hc-oracle")
    parser.add_argument("--runner", type=Path, default=ROOT / "build/runners/release/o2-run")
    parser.add_argument("--profile", choices=["oz-multisig"], help="pinned OpenZeppelin 4.0.1 registry and calls")
    parser.add_argument("--class", dest="cls", type=Path, help="require the same bytes as this Sierra class")
    parser.add_argument("--casm", type=Path, help="require the same bytes as this compiled class")
    parser.add_argument("--key", action="append", default=[], help="resolve MAP:KEY or MAP:OWNER:SPENDER")
    parser.add_argument("--calls", type=Path, help="compare expected storage effects to a fresh stock run")
    parser.add_argument("--check", type=Path, help="require the entire fresh record to match a previous export")
    args = parser.parse_args()
    args.oracle, args.runner = args.oracle.resolve(), args.runner.resolve()
    require(bool(args.cls) == bool(args.casm), "supply --class and --casm together")
    exporter = export
    if args.profile == "oz-multisig":
        require(not args.key and not args.calls, "oz-multisig has fixed keys and calls")
        from oz_multisig import export_registry
        exporter = export_registry
    with TemporaryDirectory() as folder:
        record = encode(exporter(args, Path(folder).resolve()))
    if args.check:
        require(record == encode(decode(args.check.read_bytes())), "layout record differs from this build")
    print(record.decode())


if __name__ == "__main__":
    try:
        main()
    except (ValueError, TypeError, KeyError, IndexError, OSError, RecursionError, subprocess.SubprocessError) as error:
        sys.exit("[OBL-STORAGE-LAYOUT] " + " ".join(str(error).splitlines()))
