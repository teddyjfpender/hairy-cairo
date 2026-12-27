"""Check that a file is the pinned OpenZeppelin ERC20 class, or build that class again from its source.

conformance/openzeppelin-erc20/manifest.json names the release, the build settings and the digest of every file that is
made from the class. Without a path the tool checks the committed copy. `--class FILE` checks another file, and `--checkout DIR` builds the class
from a clean checkout of the release. `--controls` also changes the class, the manifest and one build setting, and each
change has to be refused.
"""
from argparse import ArgumentParser
from copy import deepcopy
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
from _common import UPSTREAM_VERSION, sha256_file  # noqa: E402
from oz_multisig import AUDITED, REVISION, SOURCE, stage  # noqa: E402
from storage_layout import decode, install, require, run  # noqa: E402

FOLDER = ROOT / "conformance/openzeppelin-erc20"
CLASS = FOLDER / "class.json"
MANIFEST = FOLDER / "manifest.json"
PACKAGE = "openzeppelin_presets"
CONTRACT = "ERC20Upgradeable"
RELEASE = dict(repository="https://github.com/OpenZeppelin/cairo-contracts", version="4.0.1", revision=REVISION,
               tree_sha256=SOURCE, licence="MIT", module="openzeppelin_presets::erc20::ERC20Upgradeable")
BUILD = dict(scarb=UPSTREAM_VERSION, cairo=UPSTREAM_VERSION, profile="release",
             arguments=["--offline", "--release", "build", "--ignore-cairo-version", "-p", PACKAGE,
                        "--target-kinds", "starknet-contract"],
             changed_setting=dict(key="allowed-libfuncs-list.name", source="experimental", build="audited"),
             changed_tree_sha256=AUDITED)


def names(abi):
    """The names of all functions that the ABI lists."""
    return [f["name"] for item in abi for f in (item, *item.get("items", [])) if f["type"] in ("function", "constructor")]


def describe(oracle, cls, work):
    """Everything that the manifest says about the class, measured from the file."""
    data = decode(cls.read_bytes())
    require(sorted(data) == ["abi", "contract_class_version", "entry_points_by_type", "sierra_program",
                             "sierra_program_debug_info"], "expected a contract class")
    run(work, oracle, "class-casm", cls, "-o", work / "casm.json")
    run(work, oracle, "class-inputs", cls, "-o", work / "decoded")
    sierra, entries = work / "decoded/input.sierra.json", work / "decoded/input.entries.json"
    program = json.loads(sierra.read_bytes())
    known = {int(run(work, oracle, "storage-base", name)): name for name in names(data["abi"])}
    points = []
    for kind, rows in data["entry_points_by_type"].items():
        for row in rows:
            name = known.get(int(row["selector"], 16))
            require(name, f"no function of the ABI has the selector {row['selector']}")
            points.append(dict(kind=kind, name=name, selector=row["selector"], function=row["function_idx"]))
    return dict(
        class_hash=run(work, oracle, "class-hash", cls).decode().strip(),
        class_sha256=sha256_file(cls), sierra_sha256=sha256_file(sierra), entries_sha256=sha256_file(entries),
        casm_sha256=sha256_file(work / "casm.json"),
        counts=dict(statements=len(program["statements"]), types=len(program["type_declarations"]),
                    libfuncs=len(program["libfunc_declarations"]), functions=len(program["funcs"]),
                    class_felts=len(data["sierra_program"]), casm_words=len(json.loads((work / "casm.json").read_bytes())["bytecode"])),
        entry_points=points)


def verify(oracle, cls, pin):
    """Every field of the manifest, compared with the file and with this tool."""
    require(set(pin) == {"format", "about", "release", "build", "class", "same_program"}
            and pin["format"] == "hc-pinned-class/v1", "unexpected manifest")
    require(pin["release"] == RELEASE and pin["build"] == BUILD, "the manifest names another release or another build")
    with TemporaryDirectory() as folder:
        found = describe(oracle, cls, Path(folder))
    require(set(found) == set(pin["class"]), "the manifest has other fields")
    wrong = [key for key in found if found[key] != pin["class"][key]]
    if wrong == ["class_sha256"]:
        for other in pin["same_program"]:
            require(found["class_sha256"] != other["class_sha256"], "this file has the pinned program, but it is the build "
                    f"with {other['setting']}, which adds names for debugging")
    require(not wrong, f"this is not the pinned class: {', '.join(wrong)} differ")


def build(checkout, work, setting=""):
    """Build the class from a copy of the checkout. `setting` is added to the release profile of that copy."""
    package = work / "package"
    stage(checkout / "Scarb.toml", package)
    if setting:
        with (package / "Scarb.toml").open("a") as file:
            file.write(f"\n[profile.release.cairo]\n{setting}\n")
    run(package, install(UPSTREAM_VERSION, verify_only=True), *BUILD["arguments"], with_cache=True)
    return package / "target/release" / f"{PACKAGE}_{CONTRACT}.contract_class.json"


def refused(what, action):
    try:
        action()
    except (ValueError, KeyError) as error:
        print(f"refused, {what}: {str(error)[:150]}")
    else:
        raise ValueError(f"not refused: {what}")


def controls(oracle, cls, pin, work):
    """One changed byte in each part of the class, and one changed field in each part of the manifest."""
    text = cls.read_text()
    changed = work / "changed.json"
    for part, old, new in (("a constant of the program", "0x4f7074696f6e3a3a", "0x4f7074696f6e3a3b"),
                           ("an entry point", '"function_idx":0', '"function_idx":1'),
                           ("the ABI", '"name":"transfer"', '"name":"transfes"'),
                           ("the version", '"contract_class_version":"0.1.0"', '"contract_class_version":"0.1.1"'),
                           ("only the white space at the end", None, None)):
        if old:
            require(old in text, f"the class has no {old}")
        changed.write_text(text.replace(old, new, 1) if old else text + "\n")
        refused(part, lambda: verify(oracle, changed, pin))
    for part in ("release", "build", "class"):
        for key in pin[part]:
            other = deepcopy(pin)
            other[part][key] = "0" if isinstance(pin[part][key], str) else {}
            refused(f"the field {part}.{key}", lambda other=other: verify(oracle, cls, other))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--oracle", type=Path, required=True, help="the release hc-oracle")
    source = parser.add_mutually_exclusive_group()
    source.add_argument("--class", dest="cls", type=Path, help="a contract class file")
    source.add_argument("--checkout", type=Path, help="a clean checkout of the release. Its packages have to be in the Scarb cache")
    parser.add_argument("--controls", action="store_true", help="also check that changed inputs are refused")
    parser.add_argument("--print", action="store_true", help="print what the file is, for a reviewed change of the manifest")
    args = parser.parse_args()
    oracle = args.oracle.resolve()
    with TemporaryDirectory() as folder:
        work = Path(folder)
        cls = build(args.checkout.resolve(), work) if args.checkout else (args.cls or CLASS).resolve()
        if args.print:
            print(json.dumps(describe(oracle, cls, work), indent=1))
            return
        pin = decode(MANIFEST.read_bytes())
        verify(oracle, cls, pin)
        require(cls.read_bytes() == CLASS.read_bytes(), "the committed copy is another file")
        if args.controls:
            controls(oracle, cls, pin, work)
        if args.controls and args.checkout:
            for index, setting in enumerate(('inlining-strategy = "avoid"', "sierra-replace-ids = true")):
                other = build(args.checkout.resolve(), work / str(index), setting)
                refused(f"built with {setting}", lambda other=other: verify(oracle, other, pin))
                if setting == pin["same_program"][0]["setting"]:
                    require(sha256_file(other) == pin["same_program"][0]["class_sha256"], "the other build is not the recorded one")
    print(f"this is the pinned class {pin['class']['class_hash']}" + (", built again from its source" if args.checkout else ""))


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError) as error:
        sys.exit(f"oz_erc20: {error}")
