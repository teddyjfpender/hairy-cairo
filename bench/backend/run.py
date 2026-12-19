"""Measure a full suite of decoded programs or compatible Starknet classes.

The binary checks parity before timing each input. A measurement contains
all pairs in [upstream, hairy-cairo] order, in nanoseconds. This script
requires a full inventory and never silently drops an unsupported program.
"""
from __future__ import annotations

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
from statistics import median
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from _common import LEGACY_VERSION, UPSTREAM_VERSION  # noqa: E402
from release_corpus import CORPUS, HISTORICAL  # noqa: E402

BIN = ROOT / "rs/target/release"
KEYS = ("sierra_sha256", "entry_statements", "field_sha256", "statements", "words", "hint_pcs")


def validate(rows, rounds=None, pins=None, expected=None, target=None):
    if not rows:
        raise ValueError("empty benchmark")
    if target is not None and any(row["cairo"] != target for row in rows):
        raise ValueError("unexpected oracle version")
    cases = {row["name"]: row for row in rows}
    if len(rows) != len(cases):
        raise ValueError("duplicate input name")
    if expected is not None and cases.keys() != expected.keys():
        raise ValueError("incomplete input set")
    if pins is not None and (not isinstance(pins, dict) or pins.get("format") != "hc-backend-pins/v1"
                             or not isinstance(pins.get("programs"), dict)
                             or pins["programs"].keys() != cases.keys()):
        raise ValueError("benchmark inventory differs from pins")
    n = len(rows[0]["pairs_ns"]) if rounds is None else rounds
    if n < 1 or len({r["cairo"] for r in rows}) != 1 or not rows[0]["cairo"]:
        raise ValueError("empty measurement or inconsistent oracle versions")
    for name, item in cases.items():
        if not isinstance(name, str) or not name:
            raise ValueError("missing input name")
        for key in ("words", "statements", "hint_pcs", "entry_statements"):
            if type(item[key]) is not int or item[key] < 0:
                raise ValueError(f"{name} has invalid {key}")
        for key in ("field_sha256", "sierra_sha256"):
            if key == "field_sha256" and item[key] is None:
                continue
            if not isinstance(item[key], str) or not re.fullmatch("[0-9a-f]{64}", item[key]):
                raise ValueError(f"{name} has invalid {key}")
        pairs = item["pairs_ns"]
        if len(pairs) != n or any(len(p) != 2 or any(type(x) is not int or x <= 0 for x in p) for p in pairs):
            raise ValueError(f"{name} has missing, invalid or unpaired timings")
        if expected and expected[name] is not None and expected[name] != item["sierra_sha256"]:
            raise ValueError(f"{name} Sierra differs from selected input")
        if pins is not None and (pins["oracle"] != item["cairo"] or
                                 pins["programs"][name] != {key: item[key] for key in KEYS}):
            raise ValueError(f"{name} differs from pinned reference")
    return n


def stats(pairs):
    stock, local = (median(side) / 1e6 for side in zip(*pairs, strict=True))
    return stock, local, local / stock, sum(a > b for a, b in pairs)


def summarize(rows, verbose=False):
    n = validate(rows)
    aggregate = [[sum(row["pairs_ns"][i][side] for row in rows) for side in range(2)] for i in range(n)]
    upstream, local, ratio, rounds = stats(aggregate)
    results = {r["name"]: stats(r["pairs_ns"]) for r in rows}
    wins = sum(row[3] for row in results.values())
    faster = sum(row[2] < 1 for row in results.values())
    print(f"Metered Sierra to CASM against Cairo {rows[0]['cairo']} (median of per-round totals)")
    print(f"{len(rows)} inputs, {sum(r['statements'] for r in rows)} statements, "
          f"{sum(r['words'] for r in rows)} words and {sum(r['hint_pcs'] for r in rows)} hint locations")
    print(f"Stock {upstream:.3f} ms, hairy-cairo {local:.3f} ms, ratio {ratio:.4f}, "
          f"{(1-ratio):.2%} time reduction")
    print(f"Lower median on {faster}/{len(results)} inputs, faster in {wins}/{len(results)*n} pairs "
          f"and {rounds}/{n} aggregate rounds")
    if verbose or faster != len(results):
        print("Program  stock_ms  hc_ms  hc/stock  faster_pairs")
        for name, (base, trial, rate, won) in results.items():
            if verbose or rate >= 1:
                print(f"{name}  {base:.4f}  {trial:.4f}  {rate:.4f}  {won}/{n}")


def upstream_fixtures(version):
    """Use the exact crates.io artifact already selected by the lock file."""
    workspace = ROOT / "rs" if version == UPSTREAM_VERSION else ROOT / "rs/oracle-219"
    data = subprocess.check_output(["cargo", "metadata", "--locked", "--offline",
                                    "--format-version", "1"], cwd=workspace)
    [manifest] = [p["manifest_path"] for p in json.loads(data)["packages"]
                  if p["name"] == "cairo-lang-starknet" and p["version"] == version]
    return Path(manifest).parent / "test_data"


def fixtures(root, oracle):
    """All matching-version pairs, omitting unpaired inputs and legacy outputs."""
    for compiled in sorted(root.glob("*.compiled_contract_class.json")):
        if json.loads(compiled.read_bytes())["compiler_version"] != oracle:
            continue
        stem = compiled.name.removesuffix(".compiled_contract_class.json")
        source = root / (stem + ".contract_class.json")
        if source.is_file():
            yield source


def measure(args, tmp):
    command = [args.binary, "--rounds", str(args.rounds)]
    inputs = {}
    if args.classes:
        command.append("--starknet")
        if args.export_dir:
            command.extend(["--export", args.export_dir])
        files = (fixtures(args.classes, args.pins["oracle"]) if args.upstream_fixtures
                 else sorted(args.classes.glob("*.contract_class.json")))
        for file in files:
            inputs[file.name.removesuffix(".contract_class.json")] = file
    elif args.workloads:
        for source in sorted(args.workloads.glob("*/program.cairo")):
            name = source.parent.name
            file = tmp / f"{name}.sierra.json"
            subprocess.run([args.oracle, "compile", source, "-o", file], check=True)
            inputs[name] = file
    else:
        home = args.corpus or (CORPUS if args.target_cairo == UPSTREAM_VERSION else HISTORICAL)
        for file in sorted(home.glob("*/program.sierra.json")):
            inputs[file.parent.name] = file
    if not inputs:
        raise ValueError("no suitable inputs")
    expected = {key: None if args.classes else sha256(path.read_bytes()).hexdigest()
                for key, path in inputs.items()}
    data = subprocess.run([*command, *inputs.values()], check=True, stdout=subprocess.PIPE).stdout
    rows = [json.loads(line) for line in data.splitlines()]
    validate(rows, args.rounds, args.pins, expected, args.target_cairo)
    if args.out:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        with args.out.open("xb") as output:
            output.write(data)
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--corpus", type=Path, help="root of */program.sierra.json programs (defaults to the selected release corpus)")
    group.add_argument("--workloads", type=Path, help="root of */program.cairo workloads to compile before timing")
    group.add_argument("--classes", type=Path, help="Scarb output containing Sierra classes and compiled artifacts")
    group.add_argument("--upstream-fixtures", action="store_true", help="pinned Starknet class pairs from Cargo")
    group.add_argument("--read", type=Path, help="recompute statistics from a previous JSONL run")
    parser.add_argument("--pins", type=Path, help="require the full pinned inventory and matching artifact digests")
    parser.add_argument("--target-cairo", choices=[UPSTREAM_VERSION, LEGACY_VERSION],
                        help="select compiler, corpus and built-in class pins")
    parser.add_argument("--binary", type=Path)
    parser.add_argument("--oracle", type=Path)
    parser.add_argument("--rounds", type=int, help="pairs per case (default 20 for live runs)")
    parser.add_argument("--export-dir", type=Path, help="new directory for Sierra, entry maps and class references")
    parser.add_argument("--out", type=Path, help="new file for paired timings and digests")
    parser.add_argument("--verbose", action="store_true")
    args = parser.parse_args()
    if args.rounds is not None and not 1 <= args.rounds <= 10000:
        parser.error("--rounds must be between 1 and 10000")
    if not args.read:
        args.rounds = args.rounds or 20
        args.target_cairo = args.target_cairo or UPSTREAM_VERSION
        legacy = args.target_cairo == LEGACY_VERSION
        folder = ROOT / "rs/oracle-219/target/release" if legacy else BIN
        suffix = "-219" if legacy else ""
        args.binary = args.binary or folder / ("hc-backend-bench" + suffix)
        args.oracle = args.oracle or folder / ("hc-oracle" + suffix)
    if args.upstream_fixtures:
        if args.pins:
            parser.error("--upstream-fixtures includes its own pins")
        folder = Path(__file__).resolve().parent
        if args.target_cairo != LEGACY_VERSION:
            folder = folder / "profiles" / args.target_cairo
        args.pins = folder / "starknet.json"
    if args.export_dir and not (args.classes or args.upstream_fixtures):
        parser.error("--export-dir requires --classes or --upstream-fixtures")
    if args.read and args.out:
        parser.error("--read and --out are mutually exclusive")
    try:
        if args.pins:
            args.pins = json.loads(args.pins.read_bytes())
            if not isinstance(args.pins, dict):
                raise ValueError("expected a benchmark pin object")
        if args.upstream_fixtures:
            args.classes = upstream_fixtures(args.target_cairo)
        if args.read:
            rows = [json.loads(line) for line in args.read.read_bytes().splitlines()]
            validate(rows, args.rounds, args.pins, target=args.target_cairo)
        else:
            if args.out and args.out.exists():
                raise ValueError("choose a new path for --out")
            with tempfile.TemporaryDirectory(prefix="hc-backend-") as folder:
                rows = measure(args, Path(folder))
        summarize(rows, args.verbose)
    except (OSError, ValueError, KeyError, TypeError, subprocess.CalledProcessError) as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
