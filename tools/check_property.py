#!/usr/bin/env python3
"""A property that was proved once, for the CASM of a real contract and for the CASM of its optimized class.

`Improve.Erc20.transfer_kept` (checker/HairyCairoChecker/Improve/Erc20.lean) says what `transfer` of an ERC-20 token does. Lean
proved it on the statements of the original class, for every class that `accept` accepts. This test has the other half:

* the class is the pinned one of the Cairo 2.22.0 release, and the statements in the library are those of its `transfer`;
* `hc optimize --contract` changes these statements, so the optimized class is really another program;
* `hc certify` accepts the original as its own successor and the optimized class as a successor of the original, and Lean
  finds both premises of the theorem (`accept` and `Join.reads`) for both pairs.

Controls: a token that subtracts the wrong way round is no successor of the original. As its own original the pair is accepted,
but the statements are not those in the library, and the check of its paths fails.

Usage: python3 -I tools/check_property.py HC HC_ORACLE HC_HS HC_CHECK HC_OPT [--keep DIR] [--write]

`--write` writes checker/HairyCairoChecker/Improve/Erc20Code.lean again.
"""

from __future__ import annotations

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_class_binding import fixture_root  # noqa: E402

ROOT = Path(__file__).resolve().parents[1]
RELEASE = "2.22.0"
CLASS = "erc20__erc_20"
SELECTOR = int("0x83afd3f4caedc6eebf44246fe54e38c95e3179a5ec9ea81740eca5b482d12e", 16)  # transfer
LITERAL = ROOT / "checker/HairyCairoChecker/Improve/Erc20Code.lean"
HEAD = """import HairyCairoChecker.Improve.PathsSound

/-! # The statements of `transfer` of an ERC-20 token

This file is generated: `python3 -I tools/check_property.py ... --write` makes it from the class
`erc20__erc_20.contract_class.json` of the Cairo 2.22.0 release. `make test-property` compares it with that class.
-/

namespace HairyCairoChecker.Improve.Erc20

open HairyCairoChecker.Improve.Paths

/-- The statements that `transfer` can reach, and their libfuncs. -/
"""
TAIL = "\nend HairyCairoChecker.Improve.Erc20\n"


def require(condition: bool, message: str) -> None:
    if not condition:
        raise SystemExit(f"FAIL: {message}")


def run(command: list, env: dict, cwd: Path = ROOT) -> str:
    result = subprocess.run([str(part) for part in command], cwd=cwd, env=env, capture_output=True, text=True)
    require(result.returncode == 0, f"{' '.join(map(str, command))}\n{result.stdout[-3000:]}{result.stderr[-3000:]}")
    return result.stdout


def lean(script: str, *args, env: dict) -> str:
    return run(["lake", "env", "lean", "--run", f"../tools/{script}", *args], env, ROOT / "checker")


def statements(sierra: dict, function: int) -> list:
    """The statements that a function can reach, from its own first one, with calls by function and no other numbers of
    statements or ids of libfuncs."""
    libfuncs = {row["id"]["id"]: row["long_id"] for row in sierra["libfunc_declarations"]}
    start = {row["id"]["id"]: row["entry_point"] for row in sierra["funcs"]}
    ends = sorted(start.values()) + [len(sierra["statements"])]
    seen, todo, out = set(), [function], []
    while todo:
        name = todo.pop()
        if name in seen:
            continue
        seen.add(name)
        first = start[name]
        for row in sierra["statements"][first:ends[ends.index(first) + 1]]:
            if "Invocation" not in row:
                out.append(row)
                continue
            call = row["Invocation"]
            kind = libfuncs[call["libfunc_id"]["id"]]
            if kind["generic_id"] == "function_call":
                todo.append(kind["generic_args"][0]["UserFunc"]["id"])
            out.append([kind["generic_id"], kind["generic_args"], [arg["id"] for arg in call["args"]], [
                [None if b["target"] == "Fallthrough" else b["target"]["Statement"] - first, [r["id"] for r in b["results"]]]
                for b in call["branches"]]])
    return out


def swapped(sierra: dict) -> dict:
    """The same program, where the two subtractions of `transfer` take their operands the wrong way round."""
    sierra = json.loads(json.dumps(sierra))
    names = {row["id"]["id"]: row["long_id"]["generic_id"] for row in sierra["libfunc_declarations"]}
    sites = [1776, 1795]
    for site in sites:
        call = sierra["statements"][site]["Invocation"]
        require(names[call["libfunc_id"]["id"]] == "u128_overflowing_sub", f"statement {site} is no subtraction")
        call["args"][1:] = reversed(call["args"][1:])
    return sierra


def certify(hc: str, new: Path, old: Path, keep: Path, env: dict) -> Path:
    run([hc, "certify", new, "--original", old, "--require", "sierra-to-casm,optimized-to-original", "-o", keep], env)
    return keep


def function_of(evidence: Path, kind: str) -> int:
    """The function id behind the selector of `transfer`."""
    [entry] = [row for row in json.loads((evidence / kind).read_text())["external"] if int(row[0]) == SELECTOR]
    return entry[1]


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    for name in ("hc", "oracle", "hs", "check", "opt"):
        parser.add_argument(name, type=lambda text: str(Path(text).resolve()))
    parser.add_argument("--keep", type=Path)
    parser.add_argument("--write", action="store_true")
    options = parser.parse_args()
    env = dict(os.environ, HC_ORACLE=options.oracle, HC_HS=options.hs, HC_CHECK=options.check, HC_OPT=options.opt)
    with tempfile.TemporaryDirectory(prefix="hc-property.") as scratch:
        work = Path(scratch)
        if options.keep:
            options.keep.mkdir(parents=True)
            work = options.keep.resolve()
        test(options, env, work)


def test(options: argparse.Namespace, env: dict, work: Path) -> None:
    hc = options.hc
    old = fixture_root(RELEASE) / f"{CLASS}.contract_class.json"
    pins = json.loads((ROOT / "docs/spec/class-binding-fixtures.json").read_text())[RELEASE][CLASS]
    require(sha256(old.read_bytes()).hexdigest() == pins["original_sha256"], "the class is not the pinned one")

    same = certify(hc, old, old, work / "original", env)
    function = function_of(same, "class-entries.json")
    if options.write:
        LITERAL.write_text(HEAD + lean("write_excerpt.lean", "transferCode", str(function), same, env=env) + TAIL)
        print(f"wrote {LITERAL.relative_to(ROOT)}")
        return

    run([hc, "optimize", "--contract", old, "-o", work / "bundle"], env)
    new = work / "optimized.contract_class.json"
    run([options.oracle, "class-repack", "--pass-gas", "--compute", old, work / "bundle/program.sierra.json", "-o", new], env)
    better = certify(hc, new, old, work / "optimized", env)
    before, after = (json.loads((better / name).read_text()) for name in ("original.sierra.json", "sierra.json"))
    require(statements(before, function) != statements(after, function_of(better, "class-entries.json")),
            "the optimizer did not change `transfer`, so the test says nothing")

    bad_sierra, bad = work / "swapped.sierra.json", work / "swapped.contract_class.json"
    bad_sierra.write_text(json.dumps(swapped(before)))
    run([options.oracle, "class-repack", old, bad_sierra, "-o", bad], env)
    broken = certify(hc, bad, bad, work / "swapped", env)
    # The files of the broken token with the original as its predecessor.
    mixed = work / "mixed"
    mixed.mkdir()
    for file in ("sierra.json", "costs.json", "signatures.json", "casm.json", "cert.json"):
        (mixed / file).write_bytes((broken / file).read_bytes())
    for file in ("original.sierra.json", "original.costs.json"):
        (mixed / file).write_bytes((same / file).read_bytes())

    lines = lean("check_property.lean", str(function), same, better, broken, mixed, env=env).splitlines()
    first, second, third, fourth = map(json.loads, lines)
    for name, found in (("original", first), ("optimized", second)):
        require(found.get("accepted") is found.get("reads") is found.get("checks") is True, f"{name}: {found}")
    require(third == {"accepted": True, "reads": False, "checks": False}, f"the broken token passes: {third}")
    require(fourth["accepted"] is False, "the broken token is a successor of the original")
    print("the property of `transfer` holds for the CASM of the original and of the optimized class; "
          f"the broken token is refused: {fourth['error']}")


if __name__ == "__main__":
    main()
