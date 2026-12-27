#!/usr/bin/env python3
"""A property of all accepted runs of the CASM of an original, for the CASM of the optimized program.

`Improve.Accepted.carries` (checker/HairyCairoChecker/Improve/Repeat.lean) says that each such property carries, for the files of
one pair, if the original is in the class `Repeats`. This test shows that the class is not empty. It compiles a small program with
the pinned Cairo 2.22.0 compiler, `hc optimize --contract` rewrites it, and Lean runs the checks on the files of both programs.
The program has no gas counter and calls no system: no entry point of a contract is in the class.

Controls: a program that exchanges two results is no successor. A program with a hash builtin is not in the class.

Usage: python3 -I tools/check_realized.py HC HC_ORACLE HC_CHECK HC_OPT [--keep DIR]
"""

from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
# The price of an entry point is all that it can cost, because without a gas counter it cannot give anything back. The branch
# for zero divides twice and is the cheap one, so the price stays the same when it gets shorter.
PRICE = 9380
SOURCE = """fn main(x: u128, y: u128) -> felt252 {
    if x == 0 { if y / 9 == y / 9 { 1 } else { 2 } } else { ((((((y / 3) / 5) / 7) / 11) / 13) / 3).into() }
}
"""
HASH = "fn main(x: felt252, y: felt252) -> felt252 { core::pedersen::pedersen(x, y) }\n"


def require(condition: bool, message: str) -> None:
    if not condition:
        raise SystemExit(f"FAIL: {message}")


def run(*command, cwd: Path = ROOT) -> str:
    result = subprocess.run([str(part) for part in command], cwd=cwd, capture_output=True, text=True, env=os.environ)
    require(result.returncode == 0, f"{' '.join(map(str, command))}\n{result.stdout[-3000:]}{result.stderr[-3000:]}")
    return result.stdout


def compiled(oracle: str, work: Path, name: str, source: str) -> Path:
    (work / f"{name}.cairo").write_text(source)
    run(oracle, "compile", work / f"{name}.cairo", "-o", work / f"{name}.json")
    return work / f"{name}.json"


def of_felt(sierra: dict, libfunc: int) -> bool:
    """Is this a constant of type felt252?"""
    types = {row["id"]["id"]: row["long_id"] for row in sierra["type_declarations"]}
    [declared] = [row["long_id"] for row in sierra["libfunc_declarations"] if row["id"]["id"] == libfunc]
    constant = types[declared["generic_args"][0]["Type"]["id"]]
    return types[constant["generic_args"][0]["Type"]["id"]]["generic_id"] == "felt252"


def exchanged(sierra: dict) -> dict:
    """The same program, where the constants 1 and 2 have changed places."""
    names = {row["id"]["id"]: row["long_id"]["generic_id"] for row in sierra["libfunc_declarations"]}
    calls = [row["Invocation"] for row in sierra["statements"] if "Invocation" in row]
    constants = [call for call in calls if names[call["libfunc_id"]["id"]] == "const_as_immediate"]
    results = [call for call in constants if of_felt(sierra, call["libfunc_id"]["id"])]
    require(len(results) == 2, "the program has other constants")
    results[0]["libfunc_id"], results[1]["libfunc_id"] = results[1]["libfunc_id"], results[0]["libfunc_id"]
    return sierra


def evidence(oracle: str, old: Path, new: Path, prices: Path | None, out: Path) -> Path:
    """The files that `hc-check optimized-casm` reads, all from the official compiler."""
    out.mkdir()
    shutil.copy(old, out / "original.sierra.json")
    shutil.copy(new, out / "sierra.json")
    more = [] if prices is None else ["--entry-costs", prices]
    run(oracle, "gas-costs", old, *more, "-o", out / "original.costs.json")
    run(oracle, "gas-costs", new, *more, "-o", out / "costs.json")
    run(oracle, "casm", new, *more, "-o", out / "casm.json")
    run(oracle, "cert", new, *more, "--claims", "registry", "-o", out / "cert.json")
    (out / "signatures.json").write_text(run(oracle, "signatures", new))
    return out


def price_of(oracle: str, sierra: Path, out: Path) -> Path:
    """The first price that the compiler accepts for the only entry point."""
    [function] = json.loads(sierra.read_text())["funcs"]
    for price in range(0, 20000, 10):
        out.write_text(json.dumps({str(function["entry_point"]): price}))
        if subprocess.run([oracle, "gas-costs", str(sierra), "--entry-costs", str(out), "-o", str(out) + ".costs"],
                          capture_output=True).returncode == 0:
            return out
    raise SystemExit(f"FAIL: no price for {sierra}")


def test(hc: str, oracle: str, work: Path) -> None:
    source = compiled(oracle, work, "program", SOURCE)
    [function] = json.loads(source.read_text())["funcs"]
    prices = work / "prices.json"
    prices.write_text(json.dumps({str(function["entry_point"]): PRICE}))
    run(hc, "optimize", source, "--sierra", "--contract", "--entry-costs", prices, "--require-rewrite", "-o", work / "optimized")
    old, new = (work / "optimized" / f"{name}.sierra.json" for name in ("base", "program"))
    prices, after = (work / "optimized" / f"{name}.entries.json" for name in ("base", "program"))
    require(old.read_bytes() != new.read_bytes() and json.loads(prices.read_text()) == json.loads(after.read_text()),
            "hc optimize changed nothing, or a price")

    def judge(own: Path, *nexts: Path) -> list:
        lines = run("lake", "env", "lean", "--run", "../tools/check_realized.lean", own, *nexts, cwd=ROOT / "checker")
        return [json.loads(line) for line in lines.splitlines()]

    own = evidence(oracle, old, old, prices, work / "own")
    successor = evidence(oracle, old, new, prices, work / "next")
    changed = work / "changed.json"
    changed.write_text(json.dumps(exchanged(json.loads(new.read_text()))))
    other = evidence(oracle, old, changed, prices, work / "other")
    same, optimized, refused = judge(own, own, successor, other)
    for row in (same, optimized):
        require(row == {"carries": True, "theorem": "HairyCairoChecker.Improve.Accepted.carries"}, f"not in the class: {row}")
    require(not refused["carries"] and "OBL-" in refused["error"], f"exchanged results: {refused}")
    sierra = compiled(oracle, work, "hash", HASH)
    out = evidence(oracle, sierra, sierra, price_of(oracle, sierra, work / "hash.prices"), work / "hash")
    [outside] = judge(out, out)
    require(not outside["carries"] and "OBL-" in outside["error"], f"a hash: {outside}")
    print("a property of all accepted runs of the CASM of the original carries to the optimized program; "
          f"a program that exchanges two results is refused: {refused['error']}; a hash is outside the class: {outside['error']}")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    for name in ("hc", "oracle", "check", "opt"):
        parser.add_argument(name, type=lambda text: str(Path(text).resolve()))
    parser.add_argument("--keep", type=Path)
    options = parser.parse_args()
    os.environ.update(HC_ORACLE=options.oracle, HC_CHECK=options.check, HC_OPT=options.opt)
    with tempfile.TemporaryDirectory(prefix="hc-realized.") as scratch:
        work = Path(scratch)
        if options.keep:
            options.keep.mkdir(parents=True)
            work = options.keep.resolve()
        test(options.hc, options.oracle, work)


if __name__ == "__main__":
    main()
