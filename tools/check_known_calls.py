"""Test calls with known results: `hc-opt known-calls` proposes, `hc-check sierra-improves` decides.

The program has calls that only see constants, one with an unknown operand and one that overflows. The proposal has to be
accepted, give the results of the pinned compiler on its VM, and cost less. Then each new constant and each new variant is
changed, one at a time, and the checker has to refuse each of these programs. Run after building hc-oracle, hc-check and
hc-opt.
"""
import argparse
from copy import deepcopy
import json
from pathlib import Path
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_improvement import CLAIM, Extension, charges, enter  # noqa: E402
from check_sierra_traces import read, require, run, save  # noqa: E402

SOURCE = """
use core::num::traits::OverflowingMul;
const SCALE: u256 = 1000000000000000000;
const HALF: u256 = 0x100000000000000000000000000000000;
#[inline(never)]
fn product(a: u256, b: u256) -> (u256, bool) {
    a.overflowing_mul(b)
}
#[inline(never)]
fn square() -> (u256, bool) {
    product(SCALE, SCALE)
}
fn known(x: felt252) -> (u256, bool, felt252) {
    let (y, over) = square();
    (y, over, x)
}
fn overflow(x: felt252) -> (u256, bool, felt252) {
    let (y, over) = product(HALF, HALF);
    (y, over, x)
}
fn unknown(x: felt252) -> (u256, bool) {
    product(SCALE, x.into())
}
fn metered(x: felt252) -> (u256, bool) {
    core::gas::withdraw_gas().unwrap();
    core::gas::redeposit_gas();
    product(SCALE, x.into())
}
fn checked(x: felt252) -> (u256, felt252) {
    (SCALE * SCALE, x)
}
"""

NAMES = ("known", "overflow", "unknown", "checked")


def function(doc, name):
    return next(f for f in doc["funcs"] if (f["id"]["debug_name"] or "").endswith(f"::{name}"))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("oracle", "checker", "opt"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    for name in ("oracle", "checker", "opt"):
        setattr(args, name, getattr(args, name).resolve(strict=True))
    with tempfile.TemporaryDirectory(prefix="hc-known-calls-") as temp:
        work = Path(temp)
        source, raw, old, new = work / "known.cairo", work / "raw.json", work / "old.json", work / "new.json"
        source.write_text(SOURCE)
        run([args.oracle, "compile", source, "-o", raw])
        doc = read(raw)
        p = Extension(doc)
        prices = enter(p, [function(doc, name) for name in NAMES])
        doc = p.doc
        save(old, doc)
        ids = {f["id"]["id"]: prices[str(f["entry_point"])] for f in doc["funcs"] if str(f["entry_point"]) in prices}

        def priced(path):
            entries = path.with_suffix(".entries.json")
            save(entries, {str(f["entry_point"]): ids[f["id"]["id"]] for f in read(path)["funcs"] if f["id"]["id"] in ids})
            return charges(args, path, entries)

        report = json.loads(run([args.opt, "known-calls", old, "-o", new]).stdout)
        owner = {f["id"]["id"]: (f["id"]["debug_name"] or "entry").split("::")[-1] for f in doc["funcs"]}
        callers = {owner[c["caller"]] for c in report["calls"]}
        require({"known", "overflow", "square"} <= callers and "unknown" not in callers, f"unexpected calls: {report}")
        costs, after = priced(old), read(new)
        require(CLAIM in run([args.checker, "sierra-improves", old, new, costs, priced(new)]).stdout,
                "no verdict")
        same = 0
        for name in NAMES:
            for x in (0, 7):
                a, b = (json.loads(run([args.oracle, "run", path, "--no-gas", "--entry", f"known::{name}", "--arg",
                                        str(x)]).stdout) for path in (old, new))
                require(a["values"] == b["values"], f"{name}: {a} {b}")
                same += 1
        # Change what the proposal added: the number of a constant, or the variant of a result.
        before = len(doc["type_declarations"]), len(doc["libfunc_declarations"])
        forged = work / "forged.json"
        refused = 0

        def refuse(label, bad):
            nonlocal refused
            save(forged, bad)
            out = run([args.checker, "sierra-improves", old, forged, costs, priced(forged)], 1,
                      "rejected: OBL-IMPROVE")
            require("differ" in out.stderr or "different results" in out.stderr, f"{label}: {out.stderr}")
            refused += 1

        for i, row in enumerate(after["type_declarations"][before[0]:], before[0]):
            bad = deepcopy(after)
            value = bad["type_declarations"][i]["long_id"]["generic_args"][1]["Value"]
            value[:] = [1, [(value[1] or [0])[0] ^ 2, *value[1][1:]]]
            refuse(f"constant {i}", bad)
        flags = {d["id"]["id"]: d["long_id"] for d in after["libfunc_declarations"] if d["long_id"]["generic_id"] == "enum_init"}
        olds = {json.dumps(s) for s in doc["statements"]}
        starts = sorted(f["entry_point"] for f in after["funcs"]) + [len(after["statements"])]
        # The new program runs no `square` any more, so the checker may accept any change there.
        used = [i for name in NAMES for start in [function(after, name)["entry_point"]]
                for i in range(start, starts[starts.index(start) + 1])]
        for i in used:
            row = after["statements"][i]
            lib = row.get("Invocation", {}).get("libfunc_id", {}).get("id")
            if lib in flags and json.dumps(row) not in olds:
                kind, index = flags[lib]["generic_args"]
                other = next((n for n, d in flags.items() if d["generic_args"][0] == kind and d["generic_args"][1] != index), None)
                if other is not None:
                    bad = deepcopy(after)
                    bad["statements"][i]["Invocation"]["libfunc_id"] = {"id": other, "debug_name": None}
                    refuse(f"variant at row {i}", bad)
        require(refused >= 3, f"only {refused} changed programs")
    print(f"Known calls: {len(report['calls'])} calls computed and accepted, {same} runs agree with Cairo 2.22.0, "
          f"{refused} changed results refused.")


if __name__ == "__main__":
    main()
