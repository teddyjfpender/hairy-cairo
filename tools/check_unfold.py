"""Test `hc-opt unfold` and `tools/unfold_class.py` on the pinned ERC20 of OpenZeppelin.

The checker has to accept the new class and its CASM, no recorded call may cost more, each has to give the same results and effects
in the pinned compiler's VM, and `transfer` has to save at least a tenth. Then the new program is changed in one place
at a time: a constant, the order of two operands, or of two words in an array. The checker has to refuse each of
these programs. Run after building hc-oracle, hc-check, hc-opt and o2-run.
"""
import argparse
from copy import deepcopy
import json
from pathlib import Path
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "tools"), str(ROOT / "bench/contracts")]
from check_sierra_traces import read, require, run, save  # noqa: E402
from reprice import pair  # noqa: E402
from unfold_class import CLAIM, unfold  # noqa: E402
from workloads import erc20  # noqa: E402

CLASS = ROOT / "conformance/openzeppelin-erc20/class.json"
# The entry point `transfer`, by its function id in the pinned class.
TRANSFER = 9
EACH = 8


def replay(args, path, data, stock, scenario):
    return json.loads(run([args.runner, "contract", data / "input.sierra.json", "--class", path, "--stock", stock,
                           "--entry-costs", data / "input.entries.json", "--scenario", scenario]).stdout)["calls"]


def spread(items):
    """At most EACH of them, from all parts of the list."""
    return items[::max(1, -(-len(items) // EACH))]


def changes(doc, start, end):
    """Programs with one change between the two statements, each with a label."""
    libs = {d["id"]["id"]: d["long_id"] for d in doc["libfunc_declarations"]}
    rows = [(i, doc["statements"][i]["Invocation"]) for i in range(start, end) if "Invocation" in doc["statements"][i]]
    name = {i: libs[r["libfunc_id"]["id"]]["generic_id"] for i, r in rows}
    row = dict(rows)

    def changed(i, change):
        bad = deepcopy(doc)
        change(bad["statements"][i]["Invocation"], bad)
        return bad

    constants = [i for i in row if name[i] == "const_as_immediate"]
    for i in spread(constants):
        kind = libs[row[i]["libfunc_id"]["id"]]
        other = next((n for n, d in libs.items() if d["generic_id"] == "const_as_immediate" and d != kind
                      and same_type(doc, d, kind)), None)
        if other is not None:
            yield f"constant at {i}", changed(i, lambda r, _: r.update(libfunc_id={"id": other, "debug_name": None}))
    for i in spread([i for i in row if name[i] == "u128_overflowing_sub"]):
        yield f"operands at {i}", changed(i, lambda r, _: r["args"].__setitem__(slice(1, 3), r["args"][:0:-1]))
    appends = [i for i in row if name[i] == "array_append" and name.get(i + 1) == "array_append"]
    for i in spread(appends):
        def swap(r, bad):
            after = bad["statements"][i + 1]["Invocation"]
            r["args"][1], after["args"][1] = after["args"][1], r["args"][1]
        yield f"words at {i}", changed(i, swap)


def same_type(doc, a, b):
    """Whether both constants have one type."""
    types = {t["id"]["id"]: t["long_id"] for t in doc["type_declarations"]}
    first = [types[d["generic_args"][0]["Type"]["id"]]["generic_args"] for d in (a, b)]
    return first[0][0] == first[1][0] and "Value" in first[0][1] and "Value" in first[1][1]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("oracle", "checker", "opt", "runner"):
        parser.add_argument(name, type=lambda p: Path(p).resolve(strict=True))
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="hc-unfold-") as temp:
        work = Path(temp)
        report = unfold(args.oracle, args.checker, args.opt, CLASS, work)
        require(TRANSFER in [f["function"] for f in report["unfolded"]], f"transfer is not unfolded: {report}")
        stock, scenario, calls = work / "old.stock.json", work / "scenario.json", erc20()
        run([args.oracle, "class-casm", CLASS, "-o", stock])
        save(scenario, {"calls": calls, "include_effects": True})
        old = replay(args, CLASS, work / "old", stock, scenario)
        new = replay(args, work / "new.contract_class.json", work / "new", work / "new.compiled_contract_class.json", scenario)
        rows = [pair(*r) for r in zip(calls, old, new, strict=True)]
        for r in rows:
            a, b = r["gas_consumed"]
            require(b <= a, f"{r['name']} costs {b} in place of {a}")
        a, b = next(r["gas_consumed"] for r in rows if r["name"] == "transfer" and r["status"] == "success")
        require(10 * b <= 9 * a, f"transfer costs {b} in place of {a}")

        # The verdict behind `hc certify NEW --original OLD`, about the CASM of the new class.
        sierra, entries, signatures = work / "new/input.sierra.json", work / "new/input.entries.json", work / "types.json"
        casm, cert = work / "casm.json", work / "cert.json"
        run([args.oracle, "casm", sierra, "--entry-costs", entries, "-o", casm])
        run([args.oracle, "cert", sierra, "--entry-costs", entries, "--claims", "registry", "-o", cert])
        signatures.write_text(run([args.oracle, "signatures", sierra]).stdout)
        out = run([args.checker, "optimized-casm", work / "old/input.sierra.json", sierra, casm, cert,
                   work / "old.costs.json", work / "new.costs.json", signatures, "--json"]).stdout
        require(TRANSFER in json.loads(out)["entries"], "no verdict on the CASM")

        doc = read(sierra)
        starts = sorted(f["entry_point"] for f in doc["funcs"]) + [len(doc["statements"])]
        start = next(f["entry_point"] for f in doc["funcs"] if f["id"]["id"] == TRANSFER)
        forged, costs, refused = work / "forged.json", work / "forged.costs.json", {}
        for label, bad in changes(doc, start, starts[starts.index(start) + 1]):
            save(forged, bad)
            run([args.oracle, "gas-costs", forged, "--entry-costs", work / "new/input.entries.json", "-o", costs])
            out = run([args.checker, "sierra-improves", work / "old/input.sierra.json", forged, work / "old.costs.json", costs],
                      1, "rejected: OBL-IMPROVE")
            require(CLAIM not in out.stdout and ("differ" in out.stderr or "different results" in out.stderr),
                    f"{label}: {out.stderr}")
            kind = label.split()[0]
            refused[kind] = refused.get(kind, 0) + 1
        require(set(refused) == {"constant", "operands", "words"}, f"changes are missing: {refused}")
    print(f"Unfolding: {len(report['unfolded'])} entry points accepted, {len(rows)} calls agree and none costs more, "
          f"transfer {a:,} to {b:,} gas, {sum(refused.values())} changed programs refused.")


if __name__ == "__main__":
    main()
