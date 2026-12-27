"""Compare contracts, as they are written in Cairo, with their classes from the pinned compiler.

`hc-check contract-source` derives the wrapper and the storage access of each entry point from the source, and compares
it with the compiled class down to CASM (docs/spec/24-source-to-sierra.md, section 24.8). This tool

* asks it about the 17 pinned example contracts and about our own, and compares the answers with
  conformance/contract-source/coverage.json (`--update` writes the file),
* gives it classes and sources with a change, which it must refuse at the changed entry points and only there,
* runs sequences of calls on one state with the testing host of cairo-lang-runner 2.22.0, and compares every system call
  and result with the evaluator of the source. This part is a comparison and no proof.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
from _common import UPSTREAM_VERSION, sha256_file, upstream_crate  # noqa: E402
from check_contract_class import call, compile_class, put  # noqa: E402
from starknet_host_script import require, strings, text  # noqa: E402

FOLDER = ROOT / "conformance/contract-source"
RECORD = FOLDER / "coverage.json"
COUNTER = FOLDER / "counter.cairo"
WRAPPER = FOLDER / "wrapper.cairo"
LEDGER = ROOT / "conformance/contract-class/ledger.cairo"
THEOREM = "HairyCairoChecker.V1.Contract.follows"
CONSTRUCTOR = "1159040026212278395030414237414753050475174923702621880048416706425641521556"
EXAMPLE = "new_syntax_test_contract__counter_contract"

# A change of counter.cairo, and the entry points that it changes.
CHANGES = {
    "operands of a difference swapped": ([("total - amount", "amount - total")], {"take"}),
    "a sum for a difference": ([("total - amount", "total + amount")], {"take"}),
    "a write to the other variable": ([("self.last.write(last)", "self.total.write(1)")], {"close"}),
    "a read of the other variable": ([("self.last.read()", "self.total.read().into()")], {"last"}),
    "a write left out": ([("self.last.write(amount.into());", "")], {"take"}),
    "two writes in the other order": ([("self.total.write(rest);\n            self.last.write(amount.into());",
                                       "self.last.write(amount.into());\n            self.total.write(rest);")], {"take"}),
    "a write before the panic": ([("let rest = total - amount;", "self.last.write(1); let rest = total - amount;")],
                                 {"take"}),
    "a write also in the other branch": ([("self.last.write(last);\n            }",
                                          "self.last.write(last);\n            } else { self.last.write(0); }")], {"close"}),
    "the other branch": ([("self.total.read() == 0", "self.total.read() != 0")], {"close"}),
    "another constant": ([("self.total.read() == 0", "self.total.read() == 1")], {"close"}),
    "another result": ([("            rest\n", "            total\n")], {"take"}),
    "a second read": ([("self.total.write(total + amount)",
                       "let _again = self.total.read();\n            self.total.write(total + amount)")], {"add"}),
    "a parameter of another type": ([("first: u128", "first: u64"), ("write(first)", "write(first.into())")],
                                    {"constructor"}),
    "one more parameter": ([("first: u128", "first: u128, _more: felt252")], {"constructor"}),
}
# Another storage address: the variable has another name, and every entry point that uses it changes.
RENAMED = [("last: felt252,\n    }", "final_: felt252,\n    }"), ("self.last.", "self.final_.")]
IMPL = "#[abi(embed_v0)]\n    impl Counter of super::ICounter<ContractState>"
MARKED = ("\n        fn ", "\n        #[external(v0)]\n        fn ")
# The same entry points, each with an attribute of its own.
PER_ITEM = [(IMPL, "#[generate_trait]\n    #[abi(per_item)]\n    impl Counter of CounterTrait"), MARKED]
# Attributes with which the compiler leaves entry points out without an error: the change, the entry points that the
# class still has, and the reason of the reader.
LEFT_OUT = {
    "an impl without `#[abi(per_item)]`": (
        [(IMPL, "#[generate_trait]\n    impl Counter of CounterTrait"), MARKED], {"constructor"},
        "an entry point without `#[abi(per_item)]` on its impl `Counter`"),
    "`#[cfg(test)]` on an impl": (
        [(IMPL, "#[cfg(test)]\n    " + IMPL)], {"constructor"}, "an attribute of impl `Counter`"),
    "`#[cfg(test)]` on an external function": (
        [*PER_ITEM, ("#[external(v0)]\n        fn close", "#[cfg(test)]\n        #[external(v0)]\n        fn close")],
        {"constructor", "add", "take", "total", "last"}, "attribute `cfg` on function `close`"),
    "`#[cfg(test)]` on the constructor": (
        [("#[constructor]", "#[cfg(test)]\n    #[constructor]")], {"add", "take", "close", "total", "last"},
        "attribute `cfg` on function `constructor`"),
}
# Changes of the hand-written wrapper of the constructor.
WRAPPERS = {
    "calldata that is too long is accepted": [("    assert(core::array::SpanTrait::is_empty(data), 'Input too long for arguments');\n", "")],
    "another text for calldata that is too long": [("Input too long for arguments", "Input too long")],
    "another text for a parameter": [("param #1", "param #2")],
    "a parameter that is not checked": [("Serde::<u128>", "Serde::<felt252>"), ("first.into()", "first")],
    "another text without gas": [("'Out of gas'", "'No gas'")],
    "another storage address": [("649993509", "649993508")],
    "a returned word": [("let mut arr = core::array::ArrayTrait::new();",
                         "let mut arr = core::array::ArrayTrait::new(); arr.append(1);")],
}


def changed(source, pairs):
    for old, new in pairs:
        require(old in source, f"no `{old}` in the source")
        source = source.replace(old, new)
    return source


def verdict(args, source, module, job, work):
    """The answer of the checker, and the row of each entry point by its name."""
    entries = put(work / "entries.json", {k: job[k] for k in ("external", "constructor")})
    done = subprocess.run([args.checker, "contract-source", source, job["sierra"], job["casm"], job["cert"], job["costs"],
                           entries, "--contract", module, "--json"], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    require(done.returncode in (0, 1) and not done.stderr, f"hc-check contract-source failed: {done.stderr[-600:]}")
    answer = json.loads(done.stdout)
    rows = {row["name"]: row for row in answer["entries"]}
    accepted = [row for row in rows.values() if row["result"] == "accepted"]
    require(answer["format"] == "hc-check/contract-source/v1" and answer["theorem"] == THEOREM, "another report")
    require(len(rows) == len(answer["entries"]) and bool(accepted) == (done.returncode == 0)
            and (answer["result"] == "accepted") == bool(accepted), "the answer does not fit its rows")
    if answer["scope"] == "every-entry-point":
        require(len(accepted) == len(rows) == len(job["external"]) + len(job["constructor"]), "a wrong scope")
    return answer, rows


def unit(args, name, work):
    """One contract of the coverage record."""
    if name in ("counter", "ledger"):
        source, module, artifact = (COUNTER if name == "counter" else LEDGER), name, None
    else:
        file, module = name.split("__")
        crate = upstream_crate("cairo-lang-starknet")
        source = crate / f"cairo_level_tests/contracts/{file}.cairo"
        artifact = crate / f"test_data/{name}.contract_class.json"
        pins = json.loads((ROOT / "docs/spec/class-binding-fixtures.json").read_text())[UPSTREAM_VERSION]
        require(sha256_file(artifact) == pins[name]["original_sha256"], f"{name} is not the pinned class")
    job, built = compile_class(args, artifact or source, work / name)
    answer, rows = verdict(args, source, module, job, work / name)
    row = {"source_sha256": sha256_file(source), "entry_points": sum(map(len, json.loads(built.read_text())["entry_points_by_type"].values())),
           "upstream_code": job["upstream_code"],
           "accepted": {n: {k: r[k] for k in ("kind", "price")} for n, r in rows.items() if r["result"] == "accepted"},
           "refused": {n: r["reason"] for n, r in rows.items() if r["result"] != "accepted"}}
    if not rows:
        row["reason"] = answer["reason"]
    return row, (source, module, built, rows)


def controls(args, work):
    """Every change must be refused where it is, in both directions, and nowhere else."""
    clean = COUNTER.read_text()
    base, _ = compile_class(args, COUNTER, work / "clean")
    names = set(verdict(args, COUNTER, "counter", base, work / "clean")[1])
    cases = CHANGES | {"another storage address": (RENAMED, {"take", "close", "last"})}

    def one(row):
        at, (name, (pairs, wrong)) = row
        folder = work / f"change{at}"
        source = work / f"source{at}/counter.cairo"
        source.parent.mkdir()
        source.write_text(changed(clean, pairs))
        job, _ = compile_class(args, source, folder)
        for path, target, place in ((COUNTER, job, folder), (source, base, work / f"source{at}")):
            rows = verdict(args, path, "counter", target, place)[1]
            refused = {n for n, r in rows.items() if r["result"] != "accepted"}
            require(set(rows) == names and refused == wrong, f"{name}: refused {sorted(refused)}, expected {sorted(wrong)}")
            require(all(rows[n]["reason"].startswith("sierra: ") for n in wrong), f"{name}: refused for another reason")
        rows = verdict(args, source, "counter", job, folder)[1]
        require(all(r["result"] == "accepted" for r in rows.values()), f"{name}: the changed pair is refused: {rows}")
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        list(pool.map(one, enumerate(cases.items())))
    return len(cases)


def left_out(args, work):
    """The compiler leaves entry points out without an error. The reader must refuse such a source, with its own class and
    with the class that has them all, and accept the same entry points with an attribute each."""
    clean = COUNTER.read_text()
    base, _ = compile_class(args, COUNTER, work / "whole")
    names = set(verdict(args, COUNTER, "counter", base, work / "whole")[1])
    selectors = json.loads(call(args.runner, "selectors", *sorted(names)))
    known = dict(zip(selectors, sorted(names), strict=True))

    def build(at, pairs):
        source = work / f"left{at}/counter.cairo"
        source.parent.mkdir()
        source.write_text(changed(clean, pairs))
        job, _ = compile_class(args, source, work / f"left{at}/class")
        return source, job, {known[row[0]] for kind in ("external", "constructor") for row in job[kind]}
    source, job, there = build("none", PER_ITEM)
    answer, rows = verdict(args, source, "counter", job, source.parent)
    require(there == names == set(rows) and answer["scope"] == "every-entry-point", f"with `#[abi(per_item)]`: {answer}")
    for at, (name, (pairs, left, reason)) in enumerate(LEFT_OUT.items()):
        source, job, there = build(at, pairs)
        require(there == left, f"{name}: the class has {sorted(there)}")
        for target in (job, base):
            answer, rows = verdict(args, source, "counter", target, source.parent)
            require(not rows and reason in answer["reason"], f"{name}: {answer}")
    return len(LEFT_OUT)


def wrappers(args, work):
    """A wrapper written by hand is accepted like the generated one, and refused with a change."""
    clean = WRAPPER.read_text()
    for at, (name, pairs) in enumerate(({"no change": []} | WRAPPERS).items()):
        folder = work / f"wrapper{at}"
        folder.mkdir()
        (folder / "wrapper.cairo").write_text(changed(clean, pairs))
        files = {k: str(folder / f"{k}.json") for k in ("sierra", "casm", "cert", "costs")}
        prices = put(folder / "prices.json", {"0": 10000})
        call(args.oracle, "compile", "--edition", "2024_07", "--allow-warnings", folder / "wrapper.cairo", "-o", files["sierra"])
        call(args.oracle, "gas-costs", "--entry-costs", prices, files["sierra"], "-o", files["costs"])
        call(args.hc, "compile", "--entry-costs", prices, "--claims", "registry", "--require-complete", "--costs",
             files["costs"], "--receipt", folder / "receipt.json", "--cert-v1", files["cert"], "--gas-meta",
             folder / "meta.json", "-o", files["casm"], files["sierra"])
        job = files | dict(external=[], constructor=[[CONSTRUCTOR, 0, 0]])
        row = verdict(args, COUNTER, "counter", job, folder)[1]["constructor"]
        if pairs:
            require(row["result"] == "refused" and row["reason"].startswith("sierra: "), f"wrapper, {name}: {row}")
        else:
            require(row["result"] == "accepted", f"the wrapper by hand: {row}")
    return len(WRAPPERS)


BIG = 2**128 - 1
# Other contracts that `counter_contract` calls: instances of the same class with this counter. One more row in the entry
# table of the class sends `decrease_allowed` to its `get_counter`, so they answer `true`, `false` and no `bool`.
OTHERS = {"allows": 1, "forbids": 0, "neither": 2}
CLASS_HASH = 1
RUNS = {
    "counter": [
        [("constructor", [5]), ("add", [7]), ("total", []), ("take", [2]), ("last", []), ("take", [11]), ("total", []),
         ("last", []), ("close", [9]), ("last", []), ("take", [10]), ("close", [9]), ("last", []), ("total", [])],
        [("constructor", [BIG]), ("add", [1]), ("add", [0]), ("total", []), ("take", [BIG]), ("add", [BIG]), ("total", [])],
        [("constructor", []), ("constructor", [1, 2]), ("constructor", [2**128]), ("total", []), ("total", [0]),
         ("add", [2**251]), ("add", []), ("close", [2**251 + 17 * 2**192]), ("last", []), ("close", [1, 1])],
    ],
    EXAMPLE: [
        [("constructor", [40, 99]), ("increase_counter", [2]), ("get_counter", []), ("decrease_counter", [1]),
         ("get_counter", []), ("increase_counter", [BIG]), ("get_counter", []), ("increase_counter", []),
         ("increase_counter", [1, 1]), ("get_counter", [3]), ("constructor", [1]), ("constructor", [1, 2, 3])],
        [("constructor", [40, "allows"]), ("decrease_counter", [15]), ("get_counter", []), ("decrease_counter", [25]),
         ("get_counter", []), ("decrease_counter", [1]), ("decrease_counter", [0]), ("increase_counter", [3]),
         ("decrease_counter", [2]), ("get_counter", [])],
        [("constructor", [40, "forbids"]), ("decrease_counter", [15]), ("decrease_counter", [BIG]), ("get_counter", [])],
        [("constructor", [40, "neither"]), ("decrease_counter", [15]), ("get_counter", [])],
    ],
    "hello_starknet__hello_starknet": [
        [("get_balance", []), ("increase_balance", [5]), ("increase_balance", [6]), ("get_balance", []),
         ("increase_balance", [0]), ("get_balance", [])],
    ],
}


def answering(args, artifact, work):
    """The class with `decrease_allowed`, its table for the runner, the deployments and the addresses of `OTHERS`."""
    code = json.loads(artifact.read_text())
    asked, get, constructor = json.loads(call(args.runner, "selectors", "decrease_allowed", "get_counter", "constructor"))
    require(constructor == CONSTRUCTOR, "another selector of the constructor")
    table = code["entry_points_by_type"]["EXTERNAL"]
    (row,) = [r for r in table if int(r["selector"], 16) == int(get)]
    table.append(row | {"selector": hex(int(asked))})
    table.sort(key=lambda r: int(r["selector"], 16))
    tuples = [strings([salt, CLASS_HASH, [value, 0], 0]) for salt, value in enumerate(OTHERS.values())]
    places = json.loads(call(args.runner, "addresses", put(work / "others.json", tuples)))
    deploy = dict(address="77", caller="12", calls=[["Deploy", str(10**8), [[c], [salt], data, ["1"]]] for salt, c, data, _ in tuples])
    known = [dict(hash=str(CLASS_HASH), entries=[asked], constructor=True)]
    return put(work / "answering.json", code), known, [deploy], dict(zip(OTHERS, map(int, places), strict=True))


def runs(args, name, found, work):
    """Sequences of calls of a class, with much gas, and at the limit of the withdrawal of the wrapper."""
    source, module, artifact, rows = found
    known, first_steps, places = [], [], {}
    if name == EXAMPLE:
        artifact, known, first_steps, places = answering(args, artifact, work)
    table = {n: ("constructor" if r["kind"] == "constructor" else r["selector"]) for n, r in rows.items()}
    given = [[(n, [places.get(x, x) for x in data]) for n, data in run] for run in RUNS[name]]
    plan = [[(n, data, 10**8) for n, data in run] for run in given]
    for run in given:
        first = {n: data for n, data in reversed(run)}
        plan.append([(n, data, 10000 + rows[n]["price"] + extra) for n, data in first.items() for extra in (-1, 0, 10**5)])
    steps = [[dict(address="77", caller="12", entry=table[n], calldata=strings(d), gas=g) for n, d, g in run] for run in plan]
    episodes = [dict(tx={}, blocks=[], steps=first_steps + run, watch=dict(addresses=["77"], keys=[])) for run in steps]
    path = put(work / f"{name}.scenario.json", dict(classes=known, episodes=episodes))
    seen = [e["steps"] for e in json.loads(call(args.runner, "run", artifact, path))]
    for shown in seen:
        for step in shown[:len(first_steps)]:
            made = [c[5][0] for c in step["calls"] if c[4] == "done"]
            require(made == [[str(a)] for a in places.values()], f"{name}: the other contracts are not there: {step}")
        del shown[:len(first_steps)]
    job = [[dict(name=n, calldata=strings(d), gas=g, price=rows[n]["price"], **{k: s[k] for k in ("calls", "data", "ending")})
            for (n, d, g), s in zip(run, shown, strict=True)] for run, shown in zip(plan, seen, strict=True)]
    flat = [c for run in job for c in run]

    def replay(calls):
        path = put(work / f"{name}.job.json", calls)
        return subprocess.run(["lake", "env", "lean", "--run", ROOT / "tools/check_contract_source.lean", source, module, path],
                              cwd=ROOT / "checker", stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    done = replay(job)
    require(done.returncode == 0 and int(done.stdout) == len(flat), f"{name}: {done.stderr[-600:]}")
    # The comparison notices another result of the last call that returned a word.
    at, last = [(r, k) for r, run in enumerate(job) for k, c in enumerate(run) if c["ending"] == "returned" and c["calls"]][-1]
    job[at][last] = job[at][last] | {"ending": "panicked"}
    require(replay(job).returncode == 1, f"{name}: a wrong ending is not noticed")
    dry = sum(c["data"] == [str(text("Out of gas"))] and not c["calls"] for c in flat)
    require({c["name"] for c in flat if c["ending"] == "returned"} == set(rows), f"{name}: an entry point never returns")
    writes = {c["name"] for c in flat if c["ending"] == "returned" and any(x[0] == "StorageWrite" for x in c["calls"])}
    require(name != EXAMPLE or writes == {"constructor", "increase_counter", "decrease_counter"}, f"{name}: only {writes} write")
    ends = {"returned": sum(c["ending"] == "returned" for c in flat), "dry": dry}
    require(ends["returned"] and dry, f"{name}: no call that returns, or none without gas")
    return len(flat), ends["returned"], sum(len(c["calls"]) for c in flat)


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--hc", type=Path, default=ROOT / "rs/target/release/hc")
    parser.add_argument("--oracle", type=Path, default=ROOT / "rs/target/release/hc-oracle")
    parser.add_argument("--checker", type=Path, default=ROOT / "checker/.lake/build/bin/hc-check")
    parser.add_argument("--runner", type=Path, default=ROOT / "build/runners/release/host-run")
    parser.add_argument("--hs", type=Path, required=True)
    parser.add_argument("--update", action="store_true", help="write the coverage record")
    args = parser.parse_args()
    for name in ("hc", "oracle", "checker", "runner", "hs"):
        setattr(args, name, getattr(args, name).resolve())
    args.jobs = max(1, int(os.environ.get("HC_CHECK_JOBS", "2")))
    os.environ |= {"HC_HS": str(args.hs), "HC_CHECK": str(args.checker), "HC_ORACLE": str(args.oracle)}
    os.environ.setdefault("HC_CORELIB", str(Path.home() / f".cache/hairy-cairo/cairo-{UPSTREAM_VERSION}/corelib/src"))
    pins = json.loads((ROOT / "docs/spec/class-binding-fixtures.json").read_text())[UPSTREAM_VERSION]
    with tempfile.TemporaryDirectory() as folder:
        work = Path(folder)
        names = [*sorted(pins), "counter", "ledger"]
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            found = dict(zip(names, pool.map(lambda n: unit(args, n, work), names), strict=True))
        record = {"format": "hc-contract-source-coverage/v1", "cairo": UPSTREAM_VERSION,
                  "examples": {n: found[n][0] for n in sorted(pins)}, "own": {n: found[n][0] for n in ("counter", "ledger")}}
        if args.update:
            RECORD.write_text(json.dumps(record, indent=1, sort_keys=True) + "\n")
        require(json.loads(RECORD.read_text()) == record, f"{RECORD.relative_to(ROOT)} is out of date. Run this tool with --update")
        rows = record["examples"].values()
        whole = sum(len(r["accepted"]) == r["entry_points"] for r in rows)
        print(f"example contracts: {sum(len(r['accepted']) for r in rows)} of {sum(r['entry_points'] for r in rows)} entry "
              f"points agree with their source down to CASM, and all of them in {whole} of {len(rows)} contracts")
        print(f"controls: {controls(args, work)} changed contracts and {wrappers(args, work)} changed wrappers are refused")
        print(f"attributes: {left_out(args, work)} sources are refused in which the compiler leaves entry points out")
        for name in RUNS:
            calls, returned, system = runs(args, name, found[name][1], work)
            print(f"{name}: {calls} calls of the class agree with the source, {returned} of them return, with {system} system calls")


if __name__ == "__main__":
    try:
        main()
    except ValueError as error:
        sys.exit(f"error: {error}")
