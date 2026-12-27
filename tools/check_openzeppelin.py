#!/usr/bin/env python3
"""What `transfer`, `approve` and `transfer_from` of the OpenZeppelin ERC20 do, for the CASM of the original and of the
optimized class.

`spec/HairyCairoSpec/Calls/Erc20.lean` has a complete summary of each entry point, and
`checker/HairyCairoChecker/Improve/OpenZeppelin/Erc20.lean` proves that every finished call of the class in
`conformance/openzeppelin-erc20/`, and of every class that `accept` accepts as its successor, runs it. This test has the rest:

* The class is the pinned one, and the statements and selectors in the library are those of the class.
* `hc optimize --contract` changes the class, and `accept` accepts the original and the optimized class. Lean then finds all
  premises of the four theorems for both.
* Broken classes. Each is accepted as its own original, but its paths do not run the summary, and it is no successor of the
  real one. The entry points that the change does not touch still run theirs.
* A comparison with real runs, which proves nothing: the summaries admit the calls that were recorded from the runner of
  cairo-lang 2.22.0 (`conformance/starknet-host/recorded.json`), with Pedersen hashes that are computed here, and refuse
  each of these calls with one thing changed. With `--runner` the original and the optimized class run the calls again.

Usage: python3 -I tools/check_openzeppelin.py HC HC_ORACLE HC_HS HC_CHECK HC_OPT [--runner HOST_RUN] [--keep DIR] [--write]

`--write` writes the generated Lean file and the results again.
"""

from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_property import certify, lean, require, run, statements  # noqa: E402

ROOT = Path(__file__).resolve().parents[1]
FOLDER = ROOT / "conformance/openzeppelin-erc20"
RESULTS = FOLDER / "summaries.json"
RECORDED = ROOT / "conformance/starknet-host/recorded.json"
LITERAL = ROOT / "checker/HairyCairoChecker/Improve/OpenZeppelin/Code.lean"
ENTRIES = {"transfer": "transferCode", "approve": "approveCode", "transfer_from": "transferFromCode",
           "transferFrom": "transferFromCamelCode"}
HEAD = """import HairyCairoChecker.Improve.PathsSound

/-! # The statements of three entry points of the OpenZeppelin ERC20

This file is generated: `python3 -I tools/check_openzeppelin.py ... --write` makes it from the class in
`conformance/openzeppelin-erc20/`. `make test-openzeppelin` compares it with that class.
-/

namespace HairyCairoChecker.Improve.OpenZeppelin

open HairyCairoChecker.Improve.Paths
open HairyCairoSpec.Simulation (Row)

set_option maxRecDepth 2048

"""
TAIL = "\nend HairyCairoChecker.Improve.OpenZeppelin\n"

# The calls that the comparison must have, as (name, what happens).
NEEDED = {("transfer", "returned"), ("transfer", "ERC20: insufficient balance"), ("transfer", "ERC20: transfer to 0"),
          ("approve", "returned"), ("approve", "ERC20: approve to 0"), ("transfer_from", "returned"),
          ("transfer_from", "ERC20: insufficient allowance"), ("transfer_from", "ERC20: insufficient balance"),
          ("transferFrom", "returned, no limit")}


# --- Broken classes ---

def names(sierra: dict) -> dict:
    return {row["id"]["id"]: row["long_id"]["generic_id"] for row in sierra["libfunc_declarations"]}


def turn(sierra: dict, sites: list) -> None:
    """Swap the operands of these subtractions."""
    for site in sites:
        call = sierra["statements"][site]["Invocation"]
        require(names(sierra)[call["libfunc_id"]["id"]] == "u128_overflowing_sub", f"statement {site} is no subtraction")
        call["args"][1:] = reversed(call["args"][1:])


def cut(sierra: dict, first: int, last: int) -> None:
    """Remove statements that nothing jumps into."""
    size = last - first

    def move(place: int) -> int:
        require(not first < place < last, f"statement {place} is still in use")
        return place - size if place >= last else place
    del sierra["statements"][first:last]
    for row in sierra["statements"]:
        for branch in row.get("Invocation", {}).get("branches", []):
            if branch["target"] != "Fallthrough":
                branch["target"]["Statement"] = move(branch["target"]["Statement"])
    for row in sierra["funcs"]:
        row["entry_point"] = move(row["entry_point"])


def any_allowance(sierra: dict) -> None:
    """The caller of `transfer_from` may take more than the allowance, and no less."""
    turn(sierra, [3783, 3797, 3803, 3821])


def wrong_way(sierra: dict) -> None:
    """The balance check and the subtraction take their operands the wrong way round."""
    turn(sierra, [3150, 3164, 3170, 3188])


def silent(sierra: dict) -> None:
    """No event. The keys and the data are dropped, and the branch for a failed system call goes."""
    rows = sierra["statements"]
    emit = rows[4789]["Invocation"]
    require(names(sierra)[emit["libfunc_id"]["id"]] == "emit_event_syscall", "statement 4789 emits no event")
    gas, system = (branch["id"] for branch in emit["branches"][0]["results"])
    drop, store = rows[4784]["Invocation"], rows[4791]["Invocation"]
    require([names(sierra)[call["libfunc_id"]["id"]] for call in (drop, store)] == ["drop", "store_temp"], "other statements")
    keys, data = (rows[site]["Invocation"]["args"][0] for site in (4783, 4785))

    def with_args(call: dict, *args: dict) -> dict:
        return {"Invocation": dict(call, args=list(args))}
    rows[4783:4785] = [with_args(drop, keys), with_args(drop, data)]
    rows[4791] = with_args(store, emit["args"][0])
    require(rows[4797]["Invocation"]["args"][0]["id"] == system and store["args"][0]["id"] == gas, "other results")
    rows[4797] = with_args(rows[4797]["Invocation"], emit["args"][1])
    cut(sierra, 4800, 4809)
    cut(sierra, 4785, 4791)


# Each with the entry points that it breaks.
BROKEN = {
    "allowance": (any_allowance, {"transfer_from", "transferFrom"}),
    "subtraction": (wrong_way, {"transfer", "transfer_from", "transferFrom"}),
    "event": (silent, set(ENTRIES)),
}


# --- Recorded calls ---

P = 2**251 + 17 * 2**192 + 1
POINTS = [(int(x, 16), int(y, 16)) for x, y in (
    ("49ee3eba8c1600700ee1b87eb599f16716b0b1022947733551fde4050ca6804",
     "3ca0cfe4b3bc6ddf346d49d06ea0ed34e621062c0e056c1d0405d266e10268a"),
    ("234287dcbaffe7f969c748655fca9e58fa8120b6d56eb0c1080d17957ebe47b",
     "3b056f100f96fb21e889527d41f4e39940135dd7a6c94cc6ed0268ee89e5615"),
    ("4fa56f376c83db33f9dab2656558f3399099ec1de5e3018b7a6932dba8aa378",
     "3fa0984c931c9e38113e0c0e47e4401562761f92a7a23b45168f4e80ff5b54d"),
    ("4ba4cc166be8dec764910f75b45f74b40c690c74709e90f3aa372f0bd2d6997",
     "40301cf5c1751f4b971e46c4ede85fcac5c59a5ce5ae7c48151f27b24b219c"),
    ("54302dcb0e6cc1c6e44cca8f61a63bb2ca65048d53fb325d36ff12c49a58202",
     "1b77b3e37d13504b348046268d8ae25ce98ad783c25561a879dcc77e99c2426"))]


def add(p: tuple, q: tuple) -> tuple:
    if p == q:
        slope = (3 * p[0] * p[0] + 1) * pow(2 * p[1], -1, P)
    else:
        slope = (q[1] - p[1]) * pow(q[0] - p[0], -1, P)
    x = (slope * slope - p[0] - q[0]) % P
    return x, (slope * (p[0] - x) - p[1]) % P


def pedersen(a: int, b: int) -> int:
    """The Pedersen hash of Starknet. Only the comparison uses it."""
    total = POINTS[0]
    for word, low, high in ((a, 1, 2), (b, 3, 4)):
        for start, count, point in ((0, 248, POINTS[low]), (248, 4, POINTS[high])):
            for bit in range(count):
                if word >> start + bit & 1:
                    total = add(total, point)
                point = add(point, point)
    return total[0]


def name_word(text: str) -> int:
    return int.from_bytes(text.encode(), "big")


def exchanges(row: dict) -> list:
    """The requests of a recorded call. Of the execution info only the caller, the contract and the selector stay, which is
    what the format has."""
    return [[name, args, flag, [data[10]] if name == "GetExecutionInfo" else data]
            for name, _, args, _, flag, data in row["calls"]]


def recorded_calls(recorded: dict, selectors: dict, balances: int, allowances: int) -> dict:
    """The calls of the four entry points in the recording of the token, with the hashes for their cells."""
    [spec], [seen] = recorded["specs"], recorded["seen"]
    calls, hashes = [], {}

    def need(a: int, b: int) -> int:
        return hashes.setdefault((a, b), pedersen(a, b))
    for step, row in zip(spec["steps"], seen["steps"], strict=True):
        name = selectors.get(step["entry"])
        if name is None:
            continue
        data = [int(x) for x in step["calldata"]]
        caller = int(step["caller"])
        people = [caller, data[0]] if name in ("transfer", "approve") else data[:2]
        for who in people:
            need(balances, who)
        owner, spender = (caller, data[0]) if name == "approve" else (data[0], caller)
        need(need(allowances, owner), spender)
        calls.append(dict(name=name, calldata=step["calldata"], exchanges=exchanges(row), ending=row["ending"], data=row["data"]))
    return dict(calls=calls, pedersen=[[str(a), str(b), str(h)] for (a, b), h in hashes.items()])


def with_names(cls: Path, sierra: Path, out: Path) -> Path:
    """The same class with names for its types, because the runner finds the result of an entry point by the name of its type. The
    names are only labels: the last result of an entry point is the `PanicResult`, and the others get their number."""
    data, program = json.loads(cls.read_text()), json.loads(sierra.read_text())
    entries = {row["function_idx"] for rows in data["entry_points_by_type"].values() for row in rows}
    wrappers = {row["signature"]["ret_types"][-1]["id"] for i, row in enumerate(program["funcs"]) if i in entries}
    data["sierra_program_debug_info"] = dict(type_names=[
        [row["id"]["id"], f"core::panics::PanicResult::<{i}>" if row["id"]["id"] in wrappers else f"type_{i}"]
        for i, row in enumerate(program["type_declarations"])], libfunc_names=[], user_func_names=[])
    out.write_text(json.dumps(data))
    return out


def outcome(call: dict) -> str:
    if call["ending"] == "returned":
        writes = sum(name == "StorageWrite" for name, *_ in call["exchanges"])
        no_limit = call["name"].startswith("transfer") and call["name"] != "transfer" and writes == 4
        return "returned, no limit" if no_limit else "returned"
    [word] = call["data"]
    return int(word).to_bytes(31, "big").lstrip(b"\0").decode()


def compare(options: argparse.Namespace, env: dict, work: Path, manifest: dict, classes: dict) -> dict:
    recorded = json.loads(RECORDED.read_text())["erc20"]
    require(recorded["artifact"] in [row["class_sha256"] for row in manifest["same_program"]],
            "the recording is of another class")
    if options.runner:
        from check_starknet_host import record_erc20
        from starknet_host_script import Runner
        (work / "runner").mkdir()
        os.environ.setdefault("HC_CORELIB", str(Path.home() / ".cache/hairy-cairo/cairo-2.22.0/corelib/src"))
        for name, path in classes.items():
            named = with_names(path, work / name / "sierra.json", work / f"runner/{name}.contract_class.json")
            fresh = record_erc20(Runner(options.runner.resolve(), work / "runner"), named)
            for a, b in zip(fresh["seen"][0]["steps"], recorded["seen"][0]["steps"], strict=True):
                require((exchanges(a), a["ending"], a["data"]) == (exchanges(b), b["ending"], b["data"]),
                        f"a call of the {name} class differs from the recording")
        print(f"the runner gives the same {len(recorded['seen'][0]['steps'])} calls for the original and the optimized class")
    selectors = {str(int(row["selector"], 16)): row["name"] for row in manifest["class"]["entry_points"]
                 if row["name"] in ENTRIES}
    text = (ROOT / "spec/HairyCairoSpec/Calls/Erc20.lean").read_text()

    def constant(name: str) -> int:
        return int(text.split(f"def {name} : Word := ", 1)[1].split()[0], 16)
    for name, variable in (("balancesName", "ERC20_balances"), ("allowancesName", "ERC20_allowances"),
                           ("transferName", "Transfer"), ("approvalName", "Approval")):
        found = int(run([options.oracle, "storage-base", variable], env))
        require(constant(name) == found, f"{name} is not the selector of {variable}")
    calls = recorded_calls(recorded, selectors, constant("balancesName"), constant("allowancesName"))
    file = work / "calls.json"
    file.write_text(json.dumps(calls))
    rows = [json.loads(line) for line in lean("check_openzeppelin.lean", "calls", file, env=env).splitlines()]
    seen, wrong = {}, 0
    for call, row in zip(calls["calls"], rows, strict=True):
        require(row["admitted"], f"the summary does not admit a recorded call of {call['name']}: {outcome(call)}")
        require(row["changed"] > 0 and row["changed_admitted"] == 0, f"the summary admits a changed call of {call['name']}")
        wrong += row["changed"]
        key = f"{call['name']}: {outcome(call)}"
        seen[key] = seen.get(key, 0) + 1
    missing = {f"{name}: {what}" for name, what in NEEDED} - set(seen)
    require(not missing, f"the recording has no {sorted(missing)}")
    return dict(calls=dict(sorted(seen.items())), changed_calls_refused=wrong)


# --- The test ---

def premises(folders: list, env: dict) -> list:
    return [json.loads(line) for line in lean("check_openzeppelin.lean", "premises", *folders, env=env).splitlines()]


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    for name in ("hc", "oracle", "hs", "check", "opt"):
        parser.add_argument(name, type=lambda text: str(Path(text).resolve()))
    parser.add_argument("--runner", type=Path)
    parser.add_argument("--keep", type=Path)
    parser.add_argument("--write", action="store_true")
    options = parser.parse_args()
    env = dict(os.environ, HC_ORACLE=options.oracle, HC_HS=options.hs, HC_CHECK=options.check, HC_OPT=options.opt)
    with tempfile.TemporaryDirectory(prefix="hc-openzeppelin.") as scratch:
        work = Path(scratch)
        if options.keep:
            options.keep.mkdir(parents=True)
            work = options.keep.resolve()
        test(options, env, work)


def test(options: argparse.Namespace, env: dict, work: Path) -> None:
    hc, old = options.hc, FOLDER / "class.json"
    manifest = json.loads((FOLDER / "manifest.json").read_text())
    run([sys.executable, "-I", ROOT / "tools/oz_erc20.py", "--oracle", options.oracle], env)

    same = certify(hc, old, old, work / "original", env)
    points = {row["name"]: row for row in manifest["class"]["entry_points"] if row["name"] in ENTRIES}
    require(set(points) == set(ENTRIES), "the manifest does not have the four entry points")
    if options.write:
        parts = [lean("write_excerpt.lean", literal, str(points[name]["function"]), same, name, env=env)
                 for name, literal in ENTRIES.items()]
        LITERAL.write_text(HEAD + "\n".join(parts) + TAIL)
        print(f"wrote {LITERAL.relative_to(ROOT)}")
        run(["lake", "build", "HairyCairoChecker.Improve.OpenZeppelin.Erc20"], env, ROOT / "checker")
    proofs = (LITERAL.parent / "Erc20.lean").read_text()
    for row in points.values():
        require(hex(int(row["selector"], 16)) in proofs, f"the library has another selector for {row['name']}")

    run([hc, "optimize", "--contract", old, "-o", work / "bundle"], env)
    new = work / "optimized.contract_class.json"
    run([options.oracle, "class-repack", "--pass-gas", "--compute", old, work / "bundle/program.sierra.json", "-o", new], env)
    better = certify(hc, new, old, work / "optimized", env)
    before, after = (json.loads((better / name).read_text()) for name in ("original.sierra.json", "sierra.json"))
    changes = sorted(name for name, row in points.items()
                     if statements(before, row["function"]) != statements(after, row["function"]))
    require("transfer" in changes and "transfer_from" in changes, "the optimizer changed too little for this test")

    folders = [same, better]
    for name, (change, _) in BROKEN.items():
        sierra = json.loads(json.dumps(before))
        change(sierra)
        program, bad = work / f"{name}.sierra.json", work / f"{name}.contract_class.json"
        program.write_text(json.dumps(sierra))
        run([options.oracle, "class-repack", old, program, "-o", bad], env)
        folders.append(certify(hc, bad, bad, work / name, env))
        # The files of the broken class with the real one as its predecessor.
        mixed = work / f"{name}-mixed"
        mixed.mkdir()
        for file in ("sierra.json", "costs.json", "signatures.json", "casm.json", "cert.json", "class-entries.json"):
            (mixed / file).write_bytes((folders[-1] / file).read_bytes())
        for file in ("original.sierra.json", "original.costs.json"):
            (mixed / file).write_bytes((same / file).read_bytes())
        folders.append(mixed)

    first, second, *broken = premises(folders, env)
    paths = {entry: row["paths"] for entry, row in first["points"].items()}
    good = {entry: dict(reads=True, leads=True, covered=True, paths=paths[entry], proved=True) for entry in ENTRIES}
    for name, found in (("original", first), ("optimized", second)):
        require(found["accepted"] and all(paths.values()) and found["points"] == good, f"{name}: {found}")
    controls = {}
    for (name, (_, hit)), own, mixed in zip(BROKEN.items(), broken[::2], broken[1::2], strict=True):
        require(own["accepted"], f"the class with another {name} is not accepted as its own original: {own}")
        refused = {entry for entry, row in own["points"].items() if not row["covered"]}
        # Without this a class could be refused only because its paths cannot be listed.
        require(all(row["paths"] for row in own["points"].values()), f"no list of paths for the class with another {name}")
        require(refused == hit, f"the class with another {name}: the summaries refuse {sorted(refused)}")
        require(not any(own["points"][entry]["proved"] for entry in hit), f"a theorem holds for the class with another {name}")
        require(not mixed["accepted"], f"the class with another {name} is a successor of the real one")
        controls[name] = dict(refused=sorted(refused), as_successor=mixed["error"])

    results = dict(
        format="hc-openzeppelin-summaries/v1",
        about="What tools/check_openzeppelin.py found. `proved_for` is proved in Lean from premises that compiled Lean "
              "checked, `controls` are classes that must be refused, and `compared` is a comparison with recorded runs.",
        proved_for=dict(original=sorted(ENTRIES), optimized=sorted(ENTRIES), changed_by_the_optimizer=changes),
        paths_of_the_original=paths,
        controls=controls,
        compared=compare(options, env, work, manifest, dict(original=old, optimized=new)))
    if options.write:
        RESULTS.write_text(json.dumps(results, indent=1) + "\n")
        print(f"wrote {RESULTS.relative_to(ROOT)}")
    require(json.loads(RESULTS.read_text()) == results, f"other results than in {RESULTS.relative_to(ROOT)}: {results}")
    print(f"the summaries of {', '.join(ENTRIES)} hold for the CASM of the original and of the optimized class; "
          f"{len(controls)} broken classes are refused; {sum(results['compared']['calls'].values())} recorded calls agree")


if __name__ == "__main__":
    main()
