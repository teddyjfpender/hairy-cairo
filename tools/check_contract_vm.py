"""Compare metered calls against Rust cairo-vm and a freshly built Cairo VM Lean.

The plans fix application behaviour independently. Only use original pinned
classes. These are finite regression tests, never whole-class proofs.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
import allowance_scenario  # noqa: E402
import vault_pair  # noqa: E402
from _common import UPSTREAM_VERSION, sha256_file  # noqa: E402
from check_class_binding import REPO, Rejected, abi_selectors, decode, fixture_root, require, run, same  # noqa: E402
from contract_coverage import COUNTS, PAIRS, pair, table  # noqa: E402
from lean_execution import prepare  # noqa: E402

ROOTS = ("CairoVM.Execution.Deduction", "CairoVM.Trace.Soundness", "CairoVM.Builtins.RangeCheck")
VM_PIN = "4809eaf304c78b0c96dd155d9dc1192a923bb2239a37240d6959decb16167a50"
BRIDGE = Path(__file__).with_name("contract_vm.lean")
RECORD = REPO / "conformance/contract-vm.json"
MINIMAL = "minimal_contract__minimal_contract"
COUNTER = "new_syntax_test_contract__counter_contract"
GAS = 1 << 40


def request(name, args=(), expected=(), gas=GAS):
    item = {"name": name, "address": 77, "caller": 9, "calldata": list(map(str, args)), "gas": gas}
    if expected is None:
        item["status"] = "panic"
    else:
        item["expect"] = list(map(str, expected))
    return item


PLANS = {
    MINIMAL: [request("empty"), request("empty", [1], None)],
    COUNTER: [
        request("constructor", [7, 42]), request("get_counter", expected=[7]),
        request("increase_counter", [5]), request("get_counter", expected=[12]),
        request("increase_counter", [2**128 - 1], None), request("get_counter", expected=[12]),
        request("increase_counter", [], None), request("increase_counter", [2**128], None),
        request("increase_counter", [1], None, 10000), request("get_counter", expected=[12]),
    ],
}


def normalise(item):
    if isinstance(item, list):
        return [normalise(x) for x in item]
    if isinstance(item, dict):
        return {k: str(int(v, 16)) if k == "Immediate" else normalise(v) for k, v in item.items()}
    return item


def plan(casm, selectors, calls):
    hints = []
    for pc, items in casm["hints"]:
        for item in items:
            [(kind, args)] = normalise(item).items()
            if kind == "SystemCall":
                op = args["system"]
                if "BinOp" in op:
                    add = op["BinOp"]
                    require(add["op"] == "Add", "system displacement")
                    args = {"base": add["a"], "add": add["b"]["Immediate"]}
                else:
                    args = {"base": op["Deref"], "add": "0"}
            hints.append([pc, {"kind": kind, **args}])
    methods = {}
    for kind, rows in casm["entry_points_by_type"].items():
        for entry in rows:
            name = selectors[kind, entry["selector"]]
            require(name not in methods, "duplicate entry")
            methods[name] = {k: entry[k] for k in ("offset", "builtins")}
            methods[name]["selector"] = str(int(entry["selector"], 16))
    require({q["name"] for q in calls} == methods.keys(), "missing entry in VM plan")
    return {"words": [str(int(w, 16)) for w in casm["bytecode"]], "hints": hints,
            "calls": [dict(row, controls=i == 0, **methods[row["name"]]) for i, row in enumerate(calls)]}


def text_word(text):
    return str(int.from_bytes(text.encode("ascii"), "big"))


def compare(calls, reference, replay, *, fixture_rules=True):
    require(len(calls) == len(reference) == len(replay), "incomplete VM results")
    for i, (q, rust, vm) in enumerate(zip(calls, reference, replay, strict=True)):
        where = f"{q['name']} call {i}"
        if not q.get("probe_status"):
            require(vm["status"] == q.get("status", "success"), f"{where} outcome")
        if "expect" in q:
            require(vm["values"] == q["expect"], f"{where} return contents")
        for key in ("status", "values", "gas_counter", "effects"):
            same(vm[key], rust[key], f"{where} {key} mismatch {vm[key]} vs {rust[key]}")
        require(rust["gas_consumed"] + vm["gas_counter"] == q["gas"], f"{where} gas accounting")
        require(rust["name"] == q["name"] and vm["steps"] == rust["steps"], f"{where} dispatch or steps")
        same(vm["range_check"], rust["builtins"].get("range_check_builtin", 0), f"{where} range checks")
        if not fixture_rules:
            continue
        if q.get("status") == "panic" and q["name"] == "increase_counter":
            reason = ("Out of gas" if q["gas"] == 10000 else
                      "u128_add Overflow" if q["calldata"] == [str(2**128-1)] else
                      "Failed to deserialize param #1")
            same(vm["values"], [text_word(reason)], f"{where} panic payload")
        if q["gas"] == 10000:
            # A wrapper may redeposit gas before rejecting malformed calldata.
            require(not vm["effects"], f"{where} unexpected effect")
        if q["name"] == "increase_counter" and vm["status"] == "success":
            effects = vm["effects"]
            require([e[0] for e in effects] == ["StorageRead", "StorageWrite", "EmitEvent"],
                    f"{where} lost or reordered effect")
            require(effects[2][3] == q["calldata"], f"{where} event data")
            require(effects[0][3] == effects[1][3] and
                    int(effects[0][6]) + int(q["calldata"][0]) == int(effects[1][4]),
                    f"{where} read, increment or write")


def cases(args, root, work):
    """Probe every entry with zero gas after precharge. Also run success and failure sequences."""
    pins = decode(PAIRS.read_bytes())[UPSTREAM_VERSION]
    count = 0
    for name, pin in sorted(pins.items()):
        directory = work / name
        directory.mkdir()
        original, compiled = pair(root, name, pin)
        source = decode(original.read_bytes())
        code = decode(compiled.read_bytes())
        require(table(source).keys() == table(code).keys(), "mismatched dispatch")
        selectors = abi_selectors(args.oracle, directory, source["abi"])
        inputs, stock = directory / "decoded", directory / "stock.json"
        run(args.oracle, "class-inputs", original, "-o", inputs)
        run(args.oracle, "class-casm", original, "-o", stock)
        # Python hints are a historical rendering. Neither interpreter runs them.
        require(decode(stock.read_bytes()) == {k: v for k, v in code.items() if k != "pythonic_hints"},
                f"{name} disagrees with the pinned runner image")
        probes = [request(method, [0]*32, None, 10000) for method in sorted(selectors.values())]
        count += len(probes)
        calls = PLANS.get(name, []) + probes
        local = directory / "plan.json"
        local.write_text(json.dumps(plan(code, selectors, calls)))
        yield name, calls, local, original, inputs, stock
    require((len(pins), count) == COUNTS, "changed VM denominator")


def allowance_cases(args, work):
    for name, directory, original, image in allowance_scenario.sources(work):
        source, code = decode(original.read_bytes()), decode(image.read_bytes())
        require(table(source).keys() == table(code).keys(), "mismatched Scarb dispatch")
        methods = abi_selectors(args.oracle, directory, source["abi"])
        calls = allowance_scenario.scenario(request)
        entry = plan(code, methods, calls)
        layout = allowance_scenario.layout(args.oracle, directory)
        for call in entry["calls"]:
            call["controls"] = True
            if call["name"] == "transfer_from":
                call["spending"] = layout
        local = directory / "plan.json"
        local.write_text(json.dumps(entry))
        inputs, stock = directory / "decoded", directory / "stock.json"
        run(args.oracle, "class-inputs", original, "-o", inputs)
        run(args.oracle, "class-casm", original, "-o", stock)
        same(code, decode(stock.read_bytes()), "Scarb supplied a different compiled class")
        yield name, calls, local, original, inputs, image


def reference(args, calls, local, original, inputs, stock):
    test = local.with_name("scenario.json")
    test.write_text(json.dumps({"include_effects": True, "calls": calls}))
    rust = decode(run(args.runner, "contract", inputs / "input.sierra.json", "--class", original,
                      "--stock", stock, "--entry-costs", inputs / "input.entries.json", "--scenario", test))
    return rust["calls"]


def negative(calls, rust, vm):
    """Disagreement must be observable even if an individual engine still accepts."""
    from copy import deepcopy
    for index, key, replacement in [(2, "effects", vm[2]["effects"][:-1]), (5, "values", ["11"]),
                                    (6, "status", "success"), (1, "gas_counter", 0)]:
        changed = deepcopy(vm)
        changed[index][key] = replacement
        try:
            compare(calls, rust, changed)
        except Rejected:
            continue
        raise ValueError(f"accepted changed {key} at {index}")


def evidence(jobs, lines, get_rust):
    """Collect joint observations only after both interpreters agree on every row."""
    record = {}
    for job, line in zip(jobs, lines, strict=True):
        name, calls, local, original, *_ = job
        vm = decode(line.encode())
        rust = get_rust(*job[1:])
        compare(calls, rust, vm)
        if name == COUNTER:
            negative(calls, rust, vm)
        methods = {q["name"]: q for q in decode(local.read_bytes())["calls"]}
        rows = [dict(obs, name=q["name"], gas=q["gas"], calldata=q["calldata"],
                     offset=methods[q["name"]]["offset"]) for q, obs in zip(calls, vm, strict=True)]
        record[name] = {"class_sha256": sha256_file(original), "observations": rows}
        print(f"{name} — {len(vm)} matched calls, {sum(r['steps'] for r in vm)} checked class instructions")
    probes = sum(len(d["observations"]) for d in record.values()) - sum(map(len, PLANS.values()))
    require((len(record), probes) == COUNTS, "missing differential calls")
    return {"format": "hc-metered-call-tests/v1", "vm_source_sha256": VM_PIN,
            "cairo": UPSTREAM_VERSION, "class_pins_sha256": sha256_file(PAIRS), "classes": record}


def exercise(args, root, work, lean, env):
    jobs = list(cases(args, root, work))
    apps = list(allowance_cases(args, work))
    pair_plan = vault_pair.build(args, work, apps[0], plan, GAS)
    paths = [pair_plan] + [j[2] for j in apps + jobs]
    replay = subprocess.run([lean, "-DwarningAsError=true", "-DautoImplicit=false", "--run", BRIDGE, *paths],
                            env=env, text=True, stdout=subprocess.PIPE, timeout=1800)
    require(replay.returncode == 0, replay.stdout[-2000:])
    paired, *lines = replay.stdout.splitlines()
    settlements = vault_pair.evidence(pair_plan, vault_pair.rust(args, pair_plan.parent), paired, VM_PIN)

    def rust(*job):
        return reference(args, *job)

    results = allowance_scenario.record(apps, lines[:len(apps)], rust, compare, VM_PIN)
    record = evidence(jobs, lines[len(apps):], rust)
    allowance_scenario.verify(results, args.write)
    vault_pair.verify(settlements, args.write)
    if args.write:
        RECORD.write_text(json.dumps(record, sort_keys=True, indent=1) + "\n")
    else:
        same(record, decode(RECORD.read_bytes()), "VM observations changed, review with --write")


def build_abi(lean, env, work):
    for module in ("CallABI", "CallJournal", "Spending"):
        src = Path(f"HairyCairoSpec/Host/{module}.lean")
        target = work / src.with_suffix(".olean")
        target.parent.mkdir(parents=True, exist_ok=True)
        subprocess.run([lean, "-DwarningAsError=true", "-DautoImplicit=false", "-o", target, src],
                       cwd=REPO / "spec", env=env, check=True, timeout=300)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("vm-root", "oracle", "runner"):
        parser.add_argument(f"--{arg}", required=True, type=Path)
    parser.add_argument("--write", action="store_true", help="record agreed observations")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="hc-calls-") as tmp:
        work = Path(tmp)
        lean, env = prepare(args.vm_root.resolve(), work, ROOTS, VM_PIN)
        build_abi(lean, env, work)
        exercise(args, fixture_root(UPSTREAM_VERSION), work, lean, env)


if __name__ == "__main__":
    main()
