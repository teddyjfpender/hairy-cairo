"""Cross-check the proved initial gas decisions with both testing runners."""
from __future__ import annotations

import json

from _common import UPSTREAM_VERSION, sha256_file
from check_class_binding import REPO, decode, require, run, same
from contract_coverage import COUNTS, PAIRS

RECORD = REPO / "conformance/contract-initial-gas.json"
CHARGE = 10000
OUT_OF_GAS = [str(int.from_bytes(b"Out of gas", "big"))]
SYSCALL_OUT_OF_GAS = [str(int.from_bytes(b"Syscall out of gas", "big"))]


def later_gas_panics(entries):
    """Count exact panic payloads after a funded first withdrawal."""
    withdrawal = syscall = 0
    for entry in entries:
        obs = entry["at"]
        if obs["status"] == "panic":
            withdrawal += obs["values"] == OUT_OF_GAS
            syscall += obs["values"] == SYSCALL_OUT_OF_GAS
    return withdrawal, syscall


def withdrawal_plan(oracle, job):
    """Bind the compiler's independent metadata to the exact Sierra invocation."""
    name, _, path, original, inputs, _ = job
    sierra = inputs / "input.sierra.json"
    program = decode(sierra.read_bytes())
    meta = inputs / "withdrawals.json"
    run(oracle, "gas-meta", sierra, "--entry-costs", inputs / "input.entries.json", "-o", meta)
    gas = decode(meta.read_bytes())
    same((gas["format"], gas["sierra_sha256"], gas["upstream"]),
         ("hc-meta/gas/v1", sha256_file(sierra), f"cairo-lang-{UPSTREAM_VERSION}"), f"{name} gas inputs")
    constants = {row["statement"]: row["amount"] for row in gas["gas"]}
    tokens = {row["statement"]: row["usages"] for row in gas.get("token_usages", [])}
    same((len(constants), len(tokens)), (len(gas["gas"]), len(gas.get("token_usages", []))),
         f"{name} duplicate charges")
    source = decode(original.read_bytes())["entry_points_by_type"]
    functions = {(kind, str(int(row["selector"], 16))): program["funcs"][row["function_idx"]]
                 for kind, entries in source.items() for row in entries}
    types = {o["id"]["id"]: o["long_id"]["generic_id"] for o in program["type_declarations"]}
    libfuncs = {o["id"]["id"]: o["long_id"] for o in program["libfunc_declarations"]}
    same((len(types), len(libfuncs)), (len(program["type_declarations"]), len(program["libfunc_declarations"])),
         f"{name} ambiguous declaration")

    def operation(index):
        invocation = program["statements"][index]["Invocation"]
        return libfuncs[invocation["libfunc_id"]["id"]], invocation

    plan = decode(path.read_bytes())
    for entry in plan["dispatch"]:
        fun = functions[entry["kind"], entry["selector"]]
        start = fun["entry_point"]
        i = start
        prefix = []
        while i - start < 3 and operation(i)[0]["generic_id"] != "withdraw_gas":
            decl, call = operation(i)
            prefix.append(decl["generic_id"])
            same((call["args"], [b["target"] for b in call["branches"]]), ([], ["Fallthrough"]),
                 f"{name} nontrivial prefix at {i}")
            i += 1
        require(prefix in ([], ["revoke_ap_tracking"], ["alloc_local", "finalize_locals", "revoke_ap_tracking"]),
                f"{name} unsupported prefix at {start}")
        decl, call = operation(i)
        same(decl, {"generic_id": "withdraw_gas", "generic_args": []}, f"{name} withdrawal at {i}")
        params = {p["id"]["id"]: types[p["ty"]["id"]] for p in fun["params"]}
        same([params[x["id"]] for x in call["args"]], ["RangeCheck", "GasBuiltin"], f"{name} gas inputs at {i}")
        high, low = call["branches"]
        target = low["target"]["Statement"]
        same((high["target"], len(high["results"]), len(low["results"]),
              operation(i+1)[0]["generic_id"], operation(target)[0]["generic_id"]),
             ("Fallthrough", 2, 2, "branch_align", "branch_align"), f"{name} gas branches at {i}")
        entry["quote"] = dict(base=constants[i], counts=tokens.get(i, [0]*7))
        entry["withdrawal"] = i
    target = path.with_name("withdrawals.json")
    target.write_text(json.dumps({k: plan[k] for k in ("dispatch", "hints", "words")}))
    return target


def boundary_plan(job, gates):
    name, _, path, original, inputs, stock = job
    plan = decode(path.read_bytes())
    dispatch = [(d["selector"], d["offset"]) for d in plan["dispatch"]]
    same([(g["selector"], g["offset"]) for g in gates], dispatch, f"{name} price dispatch")
    methods = {(c["selector"], c["offset"]): c for c in plan["calls"]}
    require(len(methods) == len(gates), f"{name} ambiguous gas probe")
    rows, calls = [], []
    for gate in gates:
        key = gate["selector"], gate["offset"]
        method = methods[key]
        cutoff = CHARGE + gate["cost"]
        for budget in (cutoff-1, cutoff):
            # Below the precharge no call can enter CASM.
            if budget < CHARGE:
                continue
            call = dict(name=method["name"], address=77, caller=9, calldata=["0"]*32,
                        status="panic", gas=budget)
            calls.append(call)
            rows.append(dict(call, controls=True, check_gas_branch=True,
                             **{k: method[k] for k in ("kind", "selector", "offset", "builtins")}))
    target = path.with_name("initial-gas.json")
    # No constructor or application history is being tested here.
    target.write_text(json.dumps({k: plan[k] for k in ("dispatch", "hints", "words")} | {"calls": rows}))
    return name, calls, target, original, inputs, stock


def report(jobs, recognized, replays, compare, reference, vm_pin):
    record = {}
    total = dynamic = probes = steps = 0
    for job, gates, line in zip(jobs, recognized, replays, strict=True):
        name, calls, path, original, inputs, stock = job
        vm = decode(line.encode())
        compare(calls, reference(*job[1:]), vm, fixture_rules=False)
        rows = decode(path.read_bytes())["calls"]
        idx = 0
        results = []
        for gate in gates:
            same(any(gate["tokens"]), gate["uses_prices"], f"{name} priced withdrawal shape")
            method = rows[idx]
            cutoff = CHARGE + gate["cost"]
            row = dict(gate, name=method["name"], kind=method["kind"], initial_budget=cutoff)
            for budget, tag in ((cutoff-1, "below"), (cutoff, "at")):
                if budget < CHARGE:
                    continue
                obs = vm[idx]
                same((rows[idx]["selector"], rows[idx]["offset"], rows[idx]["gas"]),
                     (gate["selector"], gate["offset"], budget), f"{name} threshold binding")
                if tag == "below":
                    same((obs["status"], obs["values"], obs["gas_counter"], obs["effects"]),
                         ("panic", OUT_OF_GAS, budget-CHARGE, []), f"{name} initial withdrawal")
                row[tag] = {k: obs[k] for k in ("steps", "gas_counter", "status", "values", "range_check")}
                row[tag]["effects"] = len(obs["effects"])
                idx += 1
                steps += obs["steps"]
            total += 1
            dynamic += int(gate["uses_prices"])
            results.append(row)
        same(idx, len(vm), f"{name} unexpected boundary calls")
        probes += idx
        record[name] = dict(class_sha256=sha256_file(original), runner_image_sha256=sha256_file(stock),
                            gas_metadata_sha256=sha256_file(inputs / "withdrawals.json"), entries=results)
    same((len(record), total, dynamic, probes), (*COUNTS, 48, 225), "initial gas coverage")
    withdrawal, syscall = later_gas_panics(row for cls in record.values() for row in cls["entries"])
    print(f"initial gas — {total} entries, {dynamic} computed costs, {probes} matched calls, "
          f"{steps} steps. Later panics with Out of gas = {withdrawal}, Syscall out of gas = {syscall}")
    return dict(format="hc-initial-gas/v1", vm_source_sha256=vm_pin, cairo=UPSTREAM_VERSION,
                class_pins_sha256=sha256_file(PAIRS), precharge=CHARGE,
                first_decisions=total, boundary_calls=probes, class_steps=steps, classes=record)


def proxy_boundaries(args, jobs, run, compare, reference):
    """Separate the first withdrawal, the storage charge and a later library failure."""
    _, _, path, original, inputs, stock = next(j for j in jobs if j[0] == "proxy__proxy")
    plan = decode(path.read_bytes())
    methods = {row["name"]: row for row in plan["calls"]}
    # Budget, class steps, remaining gas and the exact ordered syscall kinds.
    reads = [
        (24229, 21, 14229, []), (24230, 20, 0, ["StorageRead"]), (29229, 20, 4999, ["StorageRead"]),
        (29230, 40, 0, ["StorageRead", "LibraryCall"]), (29231, 40, 1, ["StorageRead", "LibraryCall"]),
    ]
    writes = [
        (13879, 20, 3879, []), (13880, 35, 0, ["StorageWrite"]), (18879, 35, 4999, ["StorageWrite"]),
        (18880, 37, 0, ["StorageWrite"]), (18881, 37, 1, ["StorageWrite"]),
    ]
    calls, rows = [], []
    cases = [("get_counter", *case) for case in reads] + [("constructor", *case) for case in writes]
    for name, budget, *_ in cases:
        write = name == "constructor"
        method = methods[name]
        outcome = {"expect": []} if write and budget >= 18880 else {"status": "panic"}
        call = dict(name=name, address=77, caller=9, calldata=["9"] if write else [], gas=budget, **outcome)
        calls.append(call)
        rows.append(dict(call, controls=True, check_gas_branch=True,
                         **{k: method[k] for k in ("kind", "selector", "offset", "builtins")}))
    target = path.with_name("storage-gas.json")
    target.write_text(json.dumps({k: plan[k] for k in ("dispatch", "hints", "words")} | {"calls": rows}))
    [line] = run([target])
    vm = decode(line.encode())
    compare(calls, reference(args, calls, target, original, inputs, stock), vm, fixture_rules=False)
    for (name, budget, count, left, ops), obs in zip(cases, vm, strict=True):
        where = f"proxy {name} gas {budget}"
        same((obs["steps"], obs["gas_counter"]), (count, left), where)
        same([row[0] for row in obs["effects"]], ops, where)
        if obs["status"] == "panic":
            same(obs["values"], SYSCALL_OUT_OF_GAS if ops else OUT_OF_GAS, where)
        if ops:
            effect = obs["effects"][0]
            gas = budget - (13880 if effect[0] == "StorageWrite" else 24230)
            same(int(effect[1]), gas, where)
            if gas < 5000:
                same(effect[-3:], [str(gas), "1", SYSCALL_OUT_OF_GAS], where)
            elif effect[0] == "StorageWrite":
                same(effect[-3:], ["9", str(gas-5000), "0"], where)
            else:
                same(effect[-3:], [str(gas-5000), "0", "0"], where)
    print("proxy — 10 matched calls across the read and write gas boundaries")


def counter_boundaries(args, jobs, run, compare, reference):
    """Real constructor, late syscall failures, commit and rollback readbacks."""
    _, _, path, original, inputs, stock = next(
        j for j in jobs if j[0] == "new_syntax_test_contract__counter_contract")
    plan = decode(path.read_bytes())
    methods = {q["name"]: q for q in plan["calls"]}
    default = 1 << 40
    calls = []
    rows = []

    def add(name, calldata, gas=default, expected=None):
        method = methods[name]
        call = dict(name=name, address=77, caller=9, calldata=calldata, gas=gas)
        call.update({"status": "panic"} if expected is None else {"expect": expected})
        calls.append(call)
        rows.append(dict(call, controls=True, check_gas_branch=True,
                         **{k: method[k] for k in ("kind", "selector", "offset", "builtins")}))

    decreases = [68399, 68400, 129399, 129400, 129401, default]
    increases = [48990, 49989, 49990]
    add("constructor", ["7", "42"], expected=[])
    for gas in decreases:
        add("decrease_counter", ["1"], gas)
        add("get_counter", [], expected=["7"])
    for gas in increases:
        add("increase_counter", ["1"], gas, [] if gas == 49990 else None)
        add("get_counter", [], expected=["8" if gas == 49990 else "7"])

    target = path.with_name("empty-deployments.json")
    trial = {k: plan[k] for k in ("dispatch", "hints", "words")}
    target.write_text(json.dumps(dict(trial, empty_deployments=True, calls=rows)))
    [line] = run([target])
    vm = decode(line.encode())
    rust = reference(args, calls, target, original, inputs, stock, empty_deployments=True)
    compare(calls, rust, vm, fixture_rules=False)
    for row, ref in zip(vm, rust, strict=True):
        require(row["empty_deployments"] is True and row["committed"] is ref["committed"]
                and row["committed"] is (row["status"] == "success"), "wrong deployment map or commit")

    missing = [str(int.from_bytes(s, "big")) for s in (b"CONTRACT_NOT_DEPLOYED", b"ENTRYPOINT_FAILED")]
    for gas, obs in zip(decreases + increases, vm[1::2], strict=True):
        where = f"counter {gas} gas"
        if gas in decreases:
            entered = gas >= 68400
            names = ["StorageRead", "CallContract"] if entered else ["StorageRead"]
            steps = 63 if entered else 43
            left = gas - (63400 if not entered else 68400 if gas < 129400 else 129400)
            words = SYSCALL_OUT_OF_GAS if gas < 129400 else missing
            if entered:
                effect = obs["effects"][-1]
                same((effect[1:3], effect[4:]), ([str(gas-68400), "42"], [[], str(left), "1", words, None]), where)
        else:
            names = ["StorageRead", "StorageWrite", "EmitEvent"]
            ok = gas == 49990
            steps, left, words = (88, 10, []) if ok else (87, gas-48990, SYSCALL_OUT_OF_GAS)
            same(obs["effects"][1][4], "8", where)
            same(obs["effects"][2][3:], [["1"], "0", "0"] if ok else [["1"], str(left), "1", words], where)
        same([e[0] for e in obs["effects"]], names, where)
        same((obs["steps"], obs["gas_counter"], obs["values"]), (steps, left, words), where)
    print(f"counter — {len(rows)} matched calls, including undeployed calls and failed event rollback")


def check(args, jobs, run, compare, reference, vm_pin):
    lines = run(["--initial-gas", *(withdrawal_plan(args.oracle, j) for j in jobs)])
    recognized = [decode(line.encode()) for line in lines]
    boundaries = [boundary_plan(job, gates) for job, gates in zip(jobs, recognized, strict=True)]
    replay = run([j[2] for j in boundaries])
    result = report(boundaries, recognized, replay, compare,
                    lambda *job: reference(args, *job), vm_pin)
    proxy_boundaries(args, jobs, run, compare, reference)
    counter_boundaries(args, jobs, run, compare, reference)
    if args.write:
        RECORD.write_text(json.dumps(result, sort_keys=True, indent=1) + "\n")
    else:
        same(result, decode(RECORD.read_bytes()), "initial gas decisions changed, review with --write")
