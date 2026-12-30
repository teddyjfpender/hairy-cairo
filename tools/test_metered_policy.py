"""Run the original 2.22.0 counter with two actual one-bit policies.

Use Scarb 2.22.0, the oracle and O2 runner from make test-contract-vm,
and the same prepared VM tree as tools/test_metered_counter.py. Two
negative classes must also execute as valid VM pairs.
"""
import argparse
import json
import subprocess
import sys
import tempfile
from copy import deepcopy
from hashlib import sha256
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import test_metered_counter as counter  # noqa: E402
import check_counter_reader as reader  # noqa: E402
from _common import upstream_crate  # noqa: E402
from metered_instance import audit  # noqa: E402
from check_class_binding import Rejected, decode, fixture_root, require, run, same  # noqa: E402

CASES = [(v, x, gas) for v, x in [(7, 2), (7, 8), (0, 0), (2**128-1, 2**128-1)]
         for gas in [129400, 130869, 130870, 131869, 131870, 2**64-1]]
SELECTOR = 111544887057963339087585932406486273909854462006621624506100316242821434072
MODULES = counter.MODULES[:counter.MODULES.index("MeteredCounterDecreaseProgress")+1] + tuple(
    f"MeteredCounterPolicy{x}" for x in (
        "Contract", "Stored", "Edge", "Balance", "Emit", "Reply", "Exit", "Underflow", "Abort",
        "Result", "Subtract", "Event", "Core", "Pair", "Plan", "Failure", "Control",
        "Stage", "Frame", "Host", "Journal", "Child", "LinkedWalk", "DeniedWalk", "ShortWalk",
        "DebitWalk", "EndWalk", "CPU", "Progress"))
TYPES = {"allow": ("bool", "true"), "deny": ("bool", "false"),
         "malformed": ("felt252", "2"), "blocked": ("bool", "core::panic_with_felt252('blocked')")}


def compile_policies(scarb, directory):
    version = run(scarb, "--version").decode().splitlines()
    require(version[0].startswith("scarb 2.22.0 ") and version[1].startswith("cairo: 2.22.0 "),
            "use Scarb with Cairo 2.22.0")
    manifest = directory / "Scarb.toml"
    manifest.write_text("""[package]
name = "policy"
version = "0.1.0"
edition = "2024_07"

[dependencies]
starknet = "2.22.0"

[[target.starknet-contract]]
sierra = true
casm = true
""")
    (directory / "src").mkdir()
    (directory / "src/lib.cairo").write_text("\n".join(f"""
#[starknet::contract]
mod {name} {{
    #[storage]
    struct Storage {{}}

    #[external(v0)]
    fn decrease_allowed(self: @ContractState) -> {kind} {{ {body} }}
}}
""" for name, (kind, body) in TYPES.items()))
    run(scarb, "--offline", "--manifest-path", manifest, "build")
    return directory / "target/dev"


def binding(address, cls, stock):
    return dict(address=address, class_sha256=sha256(cls.read_bytes()).hexdigest(),
                stock_sha256=sha256(stock.read_bytes()).hexdigest())


def peer(args, target, name, directory):
    cls = target / f"policy_{name}.contract_class.json"
    stock = target / f"policy_{name}.compiled_contract_class.json"
    data, code = decode(cls.read_bytes()), decode(stock.read_bytes())
    expected_type = "core::" + TYPES[name][0]
    same([x for x in data["abi"] if x["type"] == "function"],
         [dict(type="function", name="decrease_allowed", inputs=[], outputs=[dict(type=expected_type)],
               state_mutability="view")], name + " ABI")
    same(data["entry_points_by_type"], dict(CONSTRUCTOR=[], L1_HANDLER=[],
         EXTERNAL=[dict(selector=hex(SELECTOR), function_idx=0)]), name + " Sierra dispatch")
    same(code["entry_points_by_type"], dict(CONSTRUCTOR=[], L1_HANDLER=[],
         EXTERNAL=[dict(selector=hex(SELECTOR), offset=0, builtins=["range_check"])]), name + " CASM entry")
    same(code["compiler_version"], "2.22.0", name + " compiler")
    require("SystemCall" not in json.dumps(code["hints"]), name + " unexpected syscall")
    rebuilt = directory / f"{name}.json"
    run(args.oracle, "class-casm", cls, "-o", rebuilt)
    same(decode(rebuilt.read_bytes()), code, name + " fresh lowering")
    contract = {**binding(42, cls, stock), "class": str(cls), "stock": str(stock)}
    image = dict(name=name, selector=str(SELECTOR), pc=0, code=[int(x, 16) for x in code["bytecode"]])
    return contract, image


def receipt(call, calldata, budget, frame):
    require(call["status"] in {"success", "panic"}, "unrecognized frame result")
    ctx = call["execution_context"]
    observed = dict(caller=ctx["caller_address"], address=ctx["contract_address"],
                    selector=ctx["entry_point_selector"], calldata=calldata,
                    gas=budget, left=call["gas_counter"], panic=call["status"] == "panic",
                    values=call["values"], effects=call["effects"])
    same(call["gas_consumed"] + observed["left"], budget, "entry budget and refund")
    same(frame["status"], call["status"], "resource frame status")
    same(frame["address"], observed["address"], "resource frame address")
    same(frame["selector"], observed["selector"], "resource frame selector")
    if not frame["path"]:
        same(frame["inclusive"], {k: call[k] for k in ("steps", "builtins", "memory_holes")},
             "inclusive root resources")
    local = frame["exclusive"]
    observed["steps"] = local["steps"]
    observed["range"] = [local["builtins"]["range_check_builtin"]]
    return observed


# On the allow path the fourth call commits a debit of seven. Applying
# the fifth call to the old balance would turn an underflow into success.
CHAIN = [(9, 2, 129400), (3, 2, 130870), (7, 7, 131869),
         (5, 7, 131870), (9, 1, 131870), (2, 0, 131870)]


def paired(row, resources, index, amount, budget):
    frames = [r for r in resources if r["call_index"] == index]
    same([r["path"] for r in frames], [[], [0]], "one actual child")
    same([row["committed"], frames[0]["committed"], frames[1]["committed"]],
         [row["status"] == "success"]*3, "atomic settlement")
    same(frames[1]["inclusive"], frames[1]["exclusive"], "policy must be a leaf")
    parent = receipt(row, [str(amount)], budget, frames[0])
    event = row["effects"][1]
    same(event[:5], ["CallContract", str(budget-68400), "42", str(SELECTOR), []], "child invocation")
    child = receipt(event[-1], event[4], budget-119400, frames[1])
    parent["effects"] = [x if x[0] != "CallContract" else x[:-1] for x in row["effects"]]
    same(row["steps"], parent["steps"] + child["steps"], "inclusive steps")
    same(row["builtins"]["range_check_builtin"], parent["range"][0] + child["range"][0],
         "inclusive range checks")
    return dict(parent=parent, child=child)


# Storage and event keys of the pinned source, in the runner's decimal format.
POLICY_SLOT = "376313616497945473624065492941162130666019289552693032300931764466904068779"
DECREASED = "364451368385661037075321874576483508309644891427381190745986300576661518140"


def expected_journal(allowed, balance, amount, budget, refused):
    """Predict all attempted operations, even the ones that roll back."""
    left = budget - 119400 - 1570
    ops = [["StorageRead", str(budget-63400), "0", POLICY_SLOT, str(budget-68400), "0", "42"],
           ["CallContract", str(budget-68400), "42", str(SELECTOR), [], str(left), "0",
            ["1" if allowed else "0"]]]
    if not allowed:
        return ops, balance
    ops.append(["StorageRead", str(left+100), "0", counter.KEY, str(left-4900), "0", str(balance)])
    if amount > balance:
        return ops, balance
    write = ["StorageWrite", str(left-4900), "0", counter.KEY, str(balance-amount)]
    if left < 9900:
        ops.append(write + [str(left-4900), "1", refused])
        return ops, balance
    ops.append(write + [str(left-9900), "0"])
    emit = ["EmitEvent", str(left-9900), [DECREASED], [str(amount)]]
    if left < 10900:
        ops.append(emit + [str(left-9900), "1", refused])
        return ops, balance
    ops.append(emit + [str(left-10900), "0"])
    return ops, balance-amount


def check_pair(item, selector, caller, allowed, balance, amount, budget, refused):
    p, c = item["parent"], item["child"]
    same((p["caller"], p["address"], p["selector"]), (str(caller), "77", selector),
         "linked parent context")
    same((c["caller"], c["address"], c["selector"], c["gas"]-c["left"], c["steps"],
          c["panic"], c["values"], c["effects"]),
         ("77", "42", str(SELECTOR), 1570, 16, False, ["1" if allowed else "0"], []),
         "linked child result")
    ops, balance = expected_journal(allowed, balance, amount, budget, refused)
    same(p["effects"], ops, "linked parent journal")
    return balance


def linked(name, rows, resources, selectors):
    """One constructor, six consecutive paired calls and one getter."""
    last = len(CHAIN) + 1

    def direct(index, arguments, budget):
        frames = [r for r in resources if r["call_index"] == index]
        same([r["path"] for r in frames], [[]], "one direct call")
        same((rows[index]["status"], rows[index]["committed"], frames[0]["committed"]),
             ("success", True, True), "direct call")
        same(frames[0]["exclusive"], frames[0]["inclusive"], "direct resources")
        return receipt(rows[index], arguments, budget, frames[0])

    init = direct(0, ["7", "42"], 35750)
    same(init["effects"], [["StorageWrite", "10000", "0", counter.KEY, "7", "5000", "0"],
                           ["StorageWrite", "5000", "0", POLICY_SLOT, "42", "0", "0"]],
         "linked initialization")
    final = direct(last, [], 19480)
    history = [paired(rows[i], resources, i, amount, gas)
               for i, (_, amount, gas) in enumerate(CHAIN, 1)]
    same([(x["caller"], x["address"], x["selector"]) for x in (init, final)],
         [("9", "77", selectors[344]), ("9", "77", selectors[0])], "linked direct contexts")
    allowed = name == "allow"
    same(final["values"], ["0" if allowed else "7"], "linked readback")
    # The charge and step count alone do not distinguish an underflow
    # from a refused write. Check both panic payloads and the journals.
    refused = [str(int.from_bytes(b"Syscall out of gas", "big"))]
    short = [str(int.from_bytes(b"u128_sub Overflow", "big"))]
    actual = [(p["gas"]-p["left"], p["steps"], p["panic"], p["values"], len(p["effects"]))
              for p in (item["parent"] for item in history)]
    denied = (85910, 78, False, [], 2)
    no_event = (130870, 128, True, refused, 5)
    debit = (131860, 129, False, [], 5)
    same(actual, [(125870, 101, True, refused, 4), no_event, no_event, debit,
                  (125870, 101, True, short, 3), debit] if allowed else [denied]*len(CHAIN),
         "linked branches")
    balance = 7
    for (caller, amount, budget), item in zip(CHAIN, history, strict=True):
        balance = check_pair(item, selectors[228], caller, allowed, balance, amount, budget, refused)
    same(final["effects"], [["StorageRead", "5000", "0", counter.KEY, "0", "0", str(balance)]],
         "linked getter journal")
    gas = sum(row["gas_consumed"] for row in rows[1:last])
    steps = sum(row["steps"] for row in rows[1:last])
    same((gas, steps), (777200, 812) if allowed else (515460, 564), "linked totals")
    events = [[op[2], op[3]] for row in rows[1:last] if row["committed"]
              for op in row["effects"] if op[0] == "EmitEvent"]
    same([data for _, data in events], [["7"], ["0"]] if allowed else [], "linked events")


def linked_controls(name, rows, resources, selectors):
    """Change just one public field from the real Rust run per control."""
    controls = [
        (0, 0, 3, POLICY_SLOT, "linked initialization"),
        (0, 1, 4, "41", "linked initialization"),
        (1, 0, 3, counter.KEY, "linked parent journal"),
        (1, 1, 2, "41", "child invocation"),
        (6, 0, 6, "41", "linked parent journal"),
        (6, 1, 5, "0", "linked parent journal"),
        (7, 0, 3, POLICY_SLOT, "linked getter journal"),
    ]
    if name == "allow":
        controls += [
            (1, 3, 4, "6", "linked parent journal"),  # refused write
            (2, 3, 3, POLICY_SLOT, "linked parent journal"),  # reverted write
            (3, 4, 2, ["0"], "linked parent journal"),  # attempted event
            (4, 3, 4, "1", "linked parent journal"),  # published write
            (4, 4, 2, ["0"], "linked parent journal"),  # published key
            (5, 2, 6, "7", "linked parent journal"),  # stale read
            (6, 4, 3, ["1"], "linked parent journal"),  # zero debit
        ]
    for index, op, field, value, reason in controls:
        changed = deepcopy(rows)
        changed[index]["effects"][op][field] = value
        try:
            linked(name, changed, resources, selectors)
        except Rejected as exc:
            same(str(exc), reason, "unexpected history refusal")
        else:
            raise Rejected(f"accepted changed {name} journal at {index}/{op}/{field}")


def scenario_rows(args, directory, inputs, root, stock, name, child, calls):
    registry = dict(format="o2-registry/v1", root=binding(77, root, stock), contracts=[child])
    scenario = directory / f"scenario-{name}.json"
    scenario.write_text(json.dumps(dict(calls=calls, registry=registry, include_effects=True,
                                        include_frame_resources=True)))
    report = decode(run(args.runner, "contract", inputs / "input.sierra.json", "--class", root,
                        "--stock", stock, "--entry-costs", inputs / "input.entries.json", "--scenario", scenario))
    same(report["registry"], {**registry, "root": {**registry["root"], "address": "77"},
         "contracts": [dict(address="42", class_sha256=child["class_sha256"], stock_sha256=child["stock_sha256"])]},
         name + " registry")
    rows = report["calls"]
    same(len(rows), len(calls), "number of calls")
    same(report["frame_resources"]["format"], "o2-frame-resources/v1", "resource format")
    resources = report["frame_resources"]["stock"]
    require(all(type(r["call_index"]) is int and 0 <= r["call_index"] < len(rows) for r in resources),
            "unexpected resource frame index")
    return rows, resources


def reference(args, directory, inputs, root, stock, name, child, cases):
    # Probe the last budget at which this host validates a destination
    # but has no executed child. The Lean client rejects a paired receipt
    # for this budget. No theorem about that standalone panic is inferred.
    calls = []
    for v, amount, gas in [(7, 2, 129399), *cases]:
        calls += [counter.request("constructor", [v, 42]),
                  dict(name="decrease_counter", address=77, caller=9, calldata=[str(amount)],
                       gas=gas, probe_status=True),
                  dict(name="get_counter", address=77, caller=9, calldata=[])]
    rows, resources = scenario_rows(args, directory, inputs, root, stock, name, child, calls)
    low = [r for r in resources if r["call_index"] == 1]
    same([r["status"] for r in low], ["panic", "not_entered"], name + " pre-admission refusal")
    same((low[1]["inclusive"], low[1]["exclusive"]), (None, None), name + " no child frame")
    reason = [str(int.from_bytes(b"Syscall out of gas", "big"))]
    same(rows[1]["values"], reason, name + " pre-admission panic")
    same(rows[1]["effects"][1], ["CallContract", "60999", "42", str(SELECTOR), [],
                                  "60999", "1", reason, None], name + " pre-admission call")
    same(rows[2]["values"], ["7"], name + " pre-admission readback")
    entries = decode(stock.read_bytes())["entry_points_by_type"]
    selectors = {row["offset"]: str(int(row["selector"], 16)) for kind in ("CONSTRUCTOR", "EXTERNAL")
                 for row in entries[kind]}
    for i, (old, amount, budget) in enumerate(cases, 1):
        idx = i*3+1
        p = rows[idx]
        same([rows[k]["status"] for k in (idx-1, idx+1)], ["success", "success"], "initialization and getter")
        pair = paired(p, resources, idx, amount, budget)
        subtract = name in {"allow", "malformed"} and amount <= old and budget >= 131870
        same(rows[idx+1]["values"], [str(old-amount if subtract else old)], "stock getter after " + name)
        if name in {"allow", "deny"}:
            after = check_pair(pair, selectors[228], 9, name == "allow", old, amount, budget, reason)
            same(rows[idx+1]["values"], [str(after)], "journal and readback")
        yield dict(name=name, **pair, readback=rows[idx+1]["values"])
    if name in {"allow", "deny"}:
        # Use a fresh registry so the constructor cannot inherit earlier events.
        history = [counter.request("constructor", [7, 42], gas=35750)]
        history.extend(dict(name="decrease_counter", address=77, caller=caller, calldata=[str(amount)],
                            gas=gas, probe_status=True) for caller, amount, gas in CHAIN)
        history.append(counter.request("get_counter", expected=[0 if name == "allow" else 7], gas=19480))
        rows, resources = scenario_rows(args, directory, inputs, root, stock, name+"-history", child, history)
        linked(name, rows, resources, selectors)
        linked_controls(name, rows, resources, selectors)


def observe(args, work):
    target = compile_policies(args.scarb, work)
    root, code = counter.data(args.classes or fixture_root(counter.VERSION))
    inputs, stock = work / "decoded", work / "root.json"
    run(args.oracle, "class-inputs", root, "-o", inputs)
    run(args.oracle, "class-casm", root, "-o", stock)
    same(decode(stock.read_bytes()), {k: v for k, v in code.items() if k != "pythonic_hints"}, "counter image")
    expected, controls = [], []
    for name in TYPES:
        binding_, image = peer(args, target, name, work)
        cases = CASES
        if name in {"allow", "deny"}:
            expected.append(image)
        else:
            controls.append(",".join(map(str, image["code"])))
            cases = [(7, 2, 131870)]
        expected.extend(reference(args, work, inputs, root, stock, name, binding_, cases))
    return expected, controls


SCHEDULE = "MeteredCounterPolicySchedule"
SCHEDULE_NAMES = ("admitCalls_iff", "commits", "conservation", "sufficient", "spending",
                  "simulate_append", "admitted_append", "admitCalls_append")
LINK = "MeteredCounterPolicySource"
LINK_NAMES = ("selects", "result_runs", "source_pair")
HISTORY = "MeteredCounterPolicyHistory"
HISTORY_NAMES = ("metering", "exact_history", "progress_iff", "source_history", "balance_and_cost")


def audit_schedule(lean, env, work):
    """Replay the public cost model and its boundary cases in both kernels."""
    names = [reader.bridge.NAMESPACE + "Live." + x for x in SCHEDULE_NAMES]
    path = work / (SCHEDULE + ".lean")
    path.write_bytes((counter.IMAGE.parent / path.name).read_bytes())
    with tempfile.TemporaryDirectory(prefix="hc-schedule-") as tmp:
        native = Path(tmp)
        (native / path.name).write_bytes(path.read_bytes())
        tool, local = reader.bridge.lean_hc(native)
        a = audit(reader.bridge.run_lean(tool, local, native, [path.name]), names)
    output = reader.bridge.run_lean(lean, env, work, ["-o", SCHEDULE + ".olean", path.name])
    b = audit(output, names)
    same(a, b, "policy schedule assumptions")
    return b


def link_source(lean, env, work):
    """Compile the original source in the same private kernel as exact_funded."""
    original = upstream_crate("cairo-lang-starknet") / "cairo_level_tests/contracts/new_syntax_test_contract.cairo"
    report = reader.check(lean, env, work, reader.bridge.slices(), original.read_bytes())
    same(report["source"], reader.bridge.SOURCE_SHA256, "callback source")
    require(len(report["action_theorems"]) == 19 and len(report["literal_theorems"]) == 10,
            "incomplete source proof for policy call")
    result = {}
    for module, names in ((LINK, LINK_NAMES), (HISTORY, HISTORY_NAMES)):
        path = work / (module + ".lean")
        path.write_bytes((counter.IMAGE.parent / path.name).read_bytes())
        output = reader.bridge.run_lean(lean, env, work, ["-o", module + ".olean", path.name])
        result.update(audit(output, [reader.bridge.NAMESPACE + "Live." + x for x in names]))
    return result


def audit_policy(lean, env, work):
    names = ["MeteredCounter.Policy.unique"] + [
        "MeteredCounter.Callback." + name for name in
        ("authorized", "policy", "exact_pair", "failure_pair", "nonbit_rejected",
         "Child.complete", "OpenParent.complete", "progress", "ready_of", "exact_funded")]
    linked = audit_schedule(lean, env, work)
    linked.update(link_source(lean, env, work))
    names.extend(linked)
    code = f"import {HISTORY}\nimport MeteredCounterPolicyFailure\n"
    code += "".join(f"#print axioms {name}\n" for name in names)
    output = subprocess.run([lean, "-j1", "-s65536", "-DwarningAsError=true",
                             "-DautoImplicit=false", "--stdin"], cwd=work, input=code, text=True,
                            check=True, capture_output=True, env=env, timeout=300)
    require(not output.stderr, "unexpected policy audit diagnostics")
    checked = audit(output.stdout, names)
    same({name: checked[name] for name in linked}, linked, "callback source audit changed on import")
    print(f"Audited {len(checked)} policy results", sorted({a for row in checked.values() for a in row}))


def check(lean, env, expected, controls):
    command = [lean, "-j1", "-s65536", "-DwarningAsError=true", "-DautoImplicit=false",
               "--run", "MeteredCounterPolicyClient.lean", *controls]
    result = subprocess.run(command, check=True, env=env, cwd=counter.IMAGE.parent,
                            timeout=300, stdout=subprocess.PIPE)
    rows = [decode(line) for line in result.stdout.splitlines()]
    same(len(rows), len(expected), "number of observed pairs and images")
    for index, (actual, wanted) in enumerate(zip(rows, expected, strict=True)):
        same(actual, wanted, f"mismatch at row {index} ({wanted['name']})")
    print(f"Checked {2*len(CASES)} paired Boolean policy calls and two rejected control classes")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("vm-root", "oracle", "runner", "scarb"):
        parser.add_argument(f"--{arg}", required=True, type=Path)
    parser.add_argument("--classes", type=Path, help="pinned cairo-lang-starknet test_data")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="hc-policy-") as tmp:
        work = Path(tmp)
        expected, controls = observe(args, work)
        lean, env = counter.prepare(args.vm_root.resolve(), work, counter.ROOTS, counter.VM_PIN)
        for module in MODULES:
            subprocess.run([lean, "-j1", "-s65536", "-DwarningAsError=true", "-DautoImplicit=false",
                            "-o", work / f"{module}.olean", f"{module}.lean"], check=True, env=env,
                           cwd=counter.IMAGE.parent, timeout=900)
        audit_policy(lean, env, work)
        check(lean, env, expected, controls)


if __name__ == "__main__":
    try:
        main()
    except (Rejected, OSError, KeyError, ValueError, subprocess.SubprocessError) as exc:
        sys.exit(f"[METERED-POLICY] {exc}")
