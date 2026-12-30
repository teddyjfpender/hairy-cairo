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
    ctx = call["execution_context"]
    observed = dict(caller=ctx["caller_address"], address=ctx["contract_address"],
                    selector=ctx["entry_point_selector"], calldata=calldata,
                    gas=budget, left=call["gas_counter"], panic=call["status"] == "panic",
                    values=call["values"], effects=call["effects"])
    same(call["gas_consumed"] + observed["left"], budget, "entry budget and refund")
    same(frame["status"], call["status"], "resource frame status")
    same(frame["address"], observed["address"], "resource frame address")
    same(frame["selector"], observed["selector"], "resource frame selector")
    local = frame["exclusive"]
    observed["steps"] = local["steps"]
    observed["range"] = [local["builtins"]["range_check_builtin"]]
    return observed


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
    low = [r for r in resources if r["call_index"] == 1]
    same([r["status"] for r in low], ["panic", "not_entered"], name + " pre-admission refusal")
    same((low[1]["inclusive"], low[1]["exclusive"]), (None, None), name + " no child frame")
    reason = [str(int.from_bytes(b"Syscall out of gas", "big"))]
    same(rows[1]["values"], reason, name + " pre-admission panic")
    same(rows[1]["effects"][1], ["CallContract", "60999", "42", str(SELECTOR), [],
                                  "60999", "1", reason, None], name + " pre-admission call")
    same(rows[2]["values"], ["7"], name + " pre-admission readback")
    for i, (old, amount, budget) in enumerate(cases, 1):
        idx = i*3+1
        p = rows[idx]
        same([rows[k]["status"] for k in (idx-1, idx+1)], ["success", "success"], "initialization and getter")
        frames = [r for r in resources if r["call_index"] == idx]
        same([r["path"] for r in frames], [[], [0]], "one actual child")
        same([r["committed"] for r in frames], [p["status"] == "success"]*2, "atomic settlement")
        parent = receipt(p, [str(amount)], budget, frames[0])
        event = p["effects"][1]
        same(event[0], "CallContract", "the original selector must call the policy")
        child_result = receipt(event[-1], event[4], budget-119400, frames[1])
        parent["effects"] = [x if x[0] != "CallContract" else x[:-1] for x in p["effects"]]
        same(p["steps"], parent["steps"] + child_result["steps"], "inclusive steps")
        same(p["builtins"]["range_check_builtin"], parent["range"][0] + child_result["range"][0],
             "inclusive range checks")
        subtract = name in {"allow", "malformed"} and amount <= old and budget >= 131870
        same(rows[idx+1]["values"], [str(old-amount if subtract else old)], "stock getter after " + name)
        yield dict(name=name, parent=parent, child=child_result, readback=rows[idx+1]["values"])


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
SCHEDULE_NAMES = ("admitCalls_iff", "commits", "conservation", "sufficient", "spending")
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
