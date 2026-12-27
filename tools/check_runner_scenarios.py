"""Run local contract scenarios against classes built with the pinned oracle."""
import argparse
from copy import deepcopy
from dataclasses import dataclass
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_metered import build as optimize  # noqa: E402
from check_class_binding import decode, fixture_root, same  # noqa: E402
from contract_coverage import PAIRS, UPSTREAM_VERSION, pair  # noqa: E402

PROBE = """
#[feature("corelib-internal-use")]
fn constructor(_data: Span<felt252>) -> Span<felt252> {
    core::gas::withdraw_gas().expect('Out of gas');
    let i = core::starknet::get_execution_info();
    array![i.entry_point_selector].span()
}

#[feature("corelib-internal-use")]
fn observed(_data: Span<felt252>) -> Span<felt252> {
    core::gas::withdraw_gas().expect('Out of gas');
    let i = core::starknet::get_execution_info();
    array![i.entry_point_selector, i.caller_address.into(), i.contract_address.into(),
           i.tx_info.transaction_hash, i.block_info.block_number.into(),
           i.block_info.block_timestamp.into()].span()
}

#[feature("corelib-internal-use")]
fn other(data: Span<felt252>) -> Span<felt252> {
    core::gas::withdraw_gas().expect('Out of gas');
    let i = core::starknet::get_execution_info();
    if !data.is_empty() { panic(array![i.entry_point_selector]); }
    array![i.entry_point_selector].span()
}
"""

ROUTE = """
#[feature("corelib-internal-use")]
use core::starknet::{SyscallResultTrait, get_execution_info};
#[feature("corelib-internal-use")]
use core::starknet::syscalls::{call_contract_syscall, storage_read_syscall};

fn invoke(mut data: Span<felt252>) -> Span<felt252> {
    core::gas::withdraw_gas().expect('Out of gas');
    let target = (*data.pop_front().unwrap()).try_into().unwrap();
    let method = *data.pop_front().unwrap();
    let revert = *data.pop_front().unwrap();
    let result = call_contract_syscall(target, method, data);
    let here = get_execution_info();
    let own = storage_read_syscall(0, 1.try_into().unwrap()).unwrap_syscall();
    let mut out = array![here.entry_point_selector, here.caller_address.into(),
                         here.contract_address.into(), own];
    match result {
        Result::Ok(values) => {
            if revert == 1 { panic(array!['PARENT']); }
            out.append(0);
            out.append_span(values);
        },
        Result::Err(reason) => {
            out.append(1);
            out.append_span(reason.span());
        },
    };
    out.span()
}
"""

CHILD = """
#[feature("corelib-internal-use")]
use core::starknet::{SyscallResultTrait, get_execution_info};
#[feature("corelib-internal-use")]
use core::starknet::syscalls::{emit_event_syscall, storage_read_syscall, storage_write_syscall};

fn touch(mut data: Span<felt252>) -> Span<felt252> {
    core::gas::withdraw_gas().expect('Out of gas');
    let key = 1.try_into().unwrap();
    let old = storage_read_syscall(0, key).unwrap_syscall();
    if let Some(next) = data.pop_front() {
        storage_write_syscall(0, key, *next).unwrap_syscall();
        emit_event_syscall(array![1].span(), array![old, *next].span()).unwrap_syscall();
    }
    if !data.is_empty() { panic(array!['CHILD']); }
    let here = get_execution_info();
    array![old, here.caller_address.into(), here.contract_address.into(),
           here.entry_point_selector, here.tx_info.transaction_hash].span()
}
"""


def require(ok, message):
    if not ok:
        raise ValueError(f"[RUNNER] {message}")


def command(*args, reject=()):
    done = subprocess.run(args, text=True, capture_output=True, timeout=180)
    if reject:
        require(done.returncode == 1 and not done.stdout and all(x in done.stderr for x in reject),
                f"expected {reject} in error, got {done.returncode} {done.stderr}")
    else:
        require(done.returncode == 0, f"{args}: {done.stderr}")
    return done.stdout


@dataclass
class Class:
    file: Path
    stock: Path
    decoded: Path
    selectors: dict

    def run(self, runner, calls, *, candidate=None, separate=False, empty_deployments=False, reject=(), **options):
        scenario = self.decoded / "scenario.json"
        scenario.write_text(json.dumps(dict(calls=calls, **options)))
        flags = ["--casm", candidate] if candidate else []
        if separate:
            flags.append("--separate")
        if empty_deployments:
            flags.append("--empty-deployments")
        out = command(runner, "contract", self.decoded / "input.sierra.json", "--class", self.file,
                      "--stock", self.stock, "--entry-costs", self.decoded / "input.entries.json",
                      "--scenario", scenario, *flags, reject=reject)
        if not reject:
            return json.loads(out)


def build(oracle, root, name, source, entries):
    src, sierra, cls, stock = [root / f"{name}.{x}" for x in ("cairo", "json", "class.json", "stock.json")]
    src.write_text(source)
    command(oracle, "compile", src, "-o", sierra)
    flags = []
    for kind, methods in entries.items():
        for method in methods:
            flags.extend(("--entry", f"{kind}:{name}::{name}::{method}"))
    command(oracle, "class-pack", sierra, "-o", cls, *flags)
    command(oracle, "class-casm", cls, "-o", stock)
    command(oracle, "class-inputs", cls, "-o", root / name)
    table = json.loads(stock.read_bytes())["entry_points_by_type"]
    selectors = {method: str(int(row["selector"], 0)) for kind, names in entries.items()
                 for method, row in zip(names, table[kind.upper()], strict=True)}
    return Class(cls, stock, root / name, selectors)


def context(args, root):
    probe = build(args.oracle, root, "probe", PROBE,
                  {"constructor": ["constructor"], "external": ["observed", "other"]})
    s = probe.selectors
    require(len(set(s.values())) == 3, "dispatch rows must differ")
    wide = (1 << 128) - 1
    calls = [
        dict(name="constructor", caller=11, address=77, calldata=[], expect=[s["constructor"]]),
        dict(name="observed", caller=12, address=77, calldata=[], block=57, timestamp=63,
             transaction_hash=str(wide), signature=[str(wide), 7],
             expect=[s["observed"], 12, 77, hex(wide), 57, 63]),
        dict(name="other", caller=13, address=77, calldata=[], expect=[s["other"]]),
        dict(name="other", caller=13, address=77, calldata=[str(wide), 0],
             status="panic", expect=[s["other"]]),
        dict(name="observed", caller=14, address=77, calldata=[], expect=[s["observed"], 14, 77, 0, 0, 0]),
    ]
    rows = probe.run(args.runner, calls, include_effects=True)["calls"]
    _, bundle, _ = optimize(args, probe.decoded / "input.sierra.json", probe.decoded,
                            entries=probe.decoded / "input.entries.json")
    paired = probe.run(args.runner, calls, include_effects=True, candidate=bundle / "output.ir.json")
    for call, row, pair in zip(calls, rows, paired["calls"], strict=True):
        for metric in ("steps", "memory_holes"):
            pair[metric], _ = pair[metric]
        require(pair == row, "paired execution differs from stock")
        want = dict(format="o2-execution-context/v1", contract_address="77",
                    caller_address=str(call["caller"]), entry_point_selector=s[call["name"]],
                    block_number=str(call.get("block", 0)), block_timestamp=str(call.get("timestamp", 0)),
                    transaction_hash=str(call.get("transaction_hash", 0)),
                    signature=list(map(str, call.get("signature", []))))
        require(row.pop("execution_context") == want, "wrong execution context")
        require([r[0] for r in row.pop("effects")] == ["GetExecutionInfo"], "missing context request")
    require(rows == probe.run(args.runner, calls)["calls"], "unexpected change in compact output")
    calls[3]["calldata"][0] = wide
    probe.run(args.runner, calls, reject=("calls[3].calldata[0]", "u64", "quoted decimal or hexadecimal"))


def pin(path):
    return sha256(path.read_bytes()).hexdigest()


def identity(program, address):
    return dict(address=address, class_sha256=pin(program.file), stock_sha256=pin(program.stock))


def word(text):
    return str(int.from_bytes(text.encode(), "big"))


def reconcile(rows, records, side=None):
    """Cross-check the side table against the unchanged effect tree and original totals."""
    pending = iter(records)
    by_path = {}

    def visit(index, path, frame, address, selector, parent_committed):
        at = (index, tuple(path))
        row = next(pending, None)
        require(row and (row["call_index"], row["path"], row["address"], row["selector"]) ==
                (index, path, address, selector), f"missing or misplaced frame at {at}")
        by_path[at] = row
        if frame is None:
            require(row["status"] == "not_entered" and row["committed"] is False and
                    row["inclusive"] is row["exclusive"] is None, "unentered call has measurements")
            return None
        committed = parent_committed and frame["status"] == "success"
        require(row["committed"] is committed and row["status"] == frame["status"], "wrong rollback scope")
        total = deepcopy(row["exclusive"])
        require(total["steps"] > 0 and total["memory_holes"] >= 0 and
                all(n > 0 for n in total["builtins"].values()), "invalid local counters")
        if "reference_pcs" in frame and side != 1:
            require(sum(frame["reference_pcs"].values()) == total["steps"], "wrong direct PC count")
        children = [entry for entry in frame["effects"] if entry[0] == "CallContract"]
        for i, child in enumerate(children):
            usage = visit(index, [*path, i], child[8], child[2], child[3], committed)
            if usage is None:
                continue
            for metric in ("steps", "memory_holes"):
                total[metric] += usage[metric]
            for key, n in usage["builtins"].items():
                total["builtins"][key] = total["builtins"].get(key, 0) + n
        require(row["inclusive"] == total, f"resource split disagrees at {at}")
        return total

    for index, call in enumerate(rows):
        context = call["execution_context"]
        total = visit(index, [], call, context["contract_address"],
                      context["entry_point_selector"], call["committed"])
        for metric in ("steps", "memory_holes", "builtins"):
            count = call[metric]
            require(total[metric] == (count[side] if isinstance(count, list) else count),
                    f"top-level total differs at {index}: {metric}")
    require(next(pending, None) is None, "extra resource records")
    return by_path


def measured(invoke, *args, **options):
    baseline = invoke(*args, **options)
    report = invoke(*args, include_frame_resources=True, **options)
    resources = report.pop("frame_resources")
    require(json.dumps(report) == json.dumps(baseline), "measuring changed the original report")
    require(resources["format"] == "o2-frame-resources/v1", "resource schema")
    paired = "candidate" in options
    separate = options.get("separate")
    rows = report["calls"]
    stock = reconcile(rows, resources["stock"], 0 if paired and not separate else None)
    if not paired:
        require(resources["candidate"] is None, "invented candidate resources")
    elif separate:
        reconcile(report["candidate_calls"], resources["candidate"])
    else:
        reconcile(rows, resources["candidate"], 1)
    return stock, resources["candidate"]


def siblings(args, root, token):
    src = """
#[feature("corelib-internal-use")]
use core::starknet::{SyscallResultTrait, syscalls::call_contract_syscall};

fn pair(mut data: Span<felt252>) -> Span<felt252> {
    core::gas::withdraw_gas().expect('Out of gas');
    let target = (*data.pop_front().unwrap()).try_into().unwrap();
    let method = *data.pop_front().unwrap();
    call_contract_syscall(target, method, data).unwrap_syscall();
    call_contract_syscall(target, method, array![].span()).unwrap_syscall()
}
"""
    caller = build(args.oracle, root, "siblings", src, {"external": ["pair"]})
    binding = dict(format="o2-registry/v1", root=identity(caller, 77),
                   contracts=[dict(identity(token, 777), stock="../child.stock.json",
                                   **{"class": "../child.class.json"})])
    touch = token.selectors["touch"]
    calls = [dict(name="pair", address=77, caller=11, calldata=[777, touch, 7],
                  expect=[7, 77, 777, touch, 0])]
    rows, _ = measured(caller.run, args.runner, calls, registry=binding, include_effects=True)
    require(rows[0, (0,)]["exclusive"]["steps"] > rows[0, (1,)]["exclusive"]["steps"],
            "write and read of the same target lost their distinct work or sibling order")


def nested(args, root):
    route = build(args.oracle, root, "route", ROUTE, {"external": ["invoke"]})
    token = build(args.oracle, root, "child", CHILD, {"external": ["touch"]})
    siblings(args, root, token)
    invoke, touch = route.selectors["invoke"], token.selectors["touch"]
    registry = dict(format="o2-registry/v1", root=identity(route, 77),
                    contracts=[dict(identity(token, 777), stock="../child.stock.json",
                                    **{"class": "../child.class.json"})])

    def via(*values, address=777, method=touch, revert=0, **options):
        return dict(name="invoke", address=77, caller=11, transaction_hash=90, block=14,
                    signature=[1, 2], calldata=[address, method, revert, *values], **options)

    def direct(old):
        return dict(name="touch", address=777, caller=11, calldata=[], expect=[old, 11, 777, touch, 0])

    first = via(7, seed=[[1, 91]], expect=[invoke, 11, 77, 91, 0, 0, 77, 777, touch, 90])
    calls = [
        first, dict(direct(7), profile=True),
        via(8, 1, expect=[invoke, 11, 77, 91, 1, word("CHILD"), word("ENTRYPOINT_FAILED")]),
        direct(7),
        via(9, revert=1, status="panic", expect=[word("PARENT")]),
        direct(7),
        via(10, gas=1 << 40, probe_status=True, probe_only=True),
        direct(7),
    ]

    def run(calls, bindings=registry, **options):
        return route.run(args.runner, calls, registry=bindings, include_effects=True, **options)

    report = run(calls)
    rows = report["calls"]
    require(report["registry"] == dict(format=registry["format"], root=identity(route, "77"),
                                       contracts=[identity(token, "777")]), "unbound class identities")
    require([r["committed"] for r in rows] == [True, True, True, True, False, True, False, True],
            "wrong transaction boundaries")
    for index, written in ((0, 7), (2, 8), (4, 9), (6, 10)):
        entry, info, read = rows[index]["effects"]
        require([e[0] for e in (entry, info, read)] == ["CallContract", "GetExecutionInfo", "StorageRead"]
                and read[-1] == "91", "parent state or effect order")
        _, gas, address, selector, calldata, left, tag, output, child = entry
        require([address, selector, calldata] == ["777", touch, list(map(str, calls[index]["calldata"][3:]))],
                "wrong callee dispatch")
        require(int(gas) - int(left) == 51000 + child["gas_consumed"] and child["gas_counter"] == int(left),
                "child gas charged incorrectly")
        panicked = index == 2
        require(child["status"] == ("panic" if panicked else "success") and tag == str(int(panicked)),
                "wrong child status")
        require(output == child["values"] + ([word("ENTRYPOINT_FAILED")] if panicked else []),
                "wrong nested return data")
        require(child["execution_context"] == dict(
            format="o2-execution-context/v1", contract_address="777", caller_address="77",
            entry_point_selector=touch, block_number="14", block_timestamp="0",
            transaction_hash="90", signature=["1", "2"]), "lost nested context")
        effects = child["effects"]
        require([e[0] for e in effects] == ["StorageRead", "StorageWrite", "EmitEvent"] +
                ([] if panicked else ["GetExecutionInfo"]), "wrong ordered child effects")
        require(effects[1][4] == str(written) and effects[2][3] == ["0" if not index else "7", str(written)],
                "lost tentative write or event")

    _, bundle, _ = optimize(args, route.decoded / "input.sierra.json", route.decoded,
                            entries=route.decoded / "input.entries.json")
    candidate = bundle / "output.ir.json"
    paired = deepcopy(registry)
    paired["root"]["casm_sha256"] = pin(candidate)
    candidate_rows = run(calls, paired, candidate=candidate)["calls"]
    for row, pair in zip(rows, candidate_rows, strict=True):
        for metric in ("steps", "memory_holes"):
            pair[metric], _ = pair[metric]
        require(pair == row, "different nested comparison")

    # Price just below the upstream host charge. No child runs.
    before = (1 << 40) - int(rows[0]["effects"][0][1])
    low = dict(first, gas=before + 60999, expect=[invoke, 11, 77, 91, 1, word("Syscall out of gas")])
    failure = run([low, direct(0)])["calls"][0]["effects"][0]
    require(failure[1] == failure[5] == "60999" and failure[6:] == ["1", [word("Syscall out of gas")], None],
            "out-of-gas call entered the child")

    # A caught panic, an outer rollback and an isolated probe all retain attempted work.
    stock, _ = measured(run, calls)
    require(stock[2, ()]["committed"] and stock[2, (0,)]["status"] == "panic"
            and stock[4, (0,)]["status"] == "success" and not stock[4, (0,)]["committed"]
            and not stock[6, (0,)]["committed"], "rolled-back work or child status missing")
    charge, _ = measured(run, [low, direct(0)])
    require(charge[0, (0,)]["status"] == "not_entered", "missing skipped child")
    back = via(777, touch, 0, 9, address=77, method=invoke, profile=True)
    sample = [*calls, back]
    measured_stock, measured_candidate = measured(run, sample, paired, candidate=candidate)
    require(measured_stock[len(calls), (0, 0)]["address"] == "777", "missing reentry")
    paired_stock, paired_candidate = measured(run, sample, paired, candidate=candidate, separate=True)
    require((measured_stock, measured_candidate) == (paired_stock, paired_candidate),
            "paired and independent resource reports differ")
    require(run(calls, include_frame_resources=False) == report, "false must preserve the default report")
    run([first], include_frame_resources=1, reject=("include_frame_resources must be boolean",))
    route.run(args.runner, [first], include_frame_resources=True, reject=("requires a registry",))

    missing = ("unbound contract address 777", f"selector {touch}")
    route.run(args.runner, [first], reject=missing)
    run([low], dict(registry, contracts=[]), reject=missing)
    run([first], dict(registry, contracts=[]), reject=missing)
    run([via(method=1)], reject=("no entry", "address 777 selector 1"))
    run([first], candidate=candidate, reject=("casm_sha256",))
    run([via(*([77, invoke, 0] * 9), address=77, method=invoke)], reject=("depth limit",))
    for key in ("class_sha256", "stock_sha256"):
        for root_binding in (True, False):
            changed = deepcopy(registry)
            (changed["root"] if root_binding else changed["contracts"][0])[key] = "0" * 64
            run([first], changed, reject=("mismatched " + key,))
    changed = deepcopy(registry)
    changed["contracts"][0].update(stock="../route.stock.json", stock_sha256=pin(route.stock))
    run([first], changed, reject=("stock class differs",))
    duplicate = deepcopy(registry)
    duplicate["contracts"][0]["address"] = "77"
    run([first], duplicate, reject=("duplicate binding",))


def late_failures(args, root):
    """Probe the original metered counter and a verified gas-preserving candidate."""
    name = "new_syntax_test_contract__counter_contract"
    source, image = pair(fixture_root(UPSTREAM_VERSION), name, decode(PAIRS.read_bytes())[UPSTREAM_VERSION][name])
    decoded = root / "metered-counter"
    command(args.oracle, "class-inputs", source, "-o", decoded)
    stock = decoded / "stock.json"
    command(args.oracle, "class-casm", source, "-o", stock)
    original = decode(image.read_bytes())
    original.pop("pythonic_hints", None)
    same(decode(stock.read_bytes()), original, "different counter image")
    counter = Class(source, stock, decoded, {})
    _, bundle, _ = optimize(args, decoded / "input.sierra.json", decoded, entries=decoded / "input.entries.json")
    candidate = bundle / "output.ir.json"
    value = "223925651276572801467025322450506123433664924558092583619131301620304795732"
    owner = "376313616497945473624065492941162130666019289552693032300931764466904068779"
    target = "111544887057963339087585932406486273909854462006621624506100316242821434072"
    event = "373502242078911797297509776863854163679541038429883461174855360031674187824"

    def word(label):
        return str(int.from_bytes(label.encode(), "big"))

    oog = [word("Syscall out of gas")]
    missing = [word("CONTRACT_NOT_DEPLOYED"), word("ENTRYPOINT_FAILED")]

    def call(method, data, expected, gas=1 << 40, failed=False):
        return dict(name=method, calldata=data, address=77, caller=9, gas=gas,
                    status="panic" if failed else "success", expect=expected)

    calls = [call("constructor", [7, 42], [])]
    cases = []
    for budget in (68399, 68400, 129399, 129400, 129401, 1 << 40):
        reason = oog if budget < 129400 else missing
        calls.extend([call("decrease_counter", [1], reason, budget, True), call("get_counter", [], [7])])
        if budget < 68400:
            cases.append((43, 4999, [["StorageRead", "4999", "0", owner, "4999", "1", oog]]))
        else:
            gas = budget - 68400
            left = gas if gas < 61000 else gas - 61000
            cases.append((63, left, [
                ["StorageRead", str(gas+5000), "0", owner, str(gas), "0", "42"],
                ["CallContract", str(gas), "42", target, [], str(left), "1", reason, None],
            ]))
    for budget in (48990, 49989, 49990):
        gas = budget - 48990
        failed = gas < 1000
        calls.extend([call("increase_counter", [1], oog if failed else [], budget, failed),
                      call("get_counter", [], [7 if failed else 8])])
        event_reply = [str(gas), "1", oog] if failed else ["0", "0"]
        cases.append((87 if failed else 88, gas if failed else 10, [
            ["StorageRead", str(gas+10000), "0", value, str(gas+5000), "0", "7"],
            ["StorageWrite", str(gas+5000), "0", value, "8", str(gas), "0"],
            ["EmitEvent", str(gas), [event], ["1"], *event_reply],
        ]))

    def run(**kwargs):
        result = counter.run(args.runner, calls, empty_deployments=True, include_effects=True, **kwargs)
        require(result["empty_deployments"] is True and "registry" not in result, "empty deployment marker")
        return result

    rows = run()["calls"]
    require(len(rows) == len(calls) and rows[0]["committed"] is True, "counter call count or constructor")
    for i, (steps, left, effects) in enumerate(cases, 1):
        row, after = rows[2*i-1:2*i+1]
        require(row["steps"] == steps and row["gas_counter"] == left and row["effects"] == effects
                and row["committed"] == (i == len(cases)) and after["committed"] is True
                and after["values"] == (["8"] if i == len(cases) else ["7"]), f"late syscall case {i}")
    paired = run(candidate=candidate)["calls"]
    for old, both in zip(rows, paired, strict=True):
        require(both["steps"][0] == old["steps"] and both["effects"] == old["effects"]
                and both["committed"] == old["committed"], "different paired host observation")

    # Only the opt-in mode may treat an unbound address as missing on purpose.
    for index in (3, 7):
        counter.run(args.runner, [calls[0], calls[index]], include_effects=True,
                    reject=("unbound contract address 42",))
    counter.run(args.runner, calls, empty_deployments=True, registry={}, include_effects=True,
                reject=("conflicts with registry",))
    counter.run(args.runner, calls, empty_deployments=True, reject=("requires include_effects",))
    counter.run(args.runner, calls, empty_deployments=True, include_effects=True,
                include_frame_resources=True, reject=("requires a registry",))
    # A failed event already has normal testing-host semantics in single-class runs.
    regular = counter.run(args.runner, [calls[0], *calls[-6:]], include_effects=True)
    require("empty_deployments" not in regular, "changed default report")
    for normal, explicit in zip(regular["calls"][1:], rows[-6:], strict=True):
        require(normal == {k: v for k, v in explicit.items() if k != "committed"}, "changed event run")


def main():
    parser = argparse.ArgumentParser()
    for tool in ("hc", "oracle", "check", "runner", "opt"):
        parser.add_argument(tool, type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="hc-scenarios-") as directory:
        context(args, Path(directory))
        nested(args, Path(directory))
        late_failures(args, Path(directory))
    print("contract scenarios passed")


if __name__ == "__main__":
    main()
