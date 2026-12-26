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

    def run(self, runner, calls, *, candidate=None, reject=(), **options):
        scenario = self.decoded / "scenario.json"
        scenario.write_text(json.dumps(dict(calls=calls, **options)))
        flags = ["--casm", candidate] if candidate else []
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


def nested(args, root):
    route = build(args.oracle, root, "route", ROUTE, {"external": ["invoke"]})
    token = build(args.oracle, root, "child", CHILD, {"external": ["touch"]})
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


def main():
    parser = argparse.ArgumentParser()
    for tool in ("hc", "oracle", "check", "runner", "opt"):
        parser.add_argument(tool, type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="hc-scenarios-") as directory:
        context(args, Path(directory))
        nested(args, Path(directory))
    print("contract scenarios passed")


if __name__ == "__main__":
    main()
