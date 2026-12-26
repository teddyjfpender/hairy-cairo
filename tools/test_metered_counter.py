"""Rebuild the exact counter proof and compare original method receipts with Cairo 2.22.0.

Run from the Hairy Cairo root with pinned cairo-vm-lean and the same oracle
and O2 runner as make test-contract-vm. Only the decrease profile uses
--empty-deployments. Check readback after both commits and rollbacks.
"""
from pathlib import Path
import argparse
import json
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_contract_vm import (  # noqa: E402
    GAS, PAIRS, ROOTS, VM_PIN, decode, fixture_root, pair, prepare, reference, request, require, run, same,
)
from metered_counter_image import IMAGE, NAME, VERSION, literal  # noqa: E402

MODULES = (
    "MeteredABI", "MeteredTrace", "MeteredCounterImage", "MeteredCounterSteps",
    "MeteredCounterRange", "MeteredCounterState", "MeteredCounterRead",
    "MeteredCounterSound", "MeteredCounterWitness", "MeteredCounterHost",
    "MeteredCounterPath", "MeteredCounter", "MeteredCounterFailure", "MeteredCounterRefusal",
    "MeteredCounterMemory", "MeteredCounterRoute", "MeteredCounterPathRules", "MeteredCounterIO",
    "MeteredCounterRefusalPlan", "MeteredCounterRefusalPath", "MeteredCounterGetter",
    "MeteredCounterLedger", "MeteredCounterFrame", "MeteredCounterWrite", "MeteredCounterAddress",
    "MeteredCounterMethod", "MeteredCounterPointer", "MeteredCounterU128", "MeteredCounterArg",
    "MeteredCounterAddressPath", "MeteredCounterDenied", "MeteredCounterConstructorInput",
    "MeteredCounterConstructorResult", "MeteredCounterConstructorSound", "MeteredCounterSlice",
    "MeteredCounterConstructorPlan", "MeteredCounterConstructorWalk", "MeteredCounterConstructorExit",
    "MeteredCounterWithdrawal", "MeteredCounterEarly", "MeteredCounterConstructorJournal",
    "MeteredCounterConstructorProgress",
    "MeteredCounterUpdateRead", "MeteredCounterUpdate", "MeteredCounterUpdateReturn",
    "MeteredCounterUpdateFailure", "MeteredCounterUpdatePlan", "MeteredCounterUpdateWalk",
    "MeteredCounterUpdateLow", "MeteredCounterMiss", "MeteredCounterDecreaseInput",
    "MeteredCounterDecrease", "MeteredCounterDecreaseWalk", "MeteredCounterDecreasePlan",
    "MeteredCounterDecreaseProgress", "MeteredCounterEmit", "MeteredCounterIncreaseOverflow",
    "MeteredCounterIncreaseResult", "MeteredCounterIncreaseSum", "MeteredCounterIncreaseAbort",
    "MeteredCounterIncreaseEvent", "MeteredCounterIncreaseSuccess", "MeteredCounterIncrease",
    "MeteredCounterIncreasePlan", "MeteredCounterIncreaseWalk", "MeteredCounterIncreaseEventWalk",
    "MeteredCounterIncreaseExit", "MeteredCounterIncreaseCPU", "MeteredCounterIncreaseJournal",
    "MeteredCounterIncreaseHost", "MeteredCounterIncreaseProgress",
)
VALUES = (0, 7, 2**128 - 1)
BUDGETS = (10000, 14479, 14480, 19479, 19480, GAS)
KEY = "223925651276572801467025322450506123433664924558092583619131301620304795732"


def data(root):
    pins = decode(PAIRS.read_bytes())[VERSION][NAME]
    original, casm = pair(root, NAME, pins)
    code = decode(casm.read_bytes())
    same(literal(code), IMAGE.read_text(), "counter proof image, dispatch and syscall sites")
    return original, code


def observe(args, work, original, code):
    inputs, stock = work / "decoded", work / "stock.json"
    run(args.oracle, "class-inputs", original, "-o", inputs)
    run(args.oracle, "class-casm", original, "-o", stock)
    require(decode(stock.read_bytes()) == {k: v for k, v in code.items() if k != "pythonic_hints"},
            "counter runner image differs")
    expected = []
    for value in VALUES:
        calls = [request("constructor", (value, 42))]
        calls += [request("get_counter", expected=[value] if gas >= 19480 else None, gas=gas) for gas in BUDGETS]
        results = reference(args, calls, work / "counter.json", original, inputs, stock)
        same(results[0]["status"], "success", "constructor fixture")
        same(results[0]["effects"][0][3:5], [KEY, str(value)], "constructor's counter value")
        for gas, row in zip(BUDGETS, results[1:], strict=True):
            if gas < 14480:
                payload = [str(int.from_bytes(b"Out of gas", "big"))]
                journal = []
            elif gas < 19480:
                payload = [str(int.from_bytes(b"Syscall out of gas", "big"))]
                left = str(gas - 14480)
                journal = [["StorageRead", left, "0", KEY, left, "1", payload]]
            else:
                payload = [str(value)]
                journal = [["StorageRead", str(gas - 14480), "0", KEY, str(gas - 19480), "0", str(value)]]
            same(row["status"], "panic" if gas < 19480 else "success", "getter status")
            same(row["values"], payload, "getter payload")
            same(row["effects"], journal, "getter journal")
            expected.append(dict(gas=gas, values=row["values"], left=row["gas_counter"], steps=row["steps"],
                                 range=[row["builtins"]["range_check_builtin"]], records=len(row["effects"]),
                                 panic=row["status"] == "panic"))
    return expected


def constructors(args, work, original):
    expected = []
    for n, a in ((0, 0), (7, 42), (2**128 - 1, 2**251 - 1)):
        for gas in (10000, 25749, 25750, 30749, 30750, 35749, 35750, GAS):
            calls = [request("constructor", [n, a], None if gas < 35750 else [], gas),
                     request("get_counter", expected=[0 if gas < 35750 else n])]
            row, readback = reference(args, calls, work / "constructor.json", original,
                                      work / "decoded", work / "stock.json")
            same(row["status"], "panic" if gas < 35750 else "success", "constructor status")
            same(readback["status"], "success", "constructor readback")
            expected.append(dict(gas=gas, values=row["values"], left=row["gas_counter"], steps=row["steps"],
                                 range=[row["builtins"]["range_check_builtin"]], effects=row["effects"],
                                 panic=row["status"] == "panic", readback=readback["values"]))
    return expected


def decrease(args, work, original):
    expected = []
    for n, a in ((0, 0), (1, 77), (2**128 - 1, 2**251 - 1)):
        budgets = (10000, 63399, 63400, 68399, 68400, 129399, 129400, GAS)
        calls = [request("constructor", [7, a])]
        for gas in budgets:
            calls.extend((request("decrease_counter", [n], None, gas), request("get_counter", expected=[7])))
        rows = reference(args, calls, work / "decrease.json", original, work / "decoded",
                         work / "stock.json", empty_deployments=True)
        same(rows[0]["status"], "success", "decrease fixture")
        for gas, row, readback in zip(budgets, rows[1::2], rows[2::2], strict=True):
            same(row["status"], "panic", "decrease in empty registry")
            same(readback["status"], "success", "decrease readback")
            expected.append(dict(gas=gas, values=row["values"], left=row["gas_counter"], steps=row["steps"],
                                 range=[row["builtins"]["range_check_builtin"]], effects=row["effects"],
                                 panic=True, readback=readback["values"]))
    return expected


def increase(args, work, original):
    expected = []
    top = 2**128 - 1
    for value, amount in ((7, 1), (0, top), (top, 0), (top, 1), (top, top)):
        for gas in (10000, 38989, 38990, 43989, 43990, 48989, 48990, 49989, 49990, GAS):
            commits = gas >= 49990 and value + amount <= top
            calls = [request("constructor", [value, 42]),
                     request("increase_counter", [amount], [] if commits else None, gas),
                     request("get_counter", expected=[value + amount if commits else value])]
            start, row, readback = reference(args, calls, work / "increase.json", original,
                                             work / "decoded", work / "stock.json")
            same(start["status"], "success", "increase fixture")
            same(row["status"], "success" if commits else "panic", "increase status")
            same(readback["status"], "success", "increase readback")
            expected.append(dict(gas=gas, values=row["values"], left=row["gas_counter"], steps=row["steps"],
                                 range=[row["builtins"]["range_check_builtin"]], effects=row["effects"],
                                 panic=row["status"] == "panic", readback=readback["values"]))
    return expected


def client(lean, env, filename="MeteredCounterBudgetClient.lean"):
    cmd = [lean, "-j1", "-s65536", "-DwarningAsError=true", "-DautoImplicit=false"]
    result = subprocess.run(cmd + ["--run", filename], check=True, env=env,
                            cwd=IMAGE.parent, timeout=300, stdout=subprocess.PIPE, text=True)
    rows = []
    for line in result.stdout.splitlines():
        if line.startswith("{"):
            rows.append(json.loads(line))
        else:
            print(line)
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("vm-root", "oracle", "runner"):
        parser.add_argument(f"--{arg}", required=True, type=Path)
    parser.add_argument("--classes", type=Path, help="pinned cairo-lang-starknet test_data")
    args = parser.parse_args()
    original, code = data(args.classes or fixture_root(VERSION))
    with tempfile.TemporaryDirectory(prefix="hc-counter-") as tmp:
        work = Path(tmp)
        expected = observe(args, work, original, code)
        constructed = constructors(args, work, original)
        decreased = decrease(args, work, original)
        increased = increase(args, work, original)
        lean, env = prepare(args.vm_root.resolve(), work, ROOTS, VM_PIN)
        for name in MODULES:
            subprocess.run([lean, "-j1", "-s65536", "-DwarningAsError=true", "-DautoImplicit=false",
                            "-o", work / f"{name}.olean", f"{name}.lean"], check=True, env=env,
                           cwd=IMAGE.parent, timeout=900)
        same(client(lean, env), expected, "counter getter receipts")
        successes = [{k: v for k, v in row.items() if k not in {"panic", "records"}}
                     for row in expected if not row["panic"]]
        same(client(lean, env, "MeteredCounterClient.lean"), successes, "funded adversarial controls")
        same(client(lean, env, "MeteredCounterConstructorClient.lean"), constructed, "constructor receipts")
        same(client(lean, env, "MeteredCounterDecreaseClient.lean"), decreased, "decrease receipts")
        same(client(lean, env, "MeteredCounterIncreaseClient.lean"), increased, "increase receipts")
    count = len(expected) + len(constructed) + len(decreased) + len(increased)
    print(f"{NAME} exact typed entries (empty-registry decrease), {count} runner"
          " comparisons and negative controls passed")


if __name__ == "__main__":
    main()
