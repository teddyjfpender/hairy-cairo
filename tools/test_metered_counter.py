"""Rebuild the exact counter proof and compare getter receipts with Cairo 2.22.0.

Run from the Hairy Cairo root with pinned cairo-vm-lean and the same oracle
and O2 runner as make test-contract-vm. The constructor provides fixture
storage. This test does not grant a proof for the constructor.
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
        lean, env = prepare(args.vm_root.resolve(), work, ROOTS, VM_PIN)
        for name in MODULES:
            subprocess.run([lean, "-j1", "-s65536", "-DwarningAsError=true", "-DautoImplicit=false",
                            "-o", work / f"{name}.olean", f"{name}.lean"], check=True, env=env,
                           cwd=IMAGE.parent, timeout=900)
        same(client(lean, env), expected, "counter getter receipts")
        successes = [{k: v for k, v in row.items() if k not in {"panic", "records"}}
                     for row in expected if not row["panic"]]
        same(client(lean, env, "MeteredCounterClient.lean"), successes, "funded adversarial controls")
    print(f"{NAME} exact typed getter theorem, {len(expected)} runner comparisons and negative controls passed")


if __name__ == "__main__":
    main()
