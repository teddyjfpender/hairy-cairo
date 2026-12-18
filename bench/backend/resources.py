"""Extract numeric test and per-call metrics from two detailed Foundry traces.

Run the same fixture set once for Sierra gas and once for Cairo steps.
No calldata, output values, events, addresses or contract source are copied.
"""
import argparse
import json
from pathlib import Path
import re
from statistics import median


def extract(log, contract, selector, *, gas):
    text = log.read_text()
    summary = re.findall(r"^Tests: (\d+) passed, (\d+) failed", text, re.M)
    if len(summary) != 1 or summary[0][1] != "0":
        raise ValueError("expected one successful Foundry suite")
    if gas:
        passing = re.findall(r"^\[PASS\] (\S+) [^\n]*\n\s*sierra gas: (\d+)", text, re.M)
        tests = {name: {"sierra_gas": int(amount)} for name, amount in passing}
    else:
        passing = re.findall(r"^\[PASS\] (\S+) [^\n]*\n\s*steps: (\d+)\n\s*memory holes: (\d+)\n"
                             r"\s*builtins: ([^\n]*)", text, re.M)
        tests = {name: {"steps": int(steps), "memory_holes": int(holes),
                        "builtins": {k: int(v) for k, v in re.findall(r"Builtin\((\w+)\): (\d+)", line)}}
                 for name, steps, holes, line in passing}
    if len(tests) != int(summary[0][0]) or len(passing) != len(tests):
        raise ValueError("missing or duplicate test resources")
    seen = set()
    for block in text.split("[test name] ")[1:]:
        name = block.splitlines()[0].strip()
        if name in seen or name not in tests:
            raise ValueError("unmatched trace")
        seen.add(name)
        calls = []
        for segment in block.split("[selector] ")[1:]:
            if segment.splitlines()[0].strip() != selector:
                continue
            if not segment.splitlines()[1].endswith("[contract name] " + contract):
                continue
            match = re.search(r"\[L2 gas\] (\d+)", segment)
            if not match:
                raise ValueError(f"missing L2 gas for {name}")
            calls.append(int(match[1]))
        tests[name]["calls_l2_gas"] = calls
    if seen != tests.keys():
        raise ValueError("missing test trace")
    return tests


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("gas", "steps", "out"):
        parser.add_argument("--" + key, type=Path, required=True)
    parser.add_argument("--contract", required=True)
    parser.add_argument("--selector", required=True)
    args = parser.parse_args()
    gas = extract(args.gas, args.contract, args.selector, gas=True)
    steps = extract(args.steps, args.contract, args.selector, gas=False)
    if not gas or gas.keys() != steps.keys():
        raise ValueError("test names differ across resource modes")
    for name, row in steps.items():
        if len(row.pop("calls_l2_gas")) != len(gas[name]["calls_l2_gas"]):
            raise ValueError("different number of traced calls")
        row.update(gas[name])
    values = [v for row in steps.values() for v in row["calls_l2_gas"]]
    if not values:
        raise ValueError("no matching calls")
    report = {"contract": args.contract, "selector": args.selector, "tests": steps,
              "scope": "Local stock Foundry. Steps, memory and builtins include the entire test. "
                       "L2 gas is per traced call in the separate Sierra gas run."}
    with args.out.open("x") as output:
        output.write(json.dumps(report, sort_keys=True, indent=2) + "\n")
    print(f"{len(steps)} tests, {len(values)} calls. L2 gas min/median/max "
          f"{min(values)}/{median(values)}/{max(values)}")


if __name__ == "__main__":
    main()
