"""Compare a getter report's public observations with the stock Cairo testing runner.

The report is untrusted input. This finite cross-check does not replay a proof.
Only the selected cells agree between the initialized token and the Lean
examples. The rest of their physical worlds are deliberately different.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_class_binding import Rejected, decode, digest, require, same  # noqa: E402
from check_contract_vm import reference  # noqa: E402
from test_metered_oz import FORMAT, LIMITS, bind, checked, frozen, slots  # noqa: E402

ADDRESS = str(2**251 - 1)
PANIC = str(int.from_bytes(b"Syscall out of gas", "big"))


def cases():
    calls = []

    def send(name, gas, address="777", caller="33", data=()):
        calls.append(dict(name=name, gas=gas, address=address, caller=caller, calldata=list(data),
                          probe_status=True))

    for name, (minimum, *_) in LIMITS.items():
        for gas in (minimum - 1, minimum, 2**40):
            send(name, gas)
    # Token, TKN, 4 + (2^128−1)·2^128 supply, recipient 11, maximal owner.
    send("constructor", 2**40, ADDRESS, ADDRESS,
         ["0", "362646562158", "5", "0", "5524302", "3", "4", str(2**128-1), "11", ADDRESS])
    for name, (minimum, *_) in LIMITS.items():
        send(name, minimum, ADDRESS, ADDRESS)
    return calls


def compare(report, pins, projection, dispatch, calls, results):
    for key, expected in (("format", FORMAT), ("status", "proved_for_metered_getters"),
                          ("class_sha256", pins["source"]), ("casm_sha256", pins["compiled"]),
                          ("projection_sha256", projection)):
        same(report[key], expected, f"unexpected report {key}")
    same(len(report["examples"]), 3, "expected all three getter examples")
    for i, (call, observed) in enumerate(zip(calls, results, strict=True)):
        name, budget = call["name"], call["gas"]
        same(observed["name"], name, "wrong getter order")
        ctx = observed["execution_context"]
        same([ctx[k] for k in ("caller_address", "contract_address", "entry_point_selector")],
             [call["caller"], call["address"], dispatch[name]["selector"]], "unbound invocation")
        if name == "constructor":
            same(observed["status"], "success", "token setup failed")
            continue
        minimum, cost, steps, used = LIMITS[name]
        keys = slots(pins, name)
        same([op[0] for op in observed["effects"]], ["StorageRead"] * len(keys), "wrong syscalls")
        same([op[3] for op in observed["effects"]], keys, "wrong storage keys")
        if budget < minimum:
            same([observed[k] for k in ("status", "values", "gas_counter")],
                 ["panic", [PANIC], 4999], "expected a storage gas failure")
            same(observed["effects"][-1][4:], ["4999", "1", [PANIC]], "changed gas failure")
            continue
        words = ["0"] * len(keys)
        if i >= 10:
            row = report["examples"][i-10]
            checked(row, dict(entry=name, caller=ADDRESS, address=ADDRESS, budget=str(minimum),
                              step_limit=steps, **row["before"]), pins, dispatch)
            words = row["return_words"]
        same([observed[k] for k in ("status", "values", "steps", "gas_consumed", "gas_counter")],
             ["success", words, steps, cost, budget-cost], f"{name} disagrees with getter profile")
        same(observed["builtins"], {"range_check_builtin": used}, "range-check disagreement")
        responses = []
        for j, (key, value) in enumerate(zip(keys, words, strict=True)):
            counter = budget - minimum + 5000 * (len(keys)-j)
            responses.append(["StorageRead", str(counter), "0", key, str(counter-5000), "0", value])
        same(observed["effects"], responses, "wrong storage responses")


def run(args):
    pair, pins = frozen(args.source, args.casm)
    raw = args.report.read_bytes()
    report = decode(raw)
    calls = cases()
    with tempfile.TemporaryDirectory(prefix="hc-oz-runner-") as work:
        folder = Path(work)
        _, dispatch, projection = bind(args.oracle, folder, pair, pins, None, False)
        results = reference(args, calls, folder / "plan.json", folder / "class.json",
                            folder / "decoded", folder / "stock.json")
    compare(report, pins, projection, dispatch, calls, results)
    changed = decode(raw)
    changed["examples"][1]["reads"].reverse()
    try:
        compare(changed, pins, projection, dispatch, calls, results)
    except Rejected:
        return dict(status="matched_getter_observations", report_sha256=digest(raw),
                    projection_sha256=projection, calls=len(calls), gas_panics=3,
                    matched_examples=3, rejected_swapped_reads=True, proof_rechecked=False)
    raise Rejected("accepted swapped report reads")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--class", type=Path, dest="source", required=True)
    for flag in ("casm", "oracle", "runner", "report"):
        parser.add_argument("--" + flag, type=Path, required=True)
    try:
        print(json.dumps(run(parser.parse_args()), sort_keys=True))
    except (ValueError, KeyError, TypeError, IndexError, OSError, subprocess.SubprocessError) as error:
        print("[OBL-OZ-RUNNER] " + " ".join(str(error).split()), file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
