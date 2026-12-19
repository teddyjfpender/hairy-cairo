"""Cross-check the original compiled images against a separate Lean Cairo VM."""

import argparse
import json
import tempfile
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_closed  # noqa: E402
import check_control_flow  # noqa: E402
import check_open_add  # noqa: E402
from lean_execution import PRIME, RET, require, session  # noqa: E402


def controls(vm):
    push = 5189976364521848832
    words = (push, 42, RET)
    require(vm.request(words, 0, 2) == {
        "registers": [[1, 6, 6], [3, 7, 6]],
        "memory": ["0", str(push), "42", str(RET), "7", "7", "42"],
    }, "unexpected constant trace or relocation")
    for code, entry, fuel, expected in [
        (words, 0, 1, "fuel"),
        (words, 0, 4098, "limits"),
        (words, 3, 2, "limits"),
        ((PRIME, RET), 0, 2, "noncanonical word"),
        (("01", RET), 0, 2, "request"),
        ((2**63, RET), 0, 2, "invalidInstruction"),
        (words, 1, 3, "invalidAddress"),
    ]:
        result = vm.request(code, entry, fuel)
        require(set(result) == {"error"} and expected in result["error"],
                f"wrong VM refusal for {code} at {entry} with fuel {fuel}: {result}")


def range_controls(vm, code):
    """Only a returned CPU trace can support a range-check refusal."""
    def changed(offset, word):
        result = code.copy()
        result[offset] = word
        return result

    cases = [
        (code, 7, 0, 0, 1, "arguments"),
        (code, 16, 0, 0, 1, "hint layout"),
        (code, 8, 256, 0, 1, "arguments"),
        (code, 8, 0, 256, 1, "arguments"),
        (code, 8, 0, 0, 2, "arguments"),
        (code, 8, 0, 0, "01", "request"),
        (code, 8, 0, 0, -1, "request"),
        (changed(0, 0), 8, 0, 0, 1, "hint layout"),
        (changed(4, 255), 8, 0, 0, 1, "hint layout"),
        (changed(2, PRIME), 8, 0, 0, 1, "noncanonical word"),
        (changed(8, 2**63), 8, 0, 0, 1, "invalidInstruction"),
        (changed(2, 2**63), 8, 255, 0, 0, "invalidInstruction"),
        (changed(8, 2**63), 8, 255, 1, 1, "invalidInstruction"),
        (changed(13, 2), 8, 0, 0, 1, "stop pointer"),
        (changed(17, 2**63), 8, 0, 0, 1, "invalidInstruction"),
        (changed(16, 2), 8, 0, 0, 1, "return shape"),
    ]
    for words, bits, x, y, flag, reason in cases:
        result = vm.range_add(words, bits, x, y, flag)
        require(set(result) == {"error"} and reason in result["error"],
                f"expected VM error {reason} for u{bits}({x}, {y}) flag {flag}, got {result}")
    return len(cases)


def check_range_add(vm, closed):
    """Give the external VM a single untrusted hint bit. It computes all other cells."""
    tools = check_closed.parse_tools(closed)
    args = argparse.Namespace(hs=tools.hs, checker=tools.checker, hc=tools.rust,
                              oracle=tools.current, legacy_oracle=tools.legacy)
    counts = {"ok": 0, "rejected-range-check": 0}
    steps = invalid = 0

    def compare(work, bits, tests, paths):
        nonlocal steps, invalid
        code = list(map(int, json.loads((work / "program.casm.json").read_bytes())["bytecode"]))
        if work.name == "native-2.22.0-u8":
            invalid += range_controls(vm, code)
        for name, case in tests.items():
            if name == "missing-zero":
                # No caller-selected memory image enters the external VM.
                continue
            rc, x, y = [int(cell) for (cell,) in case["args"]]
            carry = int((x + y >= 1 << bits) != name.startswith("wrong-"))
            result = vm.range_add(code, bits, x, y, 1 - carry)
            status = "rejected-range-check" if name.startswith("wrong-") else "ok"
            pcs = paths[name]
            # The segmented wrapper adds three pushes, CALL, a pointer copy and RET.
            expected = {"status": status, "checked": case["memory"][rc],
                        "value": str((x + y - (carry << bits)) % PRIME), "carry": str(carry),
                        "rc": 1, "pcs": pcs, "steps": len(pcs) + 6}
            require(result == expected and type(result["rc"]) is int and
                    all(type(i) is int for i in result["pcs"]),
                    f"{work.name}/{name}: expected {expected}, got {result}")
            counts[status] += 1
            steps += len(pcs) + 6

    with tempfile.TemporaryDirectory(prefix="hc-vm-add-") as tmp:
        check_open_add.exercise(args, Path(tmp) / "cases", compare=compare)
    require(counts == {"ok": 80, "rejected-range-check": 40} and steps == 1740 and invalid == 16,
            f"unexpected external addition coverage {counts}, {steps} CPU steps, {invalid} errors")
    print(f"cairo-vm-lean range checks passed {counts['ok']} runs and rejected "
          f"{counts['rejected-range-check']} wrong branches after {steps} total CPU steps. "
          f"Distinguished {invalid} malformed requests or VM errors.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--vm-root", type=Path, required=True)
    parser.add_argument("--ocaml", type=Path, help="also compare independent register and memory traces")
    args, closed = parser.parse_known_args()
    shared = ["--ocaml", str(args.ocaml.resolve(strict=True))] if args.ocaml else []
    with session(args.vm_root) as vm:
        exercise(vm, shared, closed)


def exercise(vm, shared, closed):
    controls(vm)
    check_range_add(vm, closed)
    if shared:
        count = check_control_flow.main(compare=vm.compare, argv=shared)
    else:
        count = check_control_flow.main(argv=[], run_image=vm.run_image)
    require(count == vm.images == 32 and vm.steps == 656 and vm.cells == 1504,
            "missing cross-checked control-flow observations")
    check_closed.main([*closed, *shared], lean_vm=vm)
    require((vm.images, vm.steps, vm.cells) == (113, 3167, 8823),
            f"review changed VM coverage: {vm.images} images, {vm.steps} steps, {vm.cells} cells")
    print(f"cairo-vm-lean passed {vm.images} runs, {vm.steps} instructions including RET, "
          f"{vm.cells} relocated cells, 7 VM refusals.")


if __name__ == "__main__":
    main()
