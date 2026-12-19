"""Cross-check the original compiled images against a separate Lean Cairo VM."""

import argparse
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_closed  # noqa: E402
import check_control_flow  # noqa: E402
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
