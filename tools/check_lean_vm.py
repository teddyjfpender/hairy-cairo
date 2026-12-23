"""Cross-check the original compiled images against a separate Lean Cairo VM."""

import argparse
import json
import tempfile
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_closed  # noqa: E402
import check_automatic_coverage as coverage  # noqa: E402
import check_control_flow  # noqa: E402
import check_open_add  # noqa: E402
from lean_execution import PRIME, RET, require, session  # noqa: E402

LEGACY, CURRENT = check_closed.LEGACY, check_closed.CURRENT

# External images, instructions including RET, and populated cells of each suite.
# The control-flow fixture exists for 2.22.0 only.
PLAIN = {
    CURRENT: {"control-flow": (32, 656, 1504), "closed": (36, 1221, 3557),
              "field": (10, 140, 423), "finite": (49, 289, 1002)},
    LEGACY: {"closed": (48, 1369, 4025), "field": (10, 140, 423), "finite": (49, 289, 1002)},
}


def plain_coverage(vm, versions, *suites):
    """The external VM ran exactly the pinned executions of `suites` on every profile."""
    rows = [PLAIN[v][s] for v in versions for s in suites if s in PLAIN[v]]
    expected = tuple(map(sum, zip(*rows)))
    actual = vm.images, vm.steps, vm.cells
    require(actual == expected, f"unexpected VM coverage after {suites[-1]}: {actual}, expected {expected}")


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


def addition_matrix(legacy):
    """Every image and its legal and wrong runs, with the instructions including the caller.

    The native compiler needs no oracle, so it always builds both profiles.
    """
    products = [("native", CURRENT), ("upstream", CURRENT), ("native", LEGACY)]
    if legacy:
        products.append(("upstream", LEGACY))
    # Six caller instructions. The callee takes 8 on the ordinary arm and 9 on the carry arm.
    ordinary, carry = 14, 15
    runs = {"zero": ordinary, "last": ordinary, "carry": carry, "largest": carry,
            "wrong-carry": carry, "wrong-ordinary": ordinary}
    return {f"{producer}-{version}-u{bits}": runs
            for producer, version in products for bits in check_open_add.WIDTHS}


def check_range_add(vm, closed):
    """Give the external VM a single untrusted hint bit. It computes all other cells."""
    tools = check_closed.parse_tools(closed)
    args = argparse.Namespace(hs=tools.hs, checker=tools.checker, hc=tools.rust,
                              oracle=tools.current, legacy_oracle=tools.legacy)
    counts = {"ok": 0, "rejected-range-check": 0}
    observed = {}
    invalid = 0

    def compare(work, bits, tests, paths):
        nonlocal invalid
        require(work.name not in observed, f"duplicate image {work.name}")
        observed[work.name] = {}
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
            observed[work.name][name] = result["steps"]

    with tempfile.TemporaryDirectory(prefix="hc-vm-add-") as tmp:
        check_open_add.exercise(args, Path(tmp) / "cases", compare=compare)
    expected = addition_matrix(tools.legacy)
    require(observed == expected and invalid == 16,
            f"unexpected external addition coverage {observed}, {invalid} errors")
    # 2.22.0 has 10 images with 40 legal and 20 wrong runs. Native 2.19.6 adds half of that.
    images = 20 if tools.legacy else 15
    steps = sum(n for runs in observed.values() for n in runs.values())
    require((len(observed), counts["ok"], counts["rejected-range-check"], steps) ==
            (images, 4 * images, 2 * images, 87 * images),
            f"unexpected external addition totals {counts}, {steps} CPU steps")
    print(f"cairo-vm-lean range checks passed {counts['ok']} runs of {images} images and rejected "
          f"{counts['rejected-range-check']} wrong branches after {steps} total CPU steps. "
          f"Distinguished {invalid} malformed requests or VM errors.")


def field_runs(vm, ocaml, base, work):
    """Run the real caller once and append a separate caller for each open input."""
    casm = json.loads((base / "felt_arith" / "program.casm.json").read_bytes())
    words = [int(w) % PRIME for w in casm["bytecode"]]
    require(len(words) == 21 and words[19] == PRIME - 18 and words[-1] == RET, "field layout")
    high = PRIME - 1
    pairs = [(0, 0), (1, 0), (0, 1), (1, 1), (high, 0), (0, high), (high, high),
             (PRIME // 2, PRIME // 3), (1234567, 89)]
    runs = []
    for i, (x, y) in enumerate([*pairs, (1234567, 89)]):
        code, instructions = words.copy(), casm["instructions"].copy()
        entry, populated = 14, 36
        if i < len(pairs):
            entry, populated = 21, 43
            push = 5189976364521848832
            code.extend([push, x, push, y, 1226245742482522112, PRIME - 25, RET])
            instructions.extend(check_control_flow.caller_rows(entry))
        trace, memory = vm.run_image(code, entry, 14)
        require(len(trace) == 14 and len(memory) == populated + 1, "field execution extent")
        if ocaml:
            rows, cells = check_control_flow.ocaml_run(ocaml, work / f"vm-{i}", code, entry,
                                                        instructions, 14, populated)
            require(trace == rows and memory == tuple(cells), f"external field VMs disagree on {(x, y)}")
        c = (x * y + x - y) % PRIME
        q = c * pow(7, -1, PRIME) % PRIME
        require(memory[-9:] == (x * y % PRIME, (x * y + x) % PRIME, c, q, c, 0, 0, 0, q),
                f"wrong external field computation on {(x, y)}")
        runs.append({"registers": trace, "memory": memory})
    return runs


def finite_calls(case):
    """Caller first, then every legal open input in verifier order.

    Each row gives arguments, expected output cells, the unwrapped entry,
    total instructions including RET, and populated memory size.
    """
    if case == "boolean_ops":
        yield (), (0, 1, 1, 1, 1, 0), 7, 27, 52
        for x in (0, 1):
            for y in (0, 1):
                yield (x, y), (x & y, x | y, x ^ y), 0, 11, 43
    elif case == "bounded_nonzero":
        yield (), (17,), 2, 5, 13
        for x in range(1, 43):
            yield (x,), (x,), 0, 5, 18
    elif case == "legacy_constants":
        yield (), (PRIME - 11, 0x89abcdef), 0, 3, 9
    else:
        raise ValueError(f"no finite VM template for {case}")


def finite_runs(vm, ocaml, base, work, case):
    """Run the unchanged signed artifact, appending only a caller for open inputs."""
    casm = json.loads((base / case / "program.casm.json").read_bytes())
    runs = []
    for i, (args, expected, target, steps, populated) in enumerate(finite_calls(case)):
        code = [int(w) % PRIME for w in casm["bytecode"]]
        instructions = casm["instructions"].copy()
        entry = target
        if args:
            entry = len(code)
            for x in args:
                instructions.append(dict(pc=len(code), size=2, hints=[]))
                code.extend((5189976364521848832, x))
            instructions.append(dict(pc=len(code), size=2, hints=[]))
            code.extend((1226245742482522112, (target - len(code)) % PRIME))
            instructions.append(dict(pc=len(code), size=1, hints=[]))
            code.append(RET)
        trace, memory = vm.run_image(code, entry, steps)
        require(len(trace) == steps and len(memory) == populated + 1, f"{case}{args}: execution extent")
        require(memory[-len(expected):] == expected, f"{case}{args}: unexpected source result")
        if ocaml:
            rows, cells = check_control_flow.ocaml_run(ocaml, work / f"{case}-{i}", code, entry,
                                                        instructions, steps, populated)
            require(trace == rows and memory == tuple(cells), f"{case}{args}: external VMs disagree")
        runs.append({"registers": trace, "memory": memory})
    return runs


def profiles(tools):
    """The 2.22.0 release profile, and legacy 2.19.6 only when its oracle is given."""
    rows = [(CURRENT, coverage.CURRENT, tools.current)]
    if tools.legacy:
        rows.insert(0, (LEGACY, coverage.LEGACY, tools.legacy))
    return rows


def check_field(vm, shared, closed):
    tools = check_closed.parse_tools(closed)
    ocaml = Path(shared[1]) if shared else None
    for version, base, oracle in profiles(tools):
        coverage.pinned(version, base)
        with tempfile.TemporaryDirectory(prefix="hc-field-vm-") as directory:
            runs = field_runs(vm, ocaml, base, Path(directory))
            result = coverage.measure(tools.checker, oracle, version, base, Path(directory), "felt_arith",
                                      vm_runs=runs, native=(tools.hs, tools.rust))
            require(result["status"] == "typed" and result["source_proof"]["vm_refused"] == 873,
                    f"{version}: missing verified field runs")
    print(f"Verified {len(profiles(tools))} field entries on 10 external runs each and rejected 873 altered traces each.")


def check_finite(vm, shared, closed):
    """Both metered translations must accept the very same external witness."""
    tools = check_closed.parse_tools(closed)
    ocaml = Path(shared[1]) if shared else None
    expected = {"boolean_ops": (5, 474), "bounded_nonzero": (43, 1717), "legacy_constants": (1, 26)}
    for version, base, oracle in profiles(tools):
        coverage.pinned(version, base)
        with tempfile.TemporaryDirectory(prefix="hc-finite-vm-") as directory:
            work = Path(directory)
            for case, (count, rejected) in expected.items():
                runs = finite_runs(vm, ocaml, base, work, case)
                require(len(runs) == count, f"{version}/{case}: missing external executions")
                result = coverage.measure(tools.checker, oracle, version, base, work, case,
                                          vm_runs=runs, native=(tools.hs, tools.rust))
                proof = result["source_proof"]
                require(result["status"] == "typed" and proof["vm_refused"] == rejected
                        and proof["native"]["vm_refused"] == rejected,
                        f"{version}/{case}: missing verified finite runs")
    print(f"Verified 49 finite executions on each of {len(profiles(tools))} profiles and rejected 2,217 changes per producer each.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--vm-root", type=Path, required=True)
    parser.add_argument("--ocaml", type=Path, help="also compare independent register and memory traces")
    args, closed = parser.parse_known_args()
    shared = ["--ocaml", str(args.ocaml.resolve(strict=True))] if args.ocaml else []
    with session(args.vm_root) as vm:
        exercise(vm, shared, closed)


def exercise(vm, shared, closed):
    versions = [version for version, _, _ in profiles(check_closed.parse_tools(closed))]
    controls(vm)
    check_range_add(vm, closed)
    if shared:
        count = check_control_flow.main(compare=vm.compare, argv=shared)
    else:
        count = check_control_flow.main(argv=[], run_image=vm.run_image)
    require(count == vm.images, "missing cross-checked control-flow observations")
    plain_coverage(vm, versions, "control-flow")
    check_closed.main([*closed, *shared], lean_vm=vm)
    plain_coverage(vm, versions, "control-flow", "closed")
    check_field(vm, shared, closed)
    plain_coverage(vm, versions, "control-flow", "closed", "field")
    check_finite(vm, shared, closed)
    plain_coverage(vm, versions, "control-flow", "closed", "field", "finite")
    print(f"cairo-vm-lean passed {vm.images} runs, {vm.steps} instructions including RET, "
          f"{vm.cells} relocated cells, 7 VM refusals.")


if __name__ == "__main__":
    main()
