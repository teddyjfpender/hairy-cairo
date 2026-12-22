#!/usr/bin/env python3
"""Compare the platform of the end-to-end claim with runs of Cairo 2.22.0.

The oracle compiles unsigned addition and runs it. Lean evaluates `direct` on a memory laid out here,
in the frame that the runner's entry code gives the function. Values, steps, range checks and program
counters must agree. The runner's report has no memory, so the memory is this script's own.
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import random
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_open_add import PRIME, WIDTHS, files, require, run  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
# Words of the runner's entry code before this function: its pushes, the call and `ret`.
WRAPPER = 6


def compile_program(oracle, work, bits):
    work.mkdir()
    source = work / "input.cairo"
    source.write_text("use core::num::traits::OverflowingAdd;\n"
                      f"fn main(x: u{bits}, y: u{bits}) -> (u{bits}, bool) {{ x.overflowing_add(y) }}\n")
    s, c, cert = files(work)
    run(oracle, "compile", source, "--no-gas", "-o", s)
    run(oracle, "casm", s, "--no-gas", "-o", c)
    run(oracle, "cert", s, "--claims", "registry", "-o", cert)
    return [int(w) for w in json.loads(c.read_bytes())["bytecode"]]


def runner_place(size):
    """Entry code at 1, the function after it, then the stack and the range-check segment."""
    base = 1 + WRAPPER
    saved = base + size + 5
    return {"base": base, "saved": saved, "fp": saved + 5, "halt": base - 1, "cursor": saved + 11}


def far_place(size):
    """A return address above the code, and segments with gaps."""
    return {"base": 40, "saved": 3, "fp": size + 90, "halt": size + 40, "cursor": size + 300}


def frame(bits, x, y, cursor, wrong_arm=False):
    """The six cells above `fp` and the checked cell."""
    limit = 1 << bits
    carry = (x + y >= limit) != wrong_arm
    if carry:
        z = (x + y - limit) % PRIME
        return [0, x + y, z, cursor + 1, z, 1], z
    z = x + y
    if bits == 128:
        return [1, z, 0, cursor + 1, z, 0], z
    return [1, z + 2**128 - limit, z, cursor + 1, z, 0], z + 2**128 - limit


def case(code, place, bits, x, y, wrong_arm=False):
    cells, checked = frame(bits, x, y, place["cursor"], wrong_arm)
    memory = [0] * (place["cursor"] + 1)
    memory[place["base"]:place["base"] + len(code)] = [w % PRIME for w in code]
    low = place["fp"] - 5
    memory[low:low + 11] = [place["cursor"], x, y, place["saved"], place["halt"], *cells]
    memory[place["cursor"]] = checked
    return {**{k: str(v) for k, v in place.items()}, "x": str(x), "y": str(y),
            "memory": list(map(str, memory))}


def evaluate(work, cases, casm=None, cert=None):
    s, c, t = files(work)
    job = work / "cases.json"
    job.write_text(json.dumps({"source": str(work / "input.cairo"), "sierra": str(s),
                               "casm": str(casm or c), "cert": str(cert or t), "cases": cases}))
    return json.loads(run("lake", "env", "lean", "--run", str(ROOT / "tools/check_end_to_end.lean"),
                          str(job), cwd=ROOT / "checker", timeout=600))


def reference(oracle, work, x, y):
    return json.loads(run(oracle, "run", files(work)[0], "--no-gas", "--trace",
                          "--arg", str(x), "--arg", str(y)))


def compare(lean, vm):
    """One Lean result against one report of the 2.22.0 runner."""
    require(lean.get("accepted") is True and lean["prescribed"] is True, f"not accepted: {lean}")
    require((lean["status"], lean["values"]) == (vm["status"], vm["values"]), "different outcome")
    require(lean["steps"] == vm["resources"]["steps"], "different steps")
    builtins = vm["resources"]["builtins"]
    require(builtins == {"range_check_builtin": lean["range_checks"]}, "different builtin counts")
    require(lean["pcs"] == vm["pcs"], "different program counters")


def refused(result, reason):
    require(result == {"accepted": False, "reason": reason}, f"expected {reason}, got {result}")


def operands(bits):
    top = (1 << bits) - 1
    rng = random.Random(bits)
    return [(0, 0), (top, 0), (0, top), (top, 1), (top, top), (top // 2, top - top // 2),
            *((rng.randrange(top + 1), rng.randrange(top + 1)) for _ in range(4))]


def comparator_controls(lean, vm):
    """A comparison that cannot fail proves nothing."""
    changes = [
        ({"values": ["7", "0"]}, {}), ({"steps": lean["steps"] + 1}, {}),
        ({"range_checks": 2}, {}), ({"pcs": lean["pcs"][1:]}, {}), ({"accepted": False}, {}),
        ({}, {"status": "panic"}),
    ]
    for left, right in changes:
        try:
            compare({**lean, **left}, {**vm, **right})
        except ValueError:
            continue
        raise ValueError(f"the comparison accepted {left or right}")
    return len(changes)


def exercise(oracle, work, bits):
    code = compile_program(oracle, work, bits)
    pairs = operands(bits)
    places = [runner_place(len(code)), far_place(len(code))]
    good = [case(code, place, bits, x, y) for place in places for x, y in pairs]
    top = (1 << bits) - 1
    near = places[0]
    changed = case(code, near, bits, 1, 2)
    changed["memory"][near["fp"] - 4] = "5"
    stuck = case(code, near, bits, 1, 2)
    stuck["memory"][near["fp"] + 4] = "9"
    bad = [
        (case(code, near, bits, top, 0, wrong_arm=True), "range rule"),
        (case(code, near, bits, top, 1, wrong_arm=True), "range rule"),
        (case(code, {**near, "halt": near["base"] + 5}, bits, 1, 2), "placement"),
        (changed, "public cells"),
        (stuck, "run"),
    ]
    report = evaluate(work, good + [c for c, _ in bad])
    require(report["receipt"] is True and report["extra"] is True and report["bits"] == bits,
            f"receipt refused for u{bits}")
    results = report["results"]
    require(len(results) == len(good) + len(bad), "missing results")
    runs = {pair: reference(oracle, work, *pair) for pair in pairs}
    for k, result in enumerate(results[:len(good)]):
        compare(result, runs[pairs[k % len(pairs)]])
    for result, (_, reason) in zip(results[len(good):], bad):
        refused(result, reason)
    controls = comparator_controls(results[0], runs[pairs[0]])

    # One changed word, and one changed entry point. The receipt must not verify.
    casm = json.loads(files(work)[1].read_bytes())
    flag = max(i for i in range(len(code) - 7) if code[i] == 0)
    casm["bytecode"][flag] = type(casm["bytecode"][flag])(1)
    other = work / "changed.casm.json"
    other.write_text(json.dumps(casm))
    require(evaluate(work, [], casm=other)["receipt"] is False, "accepted a changed word")
    cert = json.loads(files(work)[2].read_bytes())
    other = work / "changed.cert.json"
    require([f["entry_pc"] for f in cert["functions"]] == [0], "unexpected entry table")
    cert["functions"][0]["entry_pc"] = 1
    other.write_text(json.dumps(cert))
    require(evaluate(work, [], cert=other)["receipt"] is False, "accepted a changed entry point")
    return len(good), len(bad) + controls + 2


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("oracle", type=Path, help="hc-oracle built against Cairo 2.22.0")
    oracle = str(parser.parse_args().oracle.resolve())
    require(run(oracle, "version").strip() == "cairo-lang 2.22.0", "wrong oracle release")
    with tempfile.TemporaryDirectory(prefix="hc-e2e-") as tmp:
        counts = [exercise(oracle, Path(tmp) / f"u{bits}", bits) for bits in WIDTHS]
    require(len(counts) == 5, "missing widths")
    print(f"end-to-end platform agrees with Cairo 2.22.0 on {sum(g for g, _ in counts)} memories "
          f"for {len(counts)} programs. {sum(b for _, b in counts)} controls refused.")


if __name__ == "__main__":
    main()
