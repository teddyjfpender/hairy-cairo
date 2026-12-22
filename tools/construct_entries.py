"""Build a checked entry batch from metered artifacts, with no supplied trials.

Argument selection and memory construction are deliberately outside the trust
boundary. The checker must accept the whole semantic certificate and then
construct every entry proof. No hint text is evaluated as code.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from outcome_image import Arithmetic, Oversized, RC, P  # noqa: E402
from semantic_coverage import encoded, require  # noqa: E402


def integer(arg):
    sign, limbs = arg["Value"]
    return sign * sum(x << (32 * i) for i, x in enumerate(limbs))


# A trial has room for one short run. A long loop is stopped by its own meter:
# try the largest amount first, and take the first run that fits.
GAS = [2**40, *(2**k for k in range(20, 9, -1)), 0]


def inhabit(types, widths, ref, depth=64, gas=GAS[0]):
    """Choose one concrete member. Lean independently enforces admissibility."""
    require(depth > 0, "recursive input layout")
    i = ref["id"]
    width = widths[str(i)]
    require(type(width) is int and 0 <= width <= 4096, "invalid input width")
    decl = types[i]
    op, args = decl["generic_id"], decl["generic_args"]

    def member(arg):
        return inhabit(types, widths, arg["Type"], depth - 1, gas)

    if op == "RangeCheck":
        value = [RC]
    elif op == "GasBuiltin":
        value = [gas]
    elif op == "Struct":
        value = [x for arg in args[1:] for x in member(arg)]
    elif op == "Enum":
        variants = args[1:]
        first = member(variants[0])
        # Cairo uses relative jump offsets for larger enums. The payload
        # is right-aligned in the maximum variant width.
        tag = 0 if len(variants) <= 2 else 2 * len(variants) - 1
        value = [tag] + [0] * (width - 1 - len(first)) + first
    elif op == "NonZero":
        value = member(args[0])
        require(any(value), "no nonzero inhabitant found")
    elif op == "BoundedInt":
        lo, hi = map(integer, args)
        value = [min(max(1, lo), hi) % P]
    elif op in {"felt252", "bytes31", "ClassHash", "ContractAddress", "StorageBaseAddress",
                "StorageAddress", "u8", "u16", "u32", "u64", "u128", "i8", "i16", "i32", "i64", "i128"}:
        value = [1]
    else:
        raise ValueError(f"no input constructor for {op}")
    require(len(value) == width, f"wrong input width for {op}")
    return value


def propose(sierra, casm, cert, widths, bindings):
    types = {d["id"]["id"]: d["long_id"] for d in sierra["type_declarations"]}
    calls = []
    for i, (function, frame) in enumerate(zip(sierra["funcs"], cert["functions"], strict=True)):
        params = function["signature"]["param_types"]
        metered = any(types[t["id"]]["generic_id"] == "GasBuiltin" for t in params)
        for gas in GAS if metered else GAS[:1]:
            inputs = [inhabit(types, widths, t, gas=gas) for t in params]
            try:
                cells = Arithmetic(casm, frame["entry_pc"], inputs).build(i)["cells"]
                break
            except Oversized as error:
                refused = error
        else:
            raise refused
        calls.append(dict(index=i, args=inputs, cells=cells))
    require(len(calls) == bindings["functions"] > 0, "empty or incomplete function table")
    return dict(format="hc-execution-seeds/v1", bindings=bindings, calls=calls)


def construct(checker, sierra, casm, cert, meta, costs, lir=()):
    def run(*args):
        result = subprocess.run([checker, *args], capture_output=True, timeout=120)
        require(result.returncode == 0, result.stderr.decode(errors="replace")[:500])
        return json.loads(result.stdout)

    command = ["sierra-casm-semantic", sierra, casm, cert]
    if lir:
        command.extend(["--lir", *lir])
    flags = ["--meta", meta, "--costs", costs, "--json"]
    bindings = run(*command, *flags)
    widths = run("type-sizes", sierra)
    proposal = propose(*(json.loads(path.read_bytes()) for path in (sierra, casm, cert)), widths, bindings)
    with tempfile.TemporaryDirectory() as scratch:
        path = Path(scratch) / "seeds.json"
        data = encoded(proposal)
        path.write_bytes(data)
        receipt = run(*command, "--runs", path, *flags)
    require(receipt["format"] == "hc-check/entry-runs/v2" and receipt["production"] is False and
            receipt["executions_sha256"] == sha256(data).hexdigest() and
            encoded(receipt["bindings"]) == encoded(bindings) and
            receipt["calls"] == receipt["entries"] == len(proposal["calls"]), "detached entry proof")
    return proposal, receipt


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("checker", "sierra", "casm", "cert", "meta", "costs"):
        parser.add_argument(name, type=Path)
    parser.add_argument("--lir", type=Path, nargs=2, metavar=("LIR", "PLACEMENT"), default=())
    options = parser.parse_args()
    seeds, receipt = construct(**vars(options))
    print(encoded(dict(seeds=seeds, receipt=receipt)).decode())


if __name__ == "__main__":
    try:
        main()
    except (ValueError, TypeError, KeyError, IndexError, OSError, ArithmeticError, subprocess.SubprocessError) as error:
        raise SystemExit(f"entry generation refused: {error}") from None
