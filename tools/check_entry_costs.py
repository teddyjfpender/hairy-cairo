"""Compare fixed entry gas charges with the pinned Sierra solver and CASM backend.

Optional contracts are externally supplied triples of NAME.sierra.json,
NAME.entries.json and NAME.stock.json. The stock file is a Starknet CASM class.
No contract data is stored in the repository.
"""

import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

CORPUS = Path(__file__).resolve().parents[1] / "conformance" / "corpus"
PRIME = 2**251 + 17 * 2**192 + 1

# The callee redeposits its excess. Its caller pays the prescribed cost,
# and can redeposit an excess independently. The last function has no way
# to absorb an excess, so only its true cost (zero) is admissible.
SIERRA = """type GasBuiltin = GasBuiltin [storable: true, drop: false, dup: false, zero_sized: false];
libfunc change = redeposit_gas;
libfunc store = store_temp<GasBuiltin>;
libfunc nested = function_call<user@charge>;

start:
change(gas) -> (next);
store(next) -> (result);
return(result);
caller:
store(gas) -> (argument);
nested(argument) -> (refunded);
change(refunded) -> (left);
store(left) -> (out);
return(out);
plain:
return();

charge@start(gas: GasBuiltin) -> (GasBuiltin);
call_charge@caller(gas: GasBuiltin) -> (GasBuiltin);
zero@plain() -> ();
"""


def run(*args, reject=False):
    p = subprocess.run(args, capture_output=True, timeout=180)
    if reject:
        ok = p.returncode in (1, 2) and b"panicked at" not in p.stderr
    else:
        ok = p.returncode == 0
    if not ok:
        msg = p.stderr.decode(errors="replace").strip()
        raise RuntimeError(f"unexpected exit {p.returncode} from {args}: {msg[:600]}")


def read(path):
    return json.loads(path.read_bytes())


def compare(args, dest, src, entries, *, stock=None, expected=None):
    ref, meta = dest / "oracle.casm.json", dest / "oracle.gas.json"
    extra = ["--entry-costs", entries]
    run(args.oracle, "casm", src, "-o", ref, *extra)
    run(args.oracle, "gas-meta", src, "-o", meta, *extra)
    oracle = read(ref)
    gas = read(meta)
    if gas["sierra_sha256"] != hashlib.sha256(src.read_bytes()).hexdigest():
        raise ValueError("gas metadata does not identify the exact Sierra input")
    if expected is not None:
        amounts = [(r["statement"], r["amount"]) for r in gas["gas"]]
        if amounts != expected:
            raise ValueError(f"expected redeposits {expected}, obtained {amounts}")
    for compiler in (args.hs, args.rust):
        out, info = dest / "compiler.casm.json", dest / "compiler.gas.json"
        run(compiler, "compile-sierra", src, "-o", out, *extra, "--gas-meta", info)
        result = read(out)
        for field in ("instructions", "bytecode"):
            if result[field] != oracle[field]:
                raise ValueError(f"{compiler}: {field} differs from pinned compiler for {src}")
        if info.read_bytes() != meta.read_bytes():
            raise ValueError(f"{compiler}: constrained metadata differs for {src}")
    if stock is not None:
        # The class stores field representatives and structured hints.
        # Detailed hint contents are checked above against the oracle.
        actual = read(stock)
        if int(actual["prime"], 0) != PRIME:
            raise ValueError(f"wrong field for {stock}")
        if [int(x, 0) for x in actual["bytecode"]] != [int(x) % PRIME for x in oracle["bytecode"]]:
            raise ValueError(f"bytecode differs from Starknet class for {src}")
        hints = [(i["pc"], len(i["hints"])) for i in oracle["instructions"] if i["hints"]]
        if hints != [(pc, len(hs)) for pc, hs in actual["hints"]]:
            raise ValueError(f"hint positions or counts differ from Starknet class for {src}")
    return len(oracle["bytecode"])


def negatives(args, dest, src, entries):
    out, info = dest / "preserve", dest / "untouched"
    out.write_bytes(b"preserve")
    invalid = [
        "", "[]", "null", '{"0":0}', '{"8":1}', '{"1":10000}', '{"9":0}',
        '{"0":10000,"0":10001}', '{"00":10000}', r'{"\u0030":10000}', '{"0":0100}',
        '{"0":"1"}', '{"0":1e4}', '{"0":10000.0}', '{"0":-0}', '{"0":-1}', '{"0":+100}',
        '{"0":2147483648}', '{"0":10000,}', '{"0":10000}{}', '{"0":true}',
        '{"18446744073709551616":10000}', '{"0":10000,"3":9000}',
    ]
    for spec in invalid:
        entries.write_text(spec)
        run(args.oracle, "casm", src, "-o", out, "--entry-costs", entries, reject=True)
        for compiler in (args.hs, args.rust):
            run(compiler, "compile", src, "-o", out, "--entry-costs", entries,
                "--gas-meta", info, reject=True)
    entries.write_text('{"0":10000}')
    for compiler in (args.hs, args.rust):
        for flags in (["--no-gas"], ["--claims", "baseline"], ["--claims", "registry"],
                      ["--cert-v1", info], ["--entry-costs", entries]):
            run(compiler, "compile", src, "-o", out, "--entry-costs", entries, *flags, reject=True)
        run(compiler, "compile", src, "-o", entries, "--entry-costs", entries, reject=True)
        run(compiler, "compile", src, "-o", out, "--entry-costs", entries, "--gas-meta", entries,
            reject=True)
    run(args.oracle, "casm", src, "-o", out, "--entry-costs", entries, "--no-gas", reject=True)
    if out.read_bytes() != b"preserve" or info.exists() or entries.read_text() != '{"0":10000}':
        raise ValueError("a refused command modified the cost input or emitted an artifact")
    return len(invalid)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("oracle", "hs", "rust"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--contracts", type=Path, help="compare external Sierra/cost/stock triples")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="hc-entry-") as work:
        dest = Path(work)
        text, src, entries = dest / "case.sierra", dest / "case.sierra.json", dest / "costs.json"
        text.write_text(SIERRA)
        run(args.oracle, "assemble", text, "-o", src)
        cases = [
            ("{}", 0, 0), ('{"0":10000}', 9900, 0), ('{"3":10000}', 0, 9500),
            (' { "3" : 20000,\n "8":0,\t "0":10000 } \r\n', 9900, 9600),
            ('{"3":2147483647}', 0, 2147483147),
        ]
        for spec, first, second in cases:
            entries.write_text(spec)
            compare(args, dest, src, entries, expected=[(0, first), (5, second)])
        # Cover recursive calls, withdrawal, reserve branches and builtin pre-costs.
        examples = ("recursion_fib", "boxed_enum_gas", "pedersen_hash", "poseidon_hash", "loop_sum")
        entries.write_text('{"0":10000}')
        for example in examples:
            compare(args, dest, CORPUS / example / "program.sierra.json", entries)
        rejected = negatives(args, dest, src, entries)
        print(f"Entry costs matched on {len(cases) + len(examples)} programs/configurations. "
              f"Rejected {rejected} invalid maps, conflicting flags and output aliases.")
        if args.contracts:
            sources = sorted(args.contracts.glob("*.sierra.json"))
            if not sources:
                raise ValueError(f"no Sierra files under {args.contracts}")
            words = 0
            for source in sources:
                stem = source.name.removesuffix(".sierra.json")
                words += compare(args, dest, source, args.contracts / f"{stem}.entries.json",
                                 stock=args.contracts / f"{stem}.stock.json")
            print(f"All {len(sources)} external classes matched across {words} field words.")


if __name__ == "__main__":
    main()
