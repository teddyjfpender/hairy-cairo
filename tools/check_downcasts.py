"""Check full-field downcast intervals against the pinned Sierra compiler."""

import json
from pathlib import Path
import subprocess

PRIME = 2**251 + 17 * 2**192 + 1
LIMIT = PRIME % (2**128 - 1)
SENTINEL = 314159


def source(lower: int, upper: int) -> str:
    """Use inclusive bounds in Sierra, and return the original felt or a sentinel."""
    return f"""type felt252 = felt252 [storable: true, drop: true, dup: true, zero_sized: false];
type GasBuiltin = GasBuiltin [storable: true, drop: false, dup: false, zero_sized: false];
type RangeCheck = RangeCheck [storable: true, drop: false, dup: false, zero_sized: false];
type B = BoundedInt<{lower}, {upper}> [storable: true, drop: true, dup: true, zero_sized: false];

libfunc narrow = downcast<felt252, B>;
libfunc widen = upcast<B, felt252>;
libfunc failed = felt252_const<{SENTINEL}>;
libfunc align = branch_align;
libfunc refund = redeposit_gas;
libfunc store_gas = store_temp<GasBuiltin>;
libfunc store_rc = store_temp<RangeCheck>;
libfunc store_felt = store_temp<felt252>;

start:
narrow(rc, arg) {{ fallthrough(next, small) miss(other) }};
align() -> ();
refund(gas) -> (change);
widen(small) -> (value);
store_rc(next) -> (out_rc);
store_gas(change) -> (out_gas);
store_felt(value) -> (out);
return(out_rc, out_gas, out);
miss:
align() -> ();
refund(gas) -> (failure_change);
failed() -> (sentinel);
store_rc(other) -> (err_rc);
store_gas(failure_change) -> (err_gas);
store_felt(sentinel) -> (err);
return(err_rc, err_gas, err);

demo::main@start(rc: RangeCheck, gas: GasBuiltin, arg: felt252) -> (RangeCheck, GasBuiltin, felt252);
"""


def command(*argv, valid=True):
    result = subprocess.run(argv, capture_output=True, timeout=30)
    clean_refusal = result.returncode == 1 and b"downcast" in result.stderr.lower()
    if (valid and result.returncode) or (not valid and not clean_refusal):
        raise ValueError(f"{argv[:3]} gave {result.returncode}, {result.stderr.decode()[:220]}")
    return result.stdout


def check(work: Path, oracle: Path, compilers: list[Path], read_casm) -> None:
    work.mkdir(exist_ok=True)
    # Sierra bounds are inclusive. The last two casts exceed the strict
    # complementary-range constraint. The preceding cast is its largest
    # accepted interval. Other cases exercise zero and nonzero adjustments.
    intervals = [(0, 12), (-23, -1), (-19, 33), (11, 17), (2**128 - 13, 2**128 - 1),
                 (0, LIMIT - 2), (0, LIMIT - 1), (0, 2**128 - 1)]
    for index, (lower, upper) in enumerate(intervals):
        accepted = upper - lower + 1 < LIMIT
        text = work / f"cast_{index}.sierra"
        text.write_text(source(lower, upper), encoding="utf8")
        program = text.with_suffix(".sierra.json")
        reference = text.with_suffix(".oracle.casm")
        command(oracle, "assemble", text, "-o", program)
        command(oracle, "casm", program, "-o", reference, valid=accepted)
        costs = text.with_suffix(".oracle.gas")
        if accepted:
            command(oracle, "gas-meta", program, "-o", costs)
            if not json.loads(costs.read_bytes())["gas"]:
                raise ValueError(f"{text.name} did not exercise branch gas accounting")
        for compiler in compilers:
            actual = text.with_suffix(f".{compiler.name}.casm")
            gas = text.with_suffix(f".{compiler.name}.gas")
            for path in (text, program):
                options = ["--gas-meta", gas] if path == program else []
                command(compiler, "compile-sierra", path, "-o", actual, *options, valid=accepted)
                if not accepted and (actual.exists() or gas.exists()):
                    raise ValueError(f"{compiler.name} wrote artifacts after rejecting {path.name}")
                if accepted and options and gas.read_bytes() != costs.read_bytes():
                    raise ValueError(f"{compiler.name} downcast gas mismatch on {path.name}")
                if accepted and read_casm(reference) != read_casm(actual):
                    raise ValueError(f"{compiler.name} downcast mismatch on {path.name}")
        if accepted:
            for n in (lower - 1, lower, upper, upper + 1):
                arg = n % PRIME
                expected = arg if lower <= n <= upper else SENTINEL
                out = json.loads(command(oracle, "run", program, "--arg", str(arg)))
                if out["status"] != "success" or list(map(int, out["values"])) != [expected]:
                    raise ValueError(f"{text.name} downcast of {arg} did not give {expected}")

    print("direct Sierra downcasts passed 24 VM probes, six gas comparisons and two rejections")
