"""Check the six non-modular builtin record families on segmented Starknet OS PIEs.

Use the pinned cairo-lang environment and pair each SHA-256 with check_os_replay.py.
This reads observations, not public proof inputs. See docs/spec/os-records.md.
"""
import argparse
from functools import lru_cache
import hashlib
from importlib.metadata import version
import io
import json
from pathlib import Path
import struct
import sys
from types import SimpleNamespace
import zipfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_os_replay import (  # noqa: E402
    FIXTURES, TRACKED, WIDTH, compare_sites, need, provenance,
)
from check_os_snapshot import MAIN_BUILTINS, PRIME, SNAPSHOT  # noqa: E402

CELL = struct.Struct("<Q32s")
INPUTS = dict(range_check=1, range_check96=1, pedersen=2, poseidon=3, bitwise=2, ec_op=5)


def references():
    """Call cairo-lang directly, independently of the Rust VM used for replay."""
    need(__debug__, "cairo-lang validation needs Python assertions enabled")
    need(version("cairo-lang") == json.loads(SNAPSHOT.read_text())["cairo_lang"],
         "use the pinned cairo-lang version")
    from starkware.cairo.common.poseidon_hash import poseidon_perm
    from starkware.cairo.lang.builtins.bitwise.bitwise_builtin_runner import (
        BitwiseBuiltinRunner, BitwiseInstanceDef,
    )
    from starkware.cairo.lang.builtins.ec.ec_op_builtin_runner import (
        ALPHA, BETA, FIELD_PRIME, SCALAR_HEIGHT, SCALAR_LIMIT, ec_op_impl, point_on_curve,
    )
    from starkware.cairo.lang.builtins.range_check.range_check_builtin_runner import (
        RangeCheckBuiltinRunner,
    )
    from starkware.cairo.lang.vm.relocatable import RelocatableValue
    from starkware.crypto.signature.fast_pedersen_hash import pedersen_hash

    need(FIELD_PRIME == PRIME, "wrong reference field")
    base = RelocatableValue(0, 0)
    bit = BitwiseBuiltinRunner(True, BitwiseInstanceDef(ratio=None, total_n_bits=251))
    env = SimpleNamespace(segments=SimpleNamespace(add=lambda: base))
    bit.initialize_segments(env)
    rules = []
    bit.add_auto_deduction_rules(SimpleNamespace(vm=SimpleNamespace(
        add_auto_deduction_rule=lambda segment, rule: rules.append(rule))))
    deduce, = rules

    def bitwise(x, y):
        vm = SimpleNamespace(run_context=SimpleNamespace(memory={base: x, base+1: y}),
                             is_integer_value=lambda v: type(v) is int)
        outputs = tuple(deduce(vm, base+i) for i in (2, 3, 4))
        need(outputs == (x & y, x ^ y, x | y), "bitwiseOutputs order or value changed")
        return outputs

    def range_rule(name, parts):
        runner = RangeCheckBuiltinRunner(name, True, ratio=1, ratio_den=1,
                                         inner_rc_bound=2**16, n_parts=parts)
        runner.initialize_segments(env)
        rules = []
        runner.add_validation_rules(SimpleNamespace(vm=SimpleNamespace(
            add_validation_rule=lambda segment, rule: rules.append(rule))))
        validate, = rules

        def check(value):
            need(validate({base: value}, base) == {base}, "range check did not validate")
            need(0 <= value < 2**(16*parts), "wrong range bound")
            return ()

        return check

    def ec_op(px, py, qx, qy, scalar):
        need(point_on_curve(px, py, ALPHA, BETA, PRIME) and
             point_on_curve(qx, qy, ALPHA, BETA, PRIME), "invalid EC-op input point")
        need(scalar < SCALAR_LIMIT, "invalid EC-op scalar")
        return ec_op_impl(px, py, qx, qy, scalar, ALPHA, PRIME, SCALAR_HEIGHT)

    return dict(range_check=range_rule("range_check", 8),
                range_check96=range_rule("range_check96", 6),
                bitwise=bitwise, ec_op=ec_op,
                poseidon=lru_cache(8192)(poseidon_perm),
                pedersen=lru_cache(8192)(lambda x, y: (pedersen_hash(x, y),)))


def extract(z, meta, counts):
    """Stream PIE words. Keep only tracked segments and the output height pair."""
    need(meta.program.prime == PRIME and list(meta.program.builtins) == MAIN_BUILTINS,
         "unexpected OS layout or field")
    need(set(meta.builtin_segments) == set(MAIN_BUILTINS), "wrong segment set")
    for i, name in enumerate(MAIN_BUILTINS, 2):
        need(meta.builtin_segments[name].index == i, "wrong builtin segment index")
    slots = {}
    total = z.getinfo("memory.bin").file_size // CELL.size
    required = 0
    for name in TRACKED:
        seg = meta.builtin_segments[name]
        n = counts[name+"_builtin"]
        need(type(n) is int and 0 <= n and seg.size == n*WIDTH[name], f"{name} extent")
        required += n * INPUTS[name]
        need(required <= total, "not enough PIE words for inputs")
        slots[seg.index] = [None]*seg.size
    need(required > 0, "empty builtin evidence")
    need(meta.builtin_segments["output"].size >= 4, "missing height pair")
    heights = [None, None]
    with z.open("memory.bin") as memory:
        for chunk in iter(lambda: memory.read(CELL.size*65536), b""):
            need(len(chunk) % CELL.size == 0, "partial PIE word")
            for addr, raw in CELL.iter_unpack(chunk):
                seg = (addr >> 47) & 65535
                off = addr % (1 << 47)
                row = slots.get(seg)
                if seg == 2 and off in (2, 3):
                    row, off = heights, off-2
                if row is None:
                    continue
                need(addr >> 63 and off < len(row) and row[off] is None,
                     "invalid or duplicate PIE address")
                value = int.from_bytes(raw, "little")
                need(value < PRIME, "expected canonical felt, got pointer or non-felt")
                row[off] = value
    first, last = heights
    need(None not in heights and first < last, "invalid height pair")
    return first+1, last, {name: slots[meta.builtin_segments[name].index] for name in TRACKED}


def compare(name, cells, reference, require_complete=False, rows_out=None, proposals=None):
    """Never convert a hole to zero or drop an entire row with sparse outputs."""
    k, width = INPUTS[name], WIDTH[name]
    need(len(cells) % width == 0, "partial record extent")
    present = [0]*(width-k)
    segment = MAIN_BUILTINS.index(name) + 2
    fills = hashlib.sha256()
    full = empty = 0
    for start in range(0, len(cells), width):
        args = cells[start:start+k]
        if None in args:
            raise ValueError(f"{name} missing input at record {start//width}")
        try:
            expected = tuple(reference(*args))
        except (AssertionError, ValueError) as exc:
            raise ValueError(f"{name} invalid input at record {start//width}: {exc}") from exc
        need(len(expected) == width-k, "reference returned wrong output count")
        assigned = 0
        for lane, result in enumerate(expected):
            need(type(result) is int and 0 <= result < PRIME, "reference returned non-felt")
            value = cells[start+k+lane]
            if value is None:
                if require_complete:
                    raise ValueError(f"{name} missing output at {start+k+lane}")
                # A proposed completion for this disjoint slot only. Keep the PIE unchanged.
                addr = (1 << 63) | (segment << 47) | (start+k+lane)
                word = CELL.pack(addr, result.to_bytes(32, "little"))
                fills.update(word)
                if proposals is not None:
                    proposals.write(word)
                continue
            if value != result:
                raise ValueError(f"{name} output mismatch at offset {start+k+lane}")
            assigned += 1
            present[lane] += 1
        if rows_out is not None and expected:
            print(segment, start, *expected, file=rows_out)
        full += assigned == len(expected)
        empty += assigned == 0 and bool(expected)
    rows = len(cells)//width
    return dict(rows=rows, complete=full, partial=rows-full-empty, inputs_only=empty,
                candidate_fills_sha256=fills.hexdigest() if rows != full else None,
                checked_outputs=present, missing_outputs=[rows-n for n in present])


def audit(path, args, refs, rows_out=None, proposals=None):
    from starkware.cairo.bootloaders.hash_program import HashFunction, compute_program_hash_chain
    from starkware.cairo.lang.vm.cairo_pie import CairoPieMetadata

    archive = path.read_bytes()
    digest = hashlib.sha256(archive).hexdigest()
    if args.historical:
        need(digest in FIXTURES, "unknown historical PIE")
    with zipfile.ZipFile(io.BytesIO(archive)) as z:
        need(len(set(z.namelist())) == len(z.namelist()), "duplicate PIE member")
        meta = CairoPieMetadata.Schema().loads(z.read("metadata.json"))
        meta.run_validity_checks()
        res = json.loads(z.read("execution_resources.json"))
        need(type(res["n_steps"]) is int and res["n_steps"] > 0, "invalid step count")
        program_hash = compute_program_hash_chain(meta.program, HashFunction.BLAKE)
        if not args.historical:
            provenance(digest, False, program_hash, None, None, res["n_steps"])
        compare_sites(meta.program, args.historical)
        first, last, cells = extract(z, meta, res["builtin_instance_counter"])
    provenance(digest, args.historical, program_hash, first, last, res["n_steps"])
    summary = {name: compare(name, cells[name], refs[name], args.require_complete, rows_out, proposals)
               for name in TRACKED}
    return dict(sha256=digest, blocks=[first, last], program_hash=hex(program_hash),
                steps=res["n_steps"], cairo_lang=version("cairo-lang"),
                profile="historical" if args.historical else "December snapshot",
                scope="Only observed PIE cells. No deployment, execution or AIR proof.",
                require_complete=args.require_complete, records=summary)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--historical", action="store_true", help="only pinned September PIEs")
    parser.add_argument("--require-complete", action="store_true",
                        help="reject even missing output lanes")
    parser.add_argument("pies", nargs="+", type=Path)
    args = parser.parse_args()
    refs = references()
    for path in args.pies:
        print(json.dumps(audit(path, args, refs), sort_keys=True), flush=True)


if __name__ == "__main__":
    main()
