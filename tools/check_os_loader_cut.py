"""Run the outer loader's table, entry, return and loop instructions around a recorded OS boundary.

The loader frames and relocation are local examples. The OS body and the rest of the loader
are outside these cuts. No private SHARP trace, proof, hints or execution logs are used.
"""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import struct
import sys
import zipfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_os_binding as binding  # noqa: E402
import check_os_replay as replay  # noqa: E402
from check_os_snapshot import MAIN_BUILTINS, same  # noqa: E402

# The concrete addresses below are chosen locally. The program image is relocated to 1 as in GPS.
BASE, TABLE_FP, TASK_FP, STACK = 1, 2000, 3000, 4096
N = len(MAIN_BUILTINS)
CELL = struct.Struct("<Q32s")


def boundary_cells(archive, length, program):
    """Stream the PIE, retaining only the boundary cells and checking every program word."""
    wanted = {(1, i) for i in [*range(N+2), *range(length-N, length)]} | {(2, 2), (2, 3)}
    result, seen = {}, bytearray(len(program))
    with archive.open("memory.bin") as data:
        while block := data.read(CELL.size * 65536):
            binding.require(len(block) % CELL.size == 0, "truncated PIE cell")
            for raw, value in CELL.iter_unpack(block):
                seg = (raw >> 47) & 65535
                if seg > 2:
                    continue
                offset = raw % (1 << 47)
                if seg == 0:
                    binding.require(raw >> 63 and offset < len(program) and not seen[offset], "PIE program address")
                    seen[offset] = 1
                    same("PIE program word", int.from_bytes(value, "little"), program[offset])
                elif (seg, offset) in wanted:
                    binding.require(raw >> 63 and (seg, offset) not in result, "PIE boundary address")
                    word = int.from_bytes(value, "little")
                    result[seg, offset] = replay.address(word) if word >> 255 else word
    binding.require(all(seen) and set(result) == wanted, "incomplete PIE program or boundary")
    return result


def read_boundary(path):
    from starkware.cairo.bootloaders.hash_program import HashFunction, compute_program_hash_chain
    from starkware.cairo.lang.vm.cairo_pie import CairoPieMetadata

    with path.open("rb") as data:
        sha = hashlib.file_digest(data, "sha256").hexdigest()
        binding.require(sha in replay.FIXTURES, "use a pinned historical OS PIE")
        data.seek(0)
        with zipfile.ZipFile(data) as archive:
            meta = CairoPieMetadata.Schema().loads(archive.read("metadata.json"))
            steps = json.loads(archive.read("execution_resources.json"))["n_steps"]
            same("main header", list(meta.program.builtins), MAIN_BUILTINS)
            same("PIE program segment", (meta.program_segment.index, meta.program_segment.size),
                 (0, len(meta.program.data)))
            same("PIE execution segment", meta.execution_segment.index, 1)
            length = meta.execution_segment.size
            cells = boundary_cells(archive, length, meta.program.data)
    replay.compare_sites(meta.program, historical=True)
    program_hash = compute_program_hash_chain(meta.program, HashFunction.BLAKE)
    first, last = cells[2, 2]+1, cells[2, 3]
    replay.provenance(sha, True, program_hash, first, last, steps)
    sizes = []
    for i, name in enumerate(MAIN_BUILTINS):
        segment = meta.builtin_segments[name]
        same(name + " segment", segment.index, i+2)
        replay.boundary(cells[1, i], cells[1, length-N+i], segment)
        sizes.append(segment.size)
    for i, seg in enumerate((meta.ret_fp_segment, meta.ret_pc_segment)):
        same("empty return segment", (seg.index, seg.size), (N+2+i, 0))
        same("PIE return placeholder", cells[1, N+i], replay.Ptr(seg.index, 0))
    return first, last, meta.program.main, meta.program.data, length, sizes


def execute(pin, main, program, length, sizes, selected=tuple(range(N))):
    """Run only the selected cuts. Smaller ordered subsets are used for controlled examples."""
    from starkware.cairo.lang.compiler.program import StrippedProgram
    from starkware.cairo.lang.vm.memory_dict import MemoryDict
    from starkware.cairo.lang.vm.vm_core import RunContext, VirtualMachine

    binding.require(__debug__, "cairo-lang needs Python assertions enabled")
    binding.check_loader_fragments(pin)
    binding.require(tuple(sorted(set(selected))) == selected and all(0 <= i < N for i in selected),
                    "ordered builtin subset")
    n = len(selected)
    binding.require(0 <= main < len(program) and length >= 2*n+2, "task program or stack extent")
    same("segment count", len(sizes), N)
    for i, (size, width) in enumerate(zip(sizes, binding.WIDTHS, strict=True)):
        binding.require(0 <= size < 2**64 and size % width == 0 and (i in selected or size == 0),
                        "builtin size or omitted advance")

    # Empty locations in the stripped image have no executable content. The VM can only fetch
    # from the pinned fragments below. The program has no external Python hints.
    mem = MemoryDict()
    image, code = [0]*1182, set()
    for offset, data in pin["loader_fragments"].items():
        for i, word in enumerate(data, int(offset)):
            mem[BASE+i] = image[i] = int(word, 16)
            code.add(i)
    stripped = StrippedProgram(prime=binding.P, data=image, builtins=MAIN_BUILTINS, main=0)
    mem[TABLE_FP-1] = 0
    parent = TASK_FP-9
    mem[parent-2], mem[parent-1] = TABLE_FP, 0
    mem[TASK_FP-2], mem[TASK_FP-1] = parent, BASE+801
    mem[parent-5], mem[parent-4], mem[parent-3] = TABLE_FP+12, TABLE_FP+23, 2
    start = RunContext(memory=mem, pc=BASE+679, ap=TABLE_FP+35, fp=TABLE_FP, prime=binding.P)
    vm = VirtualMachine(program=stripped, run_context=start, hint_locals={}, program_base=BASE)
    ctx = vm.run_context
    visits = Counter()

    def steps(count):
        for _ in range(count):
            pc = ctx.pc - BASE
            binding.require(pc in code, "instruction outside the compared loader fragments")
            visits[pc] += 1
            if pc == 18:
                # Supply the ordinary selector bit. Both branches must pass the loader's checks.
                mem[ctx.fp] = int((visits[pc]-1) % N in selected)
            vm.step()

    def vector(base, size):
        return [mem[base+j] for j in range(size)]

    steps(22)
    same("after initialization", ctx.pc, BASE+723)
    names = [int.from_bytes(name.encode(), "big") for name in MAIN_BUILTINS]
    same("initialized names", vector(TABLE_FP+12, N), names)
    same("initialized widths", vector(TABLE_FP+23, N), binding.WIDTHS)

    # Place the PIE argument cells exactly where the input wrapper must deliver them.
    # Leave room past its final AP for the loader's return and validation frames.
    args = STACK+141
    end_ap = args+length
    task_base = end_ap+1024
    for j, i in enumerate(selected):
        mem[task_base-n+j] = names[i]
    for i, word in enumerate(program):
        mem[task_base+i] = word
    cursor = task_base+len(program)+3  # Room for the two-word output prefix.
    bases = []
    for i, size in enumerate(sizes):
        if i == 2:
            cursor += N  # A local reservation for the eleven validator cells.
        bases.append(cursor)
        cursor += size+1
    binding.require(cursor < 2**64, "local relocation bound")
    stops = [v+size for v, size in zip(bases, sizes, strict=True)]
    rc = bases[2]-N
    f = TASK_FP
    mem[f-5], mem[f-4] = TABLE_FP+12, TABLE_FP+23
    mem[f], mem[f+1], mem[f+2], mem[f+3] = rc, 0, f, bases[0]-2
    mem[f+4], mem[f+5], mem[f+6] = task_base-n, n, task_base+main
    for i, value in enumerate(bases):
        mem[f+7+i] = value

    ctx.pc, ctx.ap, ctx.fp = BASE+621, STACK, f
    steps(200)
    same("task entry", (ctx.pc, ctx.ap, ctx.fp), (task_base+main, args+n+2, args+n+2))
    same("selected arguments", vector(args, n), [bases[i] for i in selected])
    same("saved caller and return PC", vector(args+n, 2), [f, BASE+631])

    # Consume the already checked PIE return boundary. No step here simulates the OS body.
    for j, i in enumerate(selected):
        mem[end_ap-n+j] = stops[i]
    for i, value in enumerate(stops):
        mem[f+19+i] = value
        mem[rc+i] = sizes[i] // binding.WIDTHS[i]
    ctx.pc, ctx.ap, ctx.fp = mem[args+n+1], end_ap, mem[args+n]
    steps(389)
    same("after validation", (ctx.pc, ctx.ap, ctx.fp), (BASE+656, end_ap+308, f))
    same("returned range pointer", mem[ctx.ap-1], rc+N)
    same("returned vector", vector(f+19, N), stops)
    same("row visits", [visits[18], visits[23], visits[26], visits[58]], [2*N, 2*(N-n), 2*n, N])
    same("instruction count", vm.current_step, 611)

    # Supply the output size constrained by the loop and the next hash-function choice.
    # The following task is a local successor, not another task from the archive.
    mem[f+30] = mem[bases[0]-2] = 2+sizes[0]
    last = ctx.ap-1
    mem[last+9] = 0
    steps(19)
    fresh = last+18
    same("following load", (ctx.pc, ctx.ap, ctx.fp), (BASE+587, fresh, fresh))
    same("passed vector and loader cursor", vector(fresh-8, 2), [f+19, rc+N])
    same("passed tables", vector(fresh-5, 2), vector(parent-5, 2))
    same("saved loop frame", vector(fresh-2, 2), [last+9, BASE+801])
    # Skip the following program's load. This single copy uses only FP and the incoming vector.
    ctx.pc = BASE+612
    steps(1)
    same("following task range input", mem[fresh+9], stops[2])
    same("total instruction count", vm.current_step, 631)
    return vector(rc, N)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--subsets", action="store_true", help="exercise all ordered subsets on synthetic frames")
    parser.add_argument("pie", type=Path, nargs="*", help="pinned historical OS PIEs")
    args = parser.parse_args()
    if not args.pie and not args.subsets:
        parser.error("supply a pinned historical PIE or --subsets")
    pin = json.loads(binding.BINDING.read_text())
    if args.subsets:
        for mask in range(1 << N):
            subset = tuple(i for i in range(N) if mask & (1 << i))
            counts = [i+2 if i in subset else 0 for i in range(N)]
            sizes = [v*w for v, w in zip(counts, binding.WIDTHS, strict=True)]
            same("synthetic counts", execute(pin, 0, [0], 112, sizes, subset), counts)
        print(f"Matched {1 << N} ordered subsets on synthetic frames, including empty and full.")
    for path in args.pie:
        first, last, main_pc, program, length, sizes = read_boundary(path)
        counts = execute(pin, main_pc, program, length, sizes)
        print(f"{first}–{last} matched 631 loader steps, 11 input and return slots, counts {counts}.")
    print("Local wrapper cuts only. The original OS replay, private loader trace and outer registration are separate.")


if __name__ == "__main__":
    main()
