"""Check a local simple-loader invocation and the pinned December OS replay.

The loader frames, program hash choice and relocation are local examples. Historical
samples exercise boundary cells. Only --runner and --checker join the December body.
"""
import argparse
from collections import Counter
import gc
import hashlib
import json
from pathlib import Path
import shutil
import struct
import subprocess
import sys
import tempfile
import zipfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_os_binding as binding  # noqa: E402
import check_os_replay as replay  # noqa: E402
from check_os_snapshot import MAIN_BUILTINS, same  # noqa: E402

# The concrete addresses below are chosen locally. The program image is relocated to 1 as in GPS.
BASE, TABLE_FP, TASK_FP, STACK = 1, 2000, 3000, 4096
EXEC, SENTINEL = 1183, 2**20
JOINED = binding.BINDING.with_name("os-loader-joined.json")
PAIRED = binding.BINDING.with_name("os-loader-paired.json")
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


def read_boundary(path, historical=True):
    from starkware.cairo.bootloaders.hash_program import HashFunction, compute_program_hash_chain
    from starkware.cairo.lang.vm.cairo_pie import CairoPieMetadata

    with path.open("rb") as data:
        sha = hashlib.file_digest(data, "sha256").hexdigest()
        if historical:
            binding.require(sha in replay.FIXTURES, "use a pinned historical OS PIE")
        else:
            info = json.loads(binding.BINDING.with_name("os-20217068.json").read_text())
            same("pinned December PIE", sha, info["replay"]["sha256"])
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
    replay.compare_sites(meta.program, historical=historical)
    program_hash = compute_program_hash_chain(meta.program, HashFunction.BLAKE)
    first, last = cells[2, 2]+1, cells[2, 3]
    replay.provenance(sha, historical, program_hash, first, last, steps)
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


def loader_image(pin):
    from starkware.cairo.lang.compiler.program import StrippedProgram
    from starkware.cairo.lang.vm.memory_dict import MemoryDict

    binding.require(__debug__, "cairo-lang needs Python assertions enabled")
    binding.check_loader_fragments(pin)
    # Empty locations in the stripped image have no executable content. The VM can only fetch
    # from the pinned fragments below. The program has no external Python hints.
    mem = MemoryDict()
    image, code = [0]*1182, set()
    for offset, data in pin["loader_fragments"].items():
        for i, word in enumerate(data, int(offset)):
            mem[BASE+i] = image[i] = int(word, 16)
            code.add(i)
    stripped = StrippedProgram(prime=binding.P, data=image, builtins=MAIN_BUILTINS, main=0)
    return mem, stripped, code


def execute(pin, main, program, length, sizes, selected=tuple(range(N))):
    """Run only the selected cuts. Smaller ordered subsets are used for controlled examples."""
    from starkware.cairo.lang.vm.vm_core import RunContext, VirtualMachine

    binding.require(tuple(sorted(set(selected))) == selected and all(0 <= i < N for i in selected),
                    "ordered builtin subset")
    n = len(selected)
    binding.require(0 <= main < len(program) and length >= 2*n+2, "task program or stack extent")
    same("segment count", len(sizes), N)
    for i, (size, width) in enumerate(zip(sizes, binding.WIDTHS, strict=True)):
        binding.require(0 <= size < 2**64 and size % width == 0 and (i in selected or size == 0),
                        "builtin size or omitted advance")

    mem, stripped, code = loader_image(pin)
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


def direct(pin, main, program, length, sizes, capture=None, copies=1):
    """Run the simple loader around one or two copies of the same task, using Pedersen."""
    from starkware.cairo.lang.vm.crypto import pedersen_hash
    from starkware.cairo.lang.vm.vm_core import RunContext, VirtualMachine

    binding.require(0 <= main < len(program) and length >= 2*N+2, "task program or stack extent")
    same("segment count", len(sizes), N)
    mem, stripped, code = loader_image(pin)

    def write(at, values):
        for i, v in enumerate(values):
            mem[at+i] = v

    def vector(at, size):
        return [mem[at+i] for i in range(size)]

    # Separate execution, program and builtin intervals in this local relocation.
    names = [int.from_bytes(name.encode(), "big") for name in MAIN_BUILTINS]
    header = [len(program)+N+3, 0, main, N, *names, *program]
    binding.require(copies in (1, 2), "direct task copies")
    segment = 2**44 if capture is None else 500000*copies
    target = segment+4+N+main
    write(segment, header)
    cursor = segment+len(header)
    incoming, tasks = [], [{"bases": [], "stops": []} for _ in range(copies)]
    for j, (size, width) in enumerate(zip(sizes, binding.WIDTHS, strict=True)):
        binding.require(0 <= size < 2**64 and size % width == 0, "builtin size")
        incoming.append(cursor)
        if j == 0:
            cursor += 1  # One task count for the entire output.
        if j == 2:
            cursor += N*copies  # All loader validation rows precede all task rows.
        for task in tasks:
            if j == 0:
                cursor += 2  # Each output is prefixed with its length and commitment.
            if j == 1:
                cursor += 3*header[0]  # Each program load computes a fresh hash.
            task["bases"].append(cursor)
            cursor += size
            task["stops"].append(cursor)
    binding.require(cursor < 2**64, "relocated builtin address")
    # Populate each complete Pedersen instance with the library result. The hash_chain
    # instructions read these exact cells while computing the output header.
    acc = header[-1]
    for i, value in enumerate(reversed(header[:-1])):
        result = pedersen_hash(value, acc)
        for task in tasks:
            write(task["bases"][1]-3*header[0]+3*i, [value, acc, result])
        acc = result
    mem[incoming[0]] = copies
    counts = [v//w for v, w in zip(sizes, binding.WIDTHS, strict=True)]
    for i, task in enumerate(tasks):
        write(task["bases"][0]-2, [2+sizes[0], acc])
        write(incoming[2]+i*N, counts)
    g = TABLE_FP if capture is None else EXEC+13
    halt = 0 if capture is None else SENTINEL*copies
    write(g-13, [*incoming, halt, halt])
    mem[g] = tasks[0]["bases"][2]
    start = RunContext(memory=mem, pc=BASE+665, ap=g, fp=g, prime=binding.P)
    vm = VirtualMachine(program=stripped, run_context=start, hint_locals={}, program_base=BASE)
    ctx = vm.run_context
    visits = Counter()
    f = g+35+28

    def reach(destination):
        while ctx.pc != destination:
            pc = ctx.pc - BASE
            binding.require(pc in code, f"unexpected direct pc {pc}")
            binding.require(vm.current_step < copies*(2500 + 12*len(header)), "direct step budget")
            visits[pc] += 1
            if pc == 791:
                mem[ctx.ap] = 0  # Pedersen hash function.
            if pc == 547:
                write(ctx.fp, [0, segment])  # Load this program without reusing an earlier hash.
            if pc == 18:
                mem[ctx.fp] = 1  # All eleven builtins.
            if pc == 776:
                mem[ctx.ap-1] = mem[ctx.fp-4]//2
            vm.step()

    for i, task in enumerate(tasks):
        reach(target)
        bases, stops = task["bases"], task["stops"]
        args = ctx.ap-N-2
        same("direct entry", (ctx.fp, vector(args, N+2)), (ctx.ap, [*bases, f, BASE+631]))
        same("direct tables", vector(g+12, 2*N), [*names, *binding.WIDTHS])
        same("load count and incoming cursor", (visits[496], mem[f]), ((i+1)*header[0], incoming[2]+i*N))
        same("initial split", mem[g+3], tasks[0]["bases"][2])
        task.update(args=args, fp=f, boundary=vm.current_step)
        end_ap = args+length
        binding.require(end_ap+1024 < segment, "local execution extent")
        # Resume at the return PC with the already checked boundary, as in execute().
        write(end_ap-N, stops)
        write(f+19, stops)
        ctx.pc, ctx.ap, ctx.fp = mem[args+N+1], end_ap, mem[args+N]
        if i+1 < copies:
            # The next task frame is 346 cells beyond the previous OS closing AP.
            f = (end_ap-21)+346
    reach(halt)
    same("final return FP", ctx.fp, halt)
    if capture is not None:
        capture.update(mem=mem, program=segment+4+N, tasks=tasks, extra=cursor, halt=halt,
                       trace=vm.trace, end=ctx.ap)
    same("simple-loader returns", vector(ctx.ap-N, N), stops)
    same("post-loop vector", mem[g+34], f+19)
    same("validator and bit checks", [visits[58], visits[776], visits[785]], [N*copies, 64, copies+1])
    same("final range interval", (mem[g], mem[f+21]), (incoming[2]+N*copies, stops[2]))
    # Each extra task adds its own load, call, validation, 19 dispatch
    # steps and one return from the recursive loop.
    same("direct path step count", vm.current_step, 658 + copies*(681 + 8*header[0]))
    return vm.current_step, header[0]*copies, acc


def coordinates(result, body, steps):
    """Read the physical task windows from the segmented replay and loader VM."""
    mem, rows, tasks = result["mem"], result["trace"], result["tasks"]
    count = len(tasks)
    setup = (665, 670, 679, 723)
    task_pcs = (587, 612, 621, 630, 631, 656)
    finish = (746, 752, 757, 768)
    expected = setup + task_pcs*count + finish
    cuts, order = {pc: [] for pc in expected}, []
    resumed = 0
    for i, row in enumerate(rows):
        if resumed < count and i == tasks[resumed]["boundary"]:
            resumed += 1
        pc = row.pc-BASE
        if pc in cuts:
            order.append(pc)
            cuts[pc].append((i+resumed*steps, row.ap, row.fp))
    same("caller cuts in order", tuple(order), expected)
    same("setup steps", cuts[587][0][0]-cuts[723][0][0], 27)
    g, x = cuts[665][0][2], cuts[723][0][1]
    same("initial frame addresses", (g, x), (EXEC+13, g+35))
    same("simple header", mem[mem[g-13]], count)
    exits = [(i, ap, fp) for i, (s, pc, ap, fp) in enumerate(replay.REGS.iter_unpack(body.read_bytes()))
             if (s, pc) == (0, 16148)]
    (closing, ap, fp), = exits
    received = mem[g-11]
    next_range = received + count*N
    saved = (g, BASE+746)
    windows = []
    for i, task in enumerate(tasks):
        entry = task["boundary"]+i*steps
        start, a, f = cuts[621][i]
        same("entry steps", entry-start, 200)
        same("resume at return", cuts[631][i][0], entry+steps)
        same("validation steps", cuts[656][i][0]-cuts[631][i][0], 389)
        if i:
            same("recursive dispatch", cuts[587][i][0]-cuts[656][i-1][0], 19)
        same("task frame", (f, mem[x+16]), (x+28, count-i))
        same("table addresses", (mem[f-5], mem[f-4]), (g+12, g+23))
        same("target and width", (mem[f+6], mem[f+5]), (result["program"]+16090, N))
        same("saved task call", (mem[f-2], mem[f-1]), (x+19, BASE+801))
        same("saved loop call", (mem[x+17], mem[x+18]), saved)
        task_frame = task["args"]+N+2
        same("OS frame", task_frame, a+154)
        z = task["args"]+ap
        same("OS closing frame", task["args"]+fp, task_frame)
        same("OS return registers", cuts[631][i][1:], (z+21, f))
        same("validation return registers", cuts[656][i][1:], (z+329, f))
        begin, split, end = mem[f+9], mem[task_frame+5], mem[f+21]
        cursor = received + i*N
        same("range cursor before validation", (mem[x+21], mem[f]), (cursor, cursor))
        same("task range input", (begin, mem[task_frame-11]), (next_range, next_range))
        same("validation cursor", mem[z+328], cursor+N)
        same("OS endpoint", (mem[task_frame+8], mem[z+12]), (end, end))
        binding.require(0 < received < begin <= split <= end < result["halt"], "local range interval")
        same("transaction range length", mem[begin], end-split)
        windows.append({"os_start": begin, "os_split": split, "os_stop": end,
                        "os_entry_step": entry, "os_exit_step": entry+closing,
                        "loader_resume_step": entry+steps})
        next_range, saved, x = end, (x+19, BASE+807), z+318
    same("bit check registers", cuts[752][0][1:], (z+345, g))
    same("initial split", (mem[g], mem[g+3], mem[z+338]), (received+count*N,)*3)
    same("final endpoint", (mem[z+344], mem[result["end"]-9]), (end, end))
    observed = [mem[k] for k in range(received, end) if k in mem]
    binding.require(all(0 <= v < 2**128 for v in observed), "observed range-check cell")
    same("complete range", len(observed), end-received)
    bounds = {"loader_start": received, "range_cells_present": len(observed), "bit_check_step": cuts[752][0][0]}
    return bounds | (windows[0] if count == 1 else {"tasks": windows})


def loader_report(cuts):
    """Independent observations from the segmented execution and the saved task boundary."""
    tasks = cuts.get("tasks", [cuts])
    first, last = tasks[0], tasks[-1]
    return " ".join(map(str, ("LOADER_TASKS", len(tasks), first["os_entry_step"], first["os_exit_step"],
                              first["os_start"], first["os_split"], last["loader_resume_step"],
                              cuts["loader_start"], last["os_stop"], cuts["range_cells_present"])))


def check_controls(checker, memory, trace, n, layout, cuts, count_address):
    """Each refusal must come from the direct task checks, before the general CPU check."""
    tasks = cuts.get("tasks", [cuts])
    args = ["665", str(n), *map(str, layout)]
    changed = memory.with_name("control.bin")
    error = "direct loader image, task cuts or range interval failed"

    def reject(m, tr, reason):
        result = subprocess.run([checker.resolve(), m, tr, *args], text=True, capture_output=True)
        binding.require(result.returncode != 0 and reason in result.stderr + result.stdout,
                        f"loader control did not reject with {reason!r}")

    wanted = {BASE+23, cuts["loader_start"], EXEC+2, count_address}
    base = [BASE]
    for size in layout:
        base.append(base[-1]+size)
    offsets = {}
    cells = memory.read_bytes()
    for i, (raw, _) in enumerate(CELL.iter_unpack(cells)):
        address = base[(raw >> 47) & 65535] + raw % (1 << 47)
        if address in wanted:
            offsets[address] = i*CELL.size
    same("loader control cells", set(offsets), wanted)

    def change_cell(address, value, reason=error):
        pos = offsets[address]
        with changed.open("wb") as data:
            data.write(cells[:pos])
            if value is not None:
                raw, old = CELL.unpack_from(cells, pos)
                binding.require(int.from_bytes(old, "little") != value, "ineffective loader control")
                data.write(CELL.pack(raw, value.to_bytes(32, "little")))
            data.write(cells[pos+CELL.size:])
        reject(changed, trace, reason)

    # All builtins are selected. The skipped branch at PC 23 is never fetched.
    with trace.open("rb") as data:
        binding.require(all((s, pc) != (0, 23) for s, pc, _, _ in replay.REGS.iter_unpack(data.read())),
                        "unexpected omitted builtin in loader control")
    change_cell(BASE+23, 0)
    change_cell(cuts["loader_start"], 2**128)
    change_cell(cuts["loader_start"], None)
    change_cell(EXEC+2, 0)
    change_cell(count_address, 0, "direct task count outside CPU budget")
    change_cell(count_address, len(tasks)+1, "truncated loader invocation")
    if len(tasks) > 1:
        # The claimed final continuation still executes an unreported OS body.
        change_cell(count_address, 1)
    shutil.copyfile(trace, changed)
    with changed.open("r+b") as data:
        data.seek(tasks[-1]["os_exit_step"] * replay.REGS.size)
        seg, pc, ap, fp = replay.REGS.unpack(data.read(replay.REGS.size))
        data.seek(tasks[-1]["os_exit_step"] * replay.REGS.size)
        data.write(replay.REGS.pack(seg, pc, ap, fp+1))
    reject(memory, changed, error)


def joined(pin, runner, checker, controls=False, copies=1):
    """Relocate the December replay into the local caller and check every transition in Lean."""
    source = binding.BINDING.with_name("os-20217068.zip")
    measurements = json.loads(source.with_suffix(".json").read_text())
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        pie, body = root / "input.zip", root / "body.bin"
        shutil.copyfile(source, pie)
        first, last, main, program, length, sizes = read_boundary(pie, historical=False)
        same("December block", (first, last), (20217068, 20217068))
        steps = measurements["replay"]["steps"]
        replay.runner_trace(runner, pie, body, steps)
        result = {}
        loader_steps, hashes, program_hash = direct(pin, main, program, length, sizes, capture=result, copies=copies)
        mem, halt = result["mem"], result["halt"]
        tasks = result["tasks"]
        with zipfile.ZipFile(pie) as archive:
            meta = json.loads(archive.read("metadata.json"))
            extra, = meta["extra_segments"]
            same("extra segment", extra["index"], 15)
            spans = [len(program), length, *sizes, 0, 0, extra["size"]]
            binding.require(result["extra"]+copies*spans[-1] < halt, "combined memory extent")

            def locate(s, offset, endpoint=False):
                binding.require(0 <= s < len(spans) and 0 <= offset < spans[s]+int(endpoint),
                                "relocation outside recorded segment")
                return addresses[s]+offset

            # The return placeholders resolve to each task's own caller. The program
            # segment is shared, while the extra segments are disjoint.
            for i, task in enumerate(tasks):
                addresses = [result["program"], task["args"], *task["bases"], task["fp"], BASE+631,
                             result["extra"]+i*spans[-1]]
                task["addresses"] = addresses
                # MemoryDict rejects conflicts between caller and callee. Preserve every original
                # sparse cell. No ordinary builtin output is added to the OS segment.
                seen = bytearray(halt)
                with archive.open("memory.bin") as cells:
                    while block := cells.read(65536*CELL.size):
                        binding.require(len(block) % CELL.size == 0, "truncated PIE cell")
                        for index, value in CELL.iter_unpack(block):
                            binding.require(index >> 63, "missing address tag")
                            addr = locate(*replay.address(index))
                            binding.require(not seen[addr], "repeated PIE cell")
                            seen[addr] = 1
                            word = int.from_bytes(value, "little")
                            if word >> 255:
                                binding.require(word - 2**255 < 2**63, "noncanonical pointer")
                                word = locate(*replay.address(word), endpoint=True)
                            binding.require(word < binding.P, "noncanonical felt")
                            mem[addr] = word
                del seen

        # The direct loader path checks the complete CPU trace, candidate cuts and range
        # cells after relocation. The separate OS replay checks the individual contracts
        # and their builtin chains on the original PIE segment numbering.
        memory, trace = root / "memory.bin", root / "trace.bin"
        end = result["end"]
        def encode(addr):
            binding.require(BASE <= addr < halt, "combined address")
            if addr < EXEC:
                return 0, addr-BASE
            return (1, addr-EXEC) if addr < end else (2, addr-end)

        with memory.open("wb") as dest:
            for addr in sorted(mem.keys()):
                section, offset = encode(addr)
                dest.write(CELL.pack(2**63 + section*2**47 + offset, mem[addr].to_bytes(32, "little")))

        with trace.open("wb") as dest:
            def row(pc, ap, fp):
                binding.require(EXEC <= ap <= end and EXEC <= fp <= end, "combined stack")
                dest.write(replay.REGS.pack(*encode(pc), ap-EXEC, fp-EXEC))

            at_row = {t["boundary"]: t for t in tasks}
            for i, step in enumerate(result["trace"]):
                if i in at_row:
                    task = at_row[i]
                    execution, addresses = task["args"], task["addresses"]
                    same("caller resumes", (step.pc, step.ap, step.fp), (BASE+631, execution+length, task["fp"]))
                    for j, (s, pc, ap, fp) in enumerate(replay.REGS.iter_unpack(body.read_bytes())):
                        regs = (locate(s, pc), locate(1, ap, True), locate(1, fp, True))
                        if j == 0:
                            same("relocated entry", regs, (addresses[0]+main, execution+N+2, execution+N+2))
                        row(*regs)
                row(step.pc, step.ap, step.fp)
        cuts = coordinates(result, body, steps)
        n = copies*steps + loader_steps
        same("joined trace length", trace.stat().st_size, replay.REGS.size*n)
        layout = [EXEC-BASE, end-EXEC, halt-end] + [0]*12
        cell_count = len(mem)
        count_address = mem[EXEC]
        del mem, result, tasks, task
        gc.collect()
        report = subprocess.check_output([checker.resolve(), memory, trace, "665", str(n), *map(str, layout)],
                                         text=True)
        # The joined image has no out-of-bounds stored pointer, even in its final segment.
        same("Lean transition report", report.splitlines(),
             ["Stored pointers past the final extra segment: 0", loader_report(cuts),
              f"Lean checked {n} transitions in sparse PIE memory."])
        if controls:
            check_controls(checker, memory, trace, n, layout, cuts, count_address)
        with memory.open("rb") as data, trace.open("rb") as rows:
            memory_hash = hashlib.file_digest(data, "sha256").hexdigest()
            trace_hash = hashlib.file_digest(rows, "sha256").hexdigest()
        return {"block": first, "cuts": cuts, "program_hash_pedersen": hex(program_hash), "pedersen_instances": hashes,
                "loader_steps": loader_steps, "os_steps": copies*steps, "steps": n, "memory_cells": cell_count,
                "memory_sha256": memory_hash, "trace_sha256": trace_hash}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--twice", action="store_true", help="join the same pinned body twice in one loader loop")
    parser.add_argument("--controls", action="store_true", help="mutate the joined loader memory and trace")
    parser.add_argument("--subsets", action="store_true", help="exercise all ordered subsets on synthetic frames")
    parser.add_argument("--simple", action="store_true", help="run the full local caller on historical boundaries")
    parser.add_argument("--runner", type=Path, help="os-replay binary for the included December archive")
    parser.add_argument("--checker", type=Path, help="built hc-os-trace binary for the combined CPU run")
    parser.add_argument("pie", type=Path, nargs="*", help="pinned historical OS PIEs")
    args = parser.parse_args()
    if bool(args.runner) != bool(args.checker):
        parser.error("the December replay requires both --runner and --checker")
    if (args.controls or args.twice) and not args.runner:
        parser.error("--controls and --twice require --runner and --checker")
    if args.simple and not args.pie:
        parser.error("--simple requires at least one historical PIE")
    if not args.pie and not args.subsets and not args.runner:
        parser.error("supply a historical PIE, --subsets or --runner with --checker")
    pin = json.loads(binding.BINDING.read_text())
    if args.runner:
        observation = joined(pin, args.runner, args.checker, controls=args.controls, copies=2 if args.twice else 1)
        fixture = PAIRED if args.twice else JOINED
        same("combined CPU observation", observation, json.loads(fixture.read_text()))
        print(json.dumps(observation, sort_keys=True))
        if args.controls:
            changes = "eight" if args.twice else "seven"
            print(f"Rejected {changes} changes to the direct loader image, count, range or frame.")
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
        if args.simple:
            steps, instances, value = direct(pin, main_pc, program, length, sizes)
            print(f"Local caller matched {steps} steps, {instances} Pedersen instances, hash {value:#x}.")
    print("Local loader examples only. The private SHARP trace and inner layout remain unknown.")


if __name__ == "__main__":
    main()
