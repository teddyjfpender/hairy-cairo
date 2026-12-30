"""Check OS segments against a full, secure cairo-vm replay. See docs/spec/os-replay.md.

No trace or list of calls is accepted as input. The optional historical profile checks
specific older PIEs, always separately from the OS in os-snapshot.json.
"""
import argparse
from array import array
from collections import Counter, defaultdict
from contextlib import ExitStack
import hashlib
import json
import mmap
from pathlib import Path
import shutil
import struct
import subprocess
import sys
import tempfile
from typing import NamedTuple
import zipfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_os_snapshot import GETTERS, MAIN_BUILTINS, SNAPSHOT, rpc  # noqa: E402

HISTORICAL = 0x046F93875B62CB80D59A129DF06E3274FCC731DBB90FB301716D5FECB43BDAF8
# SHA-256 of the exact historical zip, first and last Starknet height, VM steps.
FIXTURES = {
    "91df995bc7f9950a52a2deccff84e5a65aa5b56be5eae9ed5abec0d5ba11e21e": (15627902, 15627904, 1224007),
    "e7e76d57001b6b05eac0024d8b8262a85ce496c95e96c9f22f4f6e71079f22f6": (15627905, 15627907, 785807),
    "0550d445d6262b6b976ab6b4a19151e31a31c7a58170fbc59b8fa5f1ef1ffd46": (15627902, 15627907, 1580295),
    "8391e1f1770dc295d9aecb1df6811d16cdcd7d903801f8f88417a7829f70938f": (15630654, 15630683, 13370386),
}
# BuiltinEncodings and BuiltinInstanceSizes. Every selectable slot is checked for
# pointer arithmetic, even when absent. The modular pointers get the same O4 checks as the six ordinary lanes.
WIDTH = dict(pedersen=3, range_check=1, ecdsa=2, bitwise=5, ec_op=7, poseidon=6,
             segment_arena=3, range_check96=1, add_mod=7, mul_mod=7)
TRACKED = ('range_check', 'pedersen', 'poseidon', 'bitwise', 'ec_op', 'range_check96')
MODULAR = ("add_mod", "mul_mod")
CHAINED = TRACKED + MODULAR
REGS = struct.Struct('<4Q')
ENTRY = {6918: 6933, 8906: 8921}


def deploy_sites(main):
    """Direct call instructions into deploy_contract in the two pinned programs."""
    need(main in (16077, 16090), "unknown deployment layout")
    delta = 16090 - main
    return {10168: "syscall", 14216-delta: "account", 15343-delta: "legacy_syscall"}


def deploy_paths(program, rows, memory):
    """Check actual calls to the common routine. Entering a syscall alone is insufficient."""
    sites = deploy_sites(program.main)
    calls = sorted(row for pc in sites for row in rows[pc])
    need(len(calls) == len(rows[9010]), "unpaired deployment entry")
    result = Counter()
    for call, target in zip(calls, rows[9010], strict=True):
        pc = call.pc.offset
        need(program.data[pc] == 0x1104800180018000 and
             (pc + program.data[pc+1]) % program.prime == 9010, "unexpected deployment instruction")
        need(call.index + 1 == target.index and target.fp == target.ap == call.ap+2,
             "deployment frame mismatch")
        need(memory[target.fp-2] == call.fp and memory[target.fp-1] == call.pc+2,
             "deployment return linkage")
        result[sites[pc]] += 1
    return dict(result)


def need(ok, reason):
    if not ok:
        raise ValueError(reason)


class Ptr(NamedTuple):
    segment: int
    offset: int

    def __add__(self, n):
        return Ptr(self.segment, self.offset + n)

    def __sub__(self, n):
        return Ptr(self.segment, self.offset - n)


def address(n):
    return Ptr((n >> 47) & 65535, n % (1 << 47))


class Cells:
    """Index the PIE by segment and offset without filling holes or flattening segments."""

    def __init__(self, raw, meta):
        self.raw = raw
        need(len(raw) > 0 and len(raw) % 40 == 0, "invalid PIE memory length")
        count = len(raw) // 40
        # Dense segments cost one signed index per declared address. If an
        # extra segment is overwhelmingly sparse, store only its observed
        # addresses. Bound the sum of dense allocations by the file size.
        remaining = 2 * count
        self.index = {}
        self.sizes = {}
        for seg in [meta.program_segment, meta.execution_segment, *meta.builtin_segments.values(), *meta.extra_segments]:
            need(type(seg.index) is int and 0 <= seg.index < 2**16 and seg.index not in self.index
                 and type(seg.size) is int and 0 <= seg.size < 2**47, "invalid PIE segment")
            self.sizes[seg.index] = seg.size
            if seg.size <= remaining:
                self.index[seg.index] = array('i' if count <= 2**31 else 'q', [-1]) * seg.size
                remaining -= seg.size
            else:
                self.index[seg.index] = {}
        for i, (a,) in enumerate(struct.iter_unpack('<Q32x', raw)):
            s, k = address(a)
            need(a >> 63 and k < self.sizes.get(s, 0), "invalid PIE address")
            offsets = self.index[s]
            need((k not in offsets) if isinstance(offsets, dict) else (offsets[k] == -1),
                 "duplicate PIE address")
            offsets[k] = i

    def __getitem__(self, a):
        s, k = a
        need(0 <= k < self.sizes.get(s, 0), f"invalid cell {s}:{k}")
        segment = self.index[s]
        index = segment.get(k, -1) if isinstance(segment, dict) else segment[k]
        need(index >= 0, f"missing cell {s}:{k}")
        start = 40 * index + 8
        v = int.from_bytes(self.raw[start:start + 32], 'little')
        return address(v) if v >> 255 else v


def memory_image(z, target):
    """Stream the sole memory member once for both the Lean and Python readers."""
    need(z.namelist().count("memory.bin") == 1, "missing or duplicate PIE memory")
    with z.open("memory.bin") as src, target.open("xb") as dst:
        shutil.copyfileobj(src, dst, length=1024*1024)
    size = target.stat().st_size
    need(size > 0 and size % 40 == 0, "invalid PIE memory length")


class Step(NamedTuple):
    index: int
    pc: Ptr
    ap: Ptr
    fp: Ptr


def sites(stream, main, steps):
    """Find every actual entry and return, then account for each update and validator once."""
    watch = {1454, 6905, 2404, 6785, 8825, 6918, 6919, 8906, 8907, 6933, 8921, 1474, 1501, 1512, 1382, 1384, 9705, 9802, 10072, 10568,
             main, main + 60, main + 64, main + 67}
    watch.update(deploy_sites(main))
    watch.add(9010)
    rows, last = defaultdict(list), None
    prior = prev = None
    for i, (s, pc, ap, fp) in enumerate(REGS.iter_unpack(stream)):
        if s == 0 and pc in watch:
            rows[pc].append(Step(i, Ptr(0, pc), Ptr(1, ap), Ptr(1, fp)))
        if i:
            if prev == 0:
                need((prior in ENTRY) == (s != 0), "O2: unknown OS transfer or missing entry")
                if s != 0:
                    rows['start'].append(Step(i, Ptr(s, pc), Ptr(1, ap), Ptr(1, fp)))
            elif s == 0:
                need(pc in (6919, 8907), "O2: unexpected return")
        prev, prior, last = s, pc, i
    need(last is not None and last + 1 == steps, "trace length")
    rows['end'] = Step(last, Ptr(s, pc), Ptr(1, ap), Ptr(1, fp))
    need(len(rows[main]) == 1 and rows[main][0].index == 0 and s == 0 and pc == main + 79, "O1: main frame")
    calls = sorted(rows[6918] + rows[8906])
    ends = sorted(rows[6919] + rows[8907])
    updates = sorted(rows[6933] + rows[8921])
    n = len(calls)
    need(0 < n <= 2**64 and n == len(rows['start']) == len(ends), "O2: unmatched or empty run")
    need(n == len(updates) == len(rows[1501]) == len(rows[1512]) and n * len(WIDTH) == len(rows[1382]) == len(rows[1384]),
         "O3: missing or extra update or count")
    need(len(rows[main+60]) == 1, 'O6: no unique relocation')
    need(len(rows[1454]) == len(rows[1474]) == 1 and rows[1454][0].fp == rows[1474][0].fp
         and rows[1454][0].index + 10 == rows[1474][0].index < calls[0].index, "O3: parameter initializer")
    need(len(rows[6905]) == len(rows[2404]) == len(rows[6918]), "O2: input wrapper count")
    for site, wrapper, entry in zip(rows[6905], rows[2404], rows[6918], strict=True):
        need(site.fp == entry.fp and site.index + 6 == wrapper.index < entry.index
             and wrapper.fp == wrapper.ap == site.ap + 7, "O2: input wrapper frame")
    frames = []
    for j, call in enumerate(calls):
        start, end, jump, update = rows['start'][j], ends[j], updates[j], rows[1501][j]
        need(start.index == call.index + 1 and start.index < end.index and start.fp == start.ap == call.ap + 2
             and call.fp == end.fp and end.pc == call.pc + 1, "O2: entry frame or return site")
        need(end.index < jump.index and jump.fp == end.fp and jump.pc.offset == ENTRY[call.pc.offset]
             and update.index == jump.index + 1 and update.fp == jump.ap + 2, "O3: call/update pairing")
        checks = rows[1382][10*j:10*j+10]
        limit = calls[j+1].index if j+1 < n else rows[main+60][0].index
        suffix = rows[1512][j]
        need(update.index < suffix.index < checks[0].index and suffix.index + 188 < limit
             and suffix.fp == update.fp, "O3: group outside update")
        returned = REGS.unpack_from(stream, REGS.size * (suffix.index + 188))
        need(returned == (0, jump.pc.offset + 2, suffix.ap.offset + 163, jump.fp.offset),
             "O3: update return differs from the compiled suffix")
        for check, test in zip(checks, rows[1384][10*j:10*j+10], strict=True):
            need(check.index + 2 == test.index and test.fp == check.fp, "O3: validation instruction missing")
        frames.append((call, start, end, update, suffix, checks))
    return rows, frames


def slots(m, call, start, end, update, observe_class=None):
    """Resolve the selector in the appropriate class table independently of the update frame."""
    old = call.pc.offset == 8906
    ctx = m[call.fp - 3]
    mode = m[ctx]
    need(mode in (0, 1, 2), "O2: entry type")
    selector = m[m[ctx + 4] + 4]
    cls = m[call.fp + (0 if old else 1)]
    count, table = m[cls + (1 + 2*mode)], m[cls + (2 + 2*mode)]
    size = 2 if old else 4
    matches = [table + (size*i) for i in range(count) if m[table + (size*i)] == selector]
    if old and not matches and count and m[table] == 0:
        matches = [table]  # Cairo 0 fallback.
    need(len(matches) == 1, "O2: missing or ambiguous selector")
    point, code = matches[0], cls + (10 if old else 7)
    off = m[point + 1]
    need(0 <= off < m[code] and m[code + 1] + off == start.pc == m[call.fp + (2 if old else 4)], "O2: entry offset")
    spec = cls + 7 if old else point + 2
    n, names = m[spec], m[spec + 1]
    need(n <= len(WIDTH) and (n, names) == (m[update.fp - 5], m[update.fp - 4]), "O2: builtin list")
    if old:
        need(m[start.fp - 6] == selector, "O2: legacy selector")
        args = m[start.fp - 5] + 1
    else:
        need(point == m[call.fp + 2] and m[end.ap - 3] in (0, 1), "O2: selected entry or status")
        args = start.fp + (-n - 6)
    back = end.ap + (-n - (2 if old else 5))
    need(back == m[update.fp - 3], "O2: return subset")
    types = [m[names + j].to_bytes(32, 'big').lstrip(b'\0').decode('ascii') for j in range(n)]
    need([name for name in WIDTH if name in types] == types, "O2: missing, repeated or reordered builtin")
    if observe_class is not None:
        observe_class(m, m[ctx+1], old, mode, selector, off, tuple(types), m[code+1], m[code])
    return {name: (m[args + j], m[back + j]) for j, name in enumerate(types)}, (m[ctx+1], mode, selector, off)


def record(name, before, after, width, count, selected, cell, expected, split):
    need(cell.segment == split.segment and 0 <= cell.offset < split.offset, "O5: count outside prefix")
    need(cell == expected, "O5: count address differs from the update pointer")
    need(selected is None or selected == (before, after), "O2: argument or return differs")
    need(width == WIDTH[name] and type(count) is int and 0 <= count < 2**128 and before + (width*count) == after,
         "O3: invalid advance or width")


def gap(name, previous, current):
    delta = current.offset - previous.offset
    w = WIDTH[name]
    need(previous.segment == current.segment and 0 <= delta < 2**64*w and delta % w == 0
         and (name != 'range_check' or delta == 0), "O4: broken handoff or OS gap")
    return delta // w


def reservation(cursor, rc, split):
    """Recover one gap in the schedule used by OsComposition.separated."""
    nxt = rc + len(WIDTH)
    need(cursor.segment == rc.segment == split.segment and cursor.offset <= rc.offset
         and nxt.offset <= split.offset, "O5: overlapping, reordered or out-of-prefix reservation")
    return nxt


def closing(base, split, stop, length):
    need(base.segment == split.segment == stop.segment and base.offset <= stop.offset < 2**64, "O1: range endpoints")
    need(0 <= split.offset-base.offset < 2**64, "O5: net OS movement")
    need(stop != base and type(length) is int and 0 <= length < 2**128 and split + length == stop, "O6: split")


def boundary(b, e, seg):
    need(b == Ptr(seg.index, 0) and e == Ptr(seg.index, seg.size), "O1: entry/exit differs from PIE")


def reject(counters, label, fn, *args):
    """Change one observation after the clean replay. Require its own rule to fail."""
    try:
        fn(*args)
    except ValueError as err:
        if str(err).startswith(label + ':'):
            counters[label] += 1
            return
        raise
    raise ValueError(f"accepted a changed {label} observation")


def returned_slots(m, end, stops):
    """Bind the sources in the compiled closing code to the expected PIE boundaries."""
    f, a = end.fp, end.ap - 21
    sources = dict(pedersen=f+9, range_check=f+8, bitwise=f+11, ec_op=a-2, poseidon=a-1,
                   range_check96=f+13, add_mod=f+14, mul_mod=f+15)
    for name, slot in sources.items():
        need(m[slot] == stops[name], f"O1: wrong closing source for {name}")


def check(m, meta, rows, frames, observe_class=None):
    main = meta.program.main
    entry, end = rows[main][0], rows['end']
    need(list(meta.program.builtins) == MAIN_BUILTINS, "O1: main header order")
    n = len(meta.program.builtins)
    need(entry.fp == entry.ap == Ptr(1, n+2) and end.ap == Ptr(1, meta.execution_segment.size),
         'O1: main stack boundaries')
    bases, stops, mutations = {}, {}, Counter()
    for i, name in enumerate(meta.program.builtins):
        seg = meta.builtin_segments[name]
        b, e = m[entry.fp + (i-n-2)], m[end.ap + (i-n)]
        boundary(b, e, seg)
        reject(mutations, 'O1', boundary, b+1, e, seg)
        reject(mutations, 'O1', boundary, b, e+1, seg)
        bases[name], stops[name] = b, e
    returned_slots(m, end, stops)
    base, stop = bases['range_check'], stops['range_check']
    reloc, neq, test = [rows[main+k] for k in (60, 64, 67)]
    need(len(reloc) == len(neq) == len(test) == 1 and reloc[0].index < neq[0].index < test[0].index < end.index
         and entry.fp == reloc[0].fp == neq[0].fp == test[0].fp == end.fp, "O6: missing final checks")
    split = m[entry.fp + 5]
    need(m[reloc[0].ap - 2] == m[reloc[0].ap - 1] == split and m[entry.fp + 8] == stop
         and m[neq[0].ap - 2] == base and m[neq[0].ap - 1] == stop
         and m[test[0].ap - 1] == m[base], "O6: relocation or final assertions")
    closing(base, split, stop, m[base])
    reject(mutations, 'O6', closing, base, split, stop, m[base]+1)
    for k in range(stop.offset):
        v = m[base + k]
        need(type(v) is int and 0 <= v < 2**128, "whole_values: missing or oversized range check")
    prior = dict(bases, range_check=split)
    own, used, ports, outcomes = Counter(), Counter(), Counter(), Counter()
    identity = []
    counts = set()
    cursor = base + 1
    encodings, widths = rows[1454][0].fp + 1, rows[1474][0].fp + 11
    for j, (name, width) in enumerate(WIDTH.items()):
        need(m[encodings+j] == int.from_bytes(name.encode("ascii"), "big") and m[widths+j] == width,
             "O2: initialized name or width differs")
    sites_in_order = iter(rows[6905])
    windows = {k: [] for k in MODULAR}
    for call, start, ret, update, suffix, checks in frames:
        selected, key = slots(m, call, start, ret, update, observe_class)
        if call.pc.offset == 6918:
            site = next(sites_in_order)
            need(call.index == site.index + 166 + len(selected) and call.ap == site.ap + 123 + len(selected)
                 and m[call.fp + 9] == m[update.fp - 6] and m[call.fp + 10] == m[update.fp - 7]
                 and m[call.fp + 14] == len(selected) and m[call.fp + 15] == m[update.fp - 4],
                 "O2: input and return selections differ")
        need(suffix.index == update.index + 159 + len(selected) and suffix.ap == update.fp + 117,
             "O3: selection length or frame")
        status = 'legacy' if call.pc.offset == 8906 else ('failed' if m[ret.ap - 3] else 'returned')
        outcomes[status] += 1
        outcomes['no_slots'] += not selected
        ports.update(selected.keys())
        rc, before_vector, after_vector = m[update.fp - 8], m[update.fp - 6], m[update.fp]
        cursor = reservation(cursor, rc, split)
        need(m[m[update.fp - 7]] == encodings and m[m[update.fp - 7]+1] == widths and m[suffix.ap + 161] == cursor
             and m[suffix.ap + 162] == after_vector, "O3: width pointer or update outputs")
        advances = []
        for j, (name, row) in enumerate(zip(WIDTH, checks, strict=True)):
            cell, p, q, w = [m[row.fp + x] for x in (-6, -5, -4, -3)]
            need((p, q, w) == (m[before_vector+j], m[after_vector+j], m[widths+j]), "O3: validation uses different vector")
            need(cell not in counts, "O5: repeated count address")
            counts.add(cell)
            c = m[cell]
            record(name, p, q, w, c, selected.get(name), cell, rc+j, split)
            if name in selected:
                for pair in [(p+1, q), (p, q+1)]:
                    reject(mutations, 'O2', record, name, p, q, w, c, pair, cell, rc+j, split)
            reject(mutations, 'O3', record, name, p, q, w, c+1, selected.get(name), cell, rc+j, split)
            reject(mutations, 'O5', record, name, p, q, w, c, selected.get(name), split, rc+j, split)
            if name in CHAINED:
                own[name] += gap(name, prior[name], p)
                if name in MODULAR and (name in selected or c):
                    # Keep unused selected ports distinct from advances made without a port.
                    windows[name].append(dict(call=len(identity), class_hash=hex(key[0]), kind=key[1],
                                              selector=hex(key[2]), entry=key[3], status=status,
                                              selected=name in selected, first=p.offset//w, stop=q.offset//w))
                reject(mutations, 'O4', gap, name, prior[name], Ptr(p.segment + 1, p.offset))
                prior[name] = q
            used[name] += c
            advances.append(c)
        identity.append((key, status, tuple(selected), tuple(advances)))
    for name in CHAINED:
        own[name] += gap(name, prior[name], stops[name])
        need(own[name] < 2**64, "O4: aggregate OS usage bound")
    paths = deploy_paths(meta.program, rows, m)
    summary = dict(modular_windows=windows, rejected=mutations, calls=len(frames), checks=len(counts),
                   outcomes=outcomes, slots=ports, own=own, instances=used,
                   split=split.offset, stop=stop.offset, attempts=len(rows[6785])+len(rows[8825]),
                   contract_syscalls=len(rows[9705]), library_syscalls=len(rows[9802]),
                   deployments=sum(paths.values()), replacements=len(rows[10568]))
    if paths or rows[10072]:
        summary.update(deployment_paths=paths, deploy_syscall_attempts=len(rows[10072]))
    return summary, identity


def compare_sites(program, historical):
    """All selected #163 words. Only two PC-relative immediates change when main moves."""
    from check_os_snapshot import fragments
    shift = 13 if historical else 0
    need(program.main == 16090 - shift, "wrong main")
    for name, start, words in fragments():
        for pc, word in enumerate(words, start):
            at = pc - shift if name == 'main_exit' else pc
            if pc in (16151, 16155):
                word = (word + shift) % program.prime
            need(program.data[at] == word, f"unexpected {name} word at {at}")


def provenance(digest, historical, program_hash, first, last, steps):
    if historical:
        need(FIXTURES.get(digest) == (first, last, steps), "unknown historical PIE")
        need(program_hash == HISTORICAL, "wrong historical program")
    else:
        need(program_hash == int(json.loads(SNAPSHOT.read_text())['os'], 16), "OS differs from December 28 snapshot")


def check_core(url, historical):
    pin = json.loads(SNAPSHOT.read_text())
    observations = [(pin['block'], pin['block_hash'], int(pin['os'], 16))]
    if historical:
        observations = [
            (26083188, '0x3c1769b9b0107b5eb7f9efbd1d079eca0a86421f02734f0c3082655d1cab88e8', HISTORICAL),
            (26084000, '0x153ed9b93fb0cd24646a3e60f9f74fb335085ad165ba795cb242f917f43ec72d', HISTORICAL),
        ]
    need(int(rpc(url, 'eth_chainId', []), 16) == 1, "wrong Ethereum chain")
    for n, block_hash, expected in observations:
        block = rpc(url, 'eth_getBlockByNumber', [hex(n), False])
        need(block['hash'] == block_hash and int(block['number'], 16) == n, "wrong Ethereum block")
        ref = dict(blockHash=block_hash, requireCanonical=True)
        word = rpc(url, 'eth_call', [dict(to=pin['proxy'], data=GETTERS['os']), ref])
        need(word.lower() == f"{expected:#066x}", "wrong Core programHash()")


def check_roots(url, header):
    need(int(rpc(url, 'starknet_chainId', []), 16) == int.from_bytes(b'SN_MAIN', 'big'), "wrong Starknet chain")
    for i in (0, 1):
        n = header[2+i]
        block = rpc(url, 'starknet_getBlockWithTxHashes', [dict(block_number=n)])
        need(block['block_number'] == n and int(block['block_hash'], 16) == header[4+i]
             and int(block['new_root'], 16) == header[i], f"wrong boundary at Starknet block {n}")


def runner_trace(runner, pie, path, steps):
    """One file for the segmented reader and Lean. Reject wrong extents before mapping."""
    with path.open("xb") as dest:
        subprocess.run([runner.resolve(), pie], check=True, stdout=dest)
    need(type(steps) is int and steps > 0 and path.stat().st_size == REGS.size * steps, "runner trace extent")


def check_frames(report, frames, memory, bases, sizes):
    """Agree on the cut, registers, addresses and all ten rows, in the same order."""
    def relocate(value):
        if type(value) is int:
            return value
        s, k = value
        need(0 <= s < len(bases) and 0 <= k <= sizes[s], "invalid frame pointer")
        return bases[s] + k

    need(len(report) == len(frames), "Lean frame count differs")
    digest = hashlib.sha256()
    for i, (line, frame) in enumerate(zip(report, frames, strict=True)):
        _, start, end, update, _, checks = frame
        values = [start.index, end.index-start.index, *start[1:], *end[1:],
                  memory[update.fp-6], memory[update.fp], memory[update.fp-8]]
        need(len(checks) == len(WIDTH), "incomplete validation frame")
        for row in checks:
            values.extend((memory[row.fp-5], memory[row.fp-4], memory[memory[row.fp-6]]))
        expected = "OS_FRAME " + " ".join(str(relocate(v)) for v in values)
        need(line == expected, f"Lean frame {i} differs from the segmented replay")
        digest.update((expected + "\n").encode("ascii"))
    return digest.hexdigest()


def confirm_dispatch(lines, main, calls, completed=False):
    """A trace-only or older reader cannot confirm compiled call sites."""
    need(main in (16077, 16090), "unknown dispatch profile")
    checks = [line for line in lines if line.startswith("Lean checked December ")]
    expected = [f"Lean checked December setup, exit and {calls} compiled dispatches."]
    need(checks == (expected if main == 16090 else []), "wrong Lean dispatch coverage")
    total = "Lean rechecked compiled dispatches on the same total memory."
    need(lines.count(total) == int(completed and main == 16090), "wrong completed dispatch coverage")


def confirm_memory(lines, steps, missing):
    """Require the sparse trace check even when supplied with numeric tables."""
    sparse = f"Lean checked {steps} transitions in sparse PIE memory."
    complete = f"Lean checked {steps} transitions in completed builtin memory."
    guard = "Lean checked an output-only extension of the original PIE."
    expected = [sparse] if missing is None else [sparse, complete]
    need([line for line in lines if line.startswith("Lean checked ") and " transitions in " in line] == expected,
         "Lean did not confirm the entire trace")
    need(lines.count(guard) == int(missing is not None), "wrong output extension evidence")
    if missing is not None:
        need(f"Proposed {missing} missing builtin outputs." in lines and
             "Lean checked complete numeric records and original range cells." in lines and
             "Lean checked all seven segment kinds on the proposed completion." in lines and
             "Lean rechecked the chain rules with zero for remaining holes." in lines,
             "incomplete reference check")


def lean_trace(z, memory, trace, main, steps, calls, reference=None):
    """Give Lean the original sparse memory and every unfiltered trace row."""
    from check_os_batch import relocate
    root = Path(__file__).resolve().parents[1]
    bases, sizes = relocate(json.loads(z.read("metadata.json")))
    extra = ["--records", reference[0]] if reference is not None else []
    out = subprocess.check_output(
        ["lake", "--wfail", "exe", "hc-os-trace",
         *extra, memory, trace, str(main), str(steps), *map(str, sizes)], cwd=root / "checker", text=True)
    confirm_memory(out.splitlines(), steps, reference[1] if reference is not None else None)
    need(f"Lean checked {calls} disjoint call windows over {steps} rows." in out.splitlines(),
         "incomplete Lean call partition")
    confirm_dispatch(out.splitlines(), main, calls, reference is not None)
    need(f"Lean checked the pointer chains for {calls} calls." in out.splitlines(),
         "Lean call count differs from VM observations")
    # An unbacked pointer value is not a memory address. Independently count
    # tagged values beyond the final extra segment without extending the image.
    past = 0
    if len(sizes) > 15:
        limit = ((len(sizes)-1) << 47) + sizes[-1]
        with memory.open("rb") as raw:
            for chunk in iter(lambda: raw.read(40 * 65536), b""):
                past += sum(hi == 1 << 63 and lo > limit
                            for lo, hi in struct.iter_unpack("<8xQ16xQ", chunk))
    need(f"Stored pointers past the final extra segment: {past}" in out.splitlines(),
         "stored pointer count differs")
    return [line for line in out.splitlines() if line.startswith("OS_FRAME ")], bases, sizes, past


def audit(path, args):
    from starkware.cairo.bootloaders.hash_program import HashFunction, compute_program_hash_chain
    from starkware.cairo.lang.vm.cairo_pie import CairoPieMetadata

    # Use one copy for both the Rust VM and the independent reader. Refuse unknown
    # historical files before parsing them. Only use trusted inputs and VM binaries.
    with tempfile.TemporaryDirectory() as tmp:
        saved = Path(tmp) / "input.zip"
        shutil.copyfile(path, saved)
        with saved.open("rb") as source:
            digest = hashlib.file_digest(source, "sha256").hexdigest()
        if args.historical:
            need(digest in FIXTURES, "unknown historical PIE")
        with zipfile.ZipFile(saved) as z, ExitStack() as mapped:
            meta = CairoPieMetadata.Schema().loads(z.read("metadata.json"))
            steps = json.loads(z.read("execution_resources.json"))["n_steps"]
            program_hash = compute_program_hash_chain(meta.program, HashFunction.BLAKE)
            if not args.historical:
                provenance(digest, False, program_hash, None, None, steps)
            compare_sites(meta.program, args.historical)
            trace = saved.with_name("trace.bin")
            runner_trace(args.runner, saved, trace, steps)
            with trace.open("rb") as raw, mmap.mmap(raw.fileno(), 0, access=mmap.ACCESS_READ) as stream:
                rows, frames = sites(stream, meta.program.main, steps)
            memory = saved.with_name("memory.bin")
            memory_image(z, memory)
            checked = getattr(args, "lean", False)
            if checked:
                report, bases, sizes, past = lean_trace(
                    z, memory, trace, meta.program.main, steps, len(frames), getattr(args, "reference", None))
            observer = getattr(args, "observe_class", None)
            reader = mapped.enter_context(memory.open("rb"))
            image = mapped.enter_context(mmap.mmap(reader.fileno(), 0, access=mmap.ACCESS_READ))
            mem = Cells(image, meta)
            if observer is not None:
                with trace.open("rb") as raw, mmap.mmap(raw.fileno(), 0, access=mmap.ACCESS_READ) as stream:
                    observer.trace(stream, frames, mem)
            header = [mem[meta.builtin_segments["output"].index, i] for i in range(6)]
            first, last = header[2]+1, header[3]
            provenance(digest, args.historical, program_hash, first, last, steps)
            if args.starknet:
                check_roots(args.starknet, header)
            summary, identity = check(mem, meta, rows, frames, observer)
            if checked:
                summary["lean_frames_sha256"] = check_frames(report, frames, mem, bases, sizes)
                if past:
                    summary["stored_pointers_past_end"] = past
            need(last-first+1 == mem[rows[meta.program.main][0].fp + 3], "wrong number of blocks")
            summary.update(blocks=[first, last], steps=steps, lean_steps=steps if checked else 0, sha256=digest, program_hash=hex(program_hash),
                           profile='historical' if args.historical else 'snapshot', starknet_rpc=bool(args.starknet),
                           ethereum_providers=len(args.eth), initial_root=hex(header[0]), final_root=hex(header[1]))
            return summary, identity


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("pie", type=Path, nargs='+')
    parser.add_argument("--runner", type=Path, required=True, help="upstream VM os-replay binary")
    parser.add_argument("--historical", action="store_true", help="only the pinned September 29 PIEs")
    parser.add_argument("--eth", action="append", default=[], help="Ethereum archive RPC")
    parser.add_argument("--starknet", help="Starknet mainnet RPC for boundary roots and hashes")
    parser.add_argument("--lean", action="store_true", help="also check every VM step in Lean")
    parser.add_argument("--compare-split", action="store_true", help="supply left, right and joint PIEs in that order")
    args = parser.parse_args()
    if args.compare_split and len(args.pie) != 3:
        parser.error("--compare-split needs three PIEs")
    for url in args.eth:
        check_core(url, args.historical)
    runs = []
    for path in args.pie:
        result = audit(path, args)
        runs.append(result)
        print(json.dumps(result[0], sort_keys=True), flush=True)
    if args.compare_split:
        (a, x), (b, y), (ab, xy) = runs
        need(a['blocks'][1] + 1 == b['blocks'][0] and ab['blocks'] == [a['blocks'][0], b['blocks'][1]]
             and a['final_root'] == b['initial_root'] and ab['initial_root'] == a['initial_root']
             and ab['final_root'] == b['final_root'] and x + y == xy, "split composition differs")
        print("Split roots, call identities, statuses, slots and advances match the joined run.")
    print("Replay evidence only. No public-input, proof-system or modular batch certification.")


if __name__ == '__main__':
    main()
