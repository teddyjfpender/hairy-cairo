"""Extract sparse modular evidence and check the existing Lean batch model.

Build once from the repository root:
  (cd spec && lake build --wfail HairyCairoSpec.Trust.OsBatchFailure)
  (cd spec && lake env lean -DwarningAsError=true --run ../tools/check_os_batch.lean --self-test)
  python3 -I tools/check_os_batch.py --historical path/to/15630654-15630683.zip

The default compares the OS header hash with the December snapshot using the
same cairo-lang environment as check_os_replay.py. The historical mode uses
that script's exact archive allowlist. This tool checks the supplied PIE data
only. Add --runner to check secure execution and intersect batches with call windows.
"""
import argparse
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
from check_os_replay import FIXTURES, Ptr, address, need, provenance  # noqa: E402
from check_os_snapshot import MAIN_BUILTINS, PRIME  # noqa: E402

ROOT = Path(__file__).resolve().parents[1]
FAMILIES = ("add_mod", "mul_mod")
CELL = struct.Struct("<Q32s")


def relocate(meta):
    """Place the program at one and append segments by index, as for VM relocation."""
    need(meta["program"]["builtins"] == MAIN_BUILTINS, "unexpected OS builtin order")
    groups = [meta["program_segment"], meta["execution_segment"],
              *(meta["builtin_segments"][k] for k in MAIN_BUILTINS),
              meta["ret_fp_segment"], meta["ret_pc_segment"], *meta["extra_segments"]]
    bases, sizes, end = [], [], 1
    for i, seg in enumerate(groups):
        length = seg["size"]
        need(i < 2**16 and type(seg["index"]) is int and i == seg["index"] and
             type(length) is int and 0 <= length < 2**47,
             "invalid or unordered segment")
        bases.append(end)
        sizes.append(length)
        end += length
    need(end < 2**64, "relocation exceeds address bounds")
    return bases, sizes


def encoded(p):
    return (1 << 63) | (p.segment << 47) | p.offset


def pointer(v, sizes, width):
    """Only dereference a value typed as a relocatable pointer by the PIE."""
    need(v >> 255 == 1 and (v - (1 << 255)) < 2**63, "invalid relocatable value")
    p = address(v)
    need(p.segment < len(sizes) and p.offset + width <= sizes[p.segment],
         "pointer leaves its original segment")
    return p


def read(z, keys):
    """Stream in bounded space. Keep every requested cell once and reject holes."""
    found = {}
    with z.open("memory.bin") as memory:
        for chunk in iter(lambda: memory.read(40 * 65536), b""):
            need(len(chunk) % 40 == 0, "partial PIE word")
            for addr, raw in CELL.iter_unpack(chunk):
                if addr not in keys:
                    continue
                need(addr not in found, "duplicate PIE observation")
                found[addr] = int.from_bytes(raw, "little")
    need(len(found) == len(keys), "missing referenced PIE word")
    return found


class HeaderRanges:
    """Two disjoint packed ranges. No set proportional to a claimed segment size."""

    def __init__(self, intervals):
        self.add, self.mul = intervals

    def __len__(self):
        return len(self.add) + len(self.mul)

    def __contains__(self, address):
        return address in self.add or address in self.mul


def extract(z, *, allow_empty=False):
    """Keep headers, exactly the referenced triples, and their four-limb operands."""
    names = z.namelist()
    for member in ("metadata.json", "execution_resources.json", "memory.bin"):
        need(names.count(member) == 1, f"missing or duplicate {member}")
    memory_bytes = z.getinfo("memory.bin").file_size
    need(memory_bytes % CELL.size == 0, "partial PIE word")
    meta = json.loads(z.read("metadata.json"))
    counts = json.loads(z.read("execution_resources.json"))["builtin_instance_counter"]
    bases, sizes = relocate(meta)
    ends, ranges = [], []
    for name in FAMILIES:
        seg = meta["builtin_segments"][name]["index"]
        size = sizes[seg]
        count = counts[name+"_builtin"]
        need(type(count) is int and size % 7 == 0 and count == size//7, "wrong modular extent")
        ends.extend([bases[seg], bases[seg]+size])
        start = encoded(Ptr(seg, 0))
        ranges.append(range(start, start+size))
    keys = HeaderRanges(ranges)
    need(len(keys) <= memory_bytes // CELL.size, "missing words for modular extents")
    if not keys:
        need(allow_empty, "no modular rows in this run")
        return ends, {}
    headers = read(z, keys)
    triples, limbs, offsets = [], set(), set()
    cells = {}

    def put(p, value):
        addr = bases[p.segment] + p.offset
        need(value < PRIME and cells.get(addr, value) == value, "inconsistent relocated cell")
        cells[addr] = value

    for name in FAMILIES:
        seg = meta["builtin_segments"][name]["index"]
        for off in range(0, sizes[seg], 7):
            start = Ptr(seg, off)
            row = [headers[encoded(start+j)] for j in range(7)]
            v, o = pointer(row[4], sizes, 4), pointer(row[5], sizes, 3)
            for j, word in enumerate(row):
                if j in (4, 5):
                    p = v if j == 4 else o
                    word = bases[p.segment] + p.offset
                put(start+j, word)
            offsets.update(encoded(o+j) for j in range(3))
            triples.append((v, o))

    del headers
    table = read(z, offsets)
    del offsets
    for v, o in triples:
        for j in range(3):
            off = table[encoded(o+j)]
            need(off < 2**64 and v.offset+off+4 <= sizes[v.segment], "operand leaves its original segment")
            put(o+j, off)
            limbs.update(encoded(v+off+i) for i in range(4))
    del triples, table
    for addr, word in read(z, limbs).items():
        put(address(addr), word)
    return ends, cells


def compare(ends, cells):
    """Independent arithmetic and batch counts for comparison with the Lean decision."""
    def integer(addr):
        values = [cells[addr+j] for j in range(4)]
        need(all(0 <= w < 2**96 for w in values), "invalid 96-bit limb")
        return sum(w << (96*j) for j, w in enumerate(values))

    counts = {}
    for name, start, stop in zip(FAMILIES, ends[::2], ends[1::2], strict=True):
        remaining = 0
        batches = 0
        longest = 0
        expected = None
        for a in range(start, stop, 7):
            p = integer(a)
            v, o, n = (cells[a+j] for j in (4, 5, 6))
            need(p > 0 and 0 < n < 2**64, "invalid modulus or batch size")
            if remaining:
                need(expected == (p, v, o, n), "invalid batch continuation")
            else:
                batches += 1
                longest = max(longest, n)
            x, y, z = (integer(v+cells[o+j]) for j in range(3))
            lhs = x+y if name == "add_mod" else x*y
            need((lhs-z) % p == 0, f"{name} equation failed at {a}")
            remaining = n-1
            expected = (p, v, o+3, remaining)
        need(remaining == 0, "unfinished batch")
        counts[name] = dict(rows=(stop-start)//7, batches=batches, longest=longest)
    return counts


def bind_windows(replay, name, base, cells, totals):
    """Intersect checked, half-open pointer slices with whole-segment batch boundaries."""
    windows = replay["modular_windows"][name]
    rows = totals["rows"]
    previous, cursor, used, selected = -1, 0, 0, 0
    active, omitted = {}, 0
    starts = [0]
    for i in range(rows):
        begins = i == 0 or cells[base + 7*(i-1) + 6] == 1
        starts.append(starts[-1] + int(begins))
    need(starts[-1] == totals["batches"], "inconsistent modular batch count")
    details = []
    for w in windows:
        index, lo, hi = w["call"], w["first"], w["stop"]
        need(all(type(x) is int for x in (index, lo, hi)), "invalid modular window")
        need(previous < index < replay["calls"] and cursor <= lo <= hi <= rows, "unordered modular window")
        need(type(w["selected"]) is bool and (w["selected"] or hi > lo), "empty unselected window")
        need(w["status"] in ("returned", "failed", "legacy"), "unknown modular exit")
        previous, cursor = index, hi
        used += hi-lo
        selected += int(w["selected"])
        if hi > lo:
            if w["selected"]:
                active[w["status"]] = active.get(w["status"], 0) + 1
            else:
                omitted += hi-lo
        # The countdown is from the validated full segment. Never truncate the
        # equation at the call's stop, even when the following rows belong to the OS.
        crossed_in = lo < hi and starts[lo+1] == starts[lo]
        beyond = cells[base + 7*(hi-1) + 6] - 1 if hi > lo else 0
        need(0 <= beyond <= rows-hi, "batch crosses segment stop")
        details.append(dict(call=index, rows=hi-lo, starts=starts[hi]-starts[lo],
                            continuation=crossed_in, required_after_stop=beyond))
    need(used == replay["instances"][name] and rows == used + replay["own"][name],
         "modular pointer totals disagree")
    need(selected == replay["slots"].get(name, 0), "modular port count differs")
    return dict(windows=details, advanced_by_exit=active, rows_outside_calls=rows-used,
                rows_without_port=omitted, contract_coverage="excluded")


def audit(pie, historical, *, allow_empty=False, replay=None):
    """Check a private copy and return its digest and measured counts."""
    with tempfile.TemporaryDirectory() as tmp:
        archive = Path(tmp)/"input.zip"
        shutil.copyfile(pie, archive)
        with archive.open("rb") as f:
            digest = hashlib.file_digest(f, "sha256").hexdigest()
        if historical:
            need(digest in FIXTURES, "unknown historical PIE")
        with zipfile.ZipFile(archive) as z:
            if not historical:
                from starkware.cairo.bootloaders.hash_program import HashFunction, compute_program_hash_chain
                from starkware.cairo.lang.vm.cairo_pie import CairoPieMetadata
                program = CairoPieMetadata.Schema().loads(z.read("metadata.json")).program
                provenance(digest, False, compute_program_hash_chain(program, HashFunction.BLAKE), None, None, None)
            ends, cells = extract(z, allow_empty=allow_empty)
        path = Path(tmp)/"cells.txt"
        with path.open("w") as out:
            print(*ends, file=out)
            for key, value in sorted(cells.items()):
                print(key, value, file=out)
        result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--run",
                        "../tools/check_os_batch.lean", str(path)], cwd=ROOT/"spec", check=True, stdout=subprocess.PIPE, text=True)
        counts = compare(ends, cells)
        a, b = (counts[name]["rows"] for name in FAMILIES)
        need(f"Checked {a} AddMod and {b} MulMod rows in {len(cells)} observed cells."
             in result.stdout.splitlines(), "Lean batch measurements disagree")
        if replay is not None:
            need(replay["sha256"] == digest, "different modular and CPU archives")
            for name, base in zip(FAMILIES, ends[::2], strict=True):
                counts[name]["attribution"] = bind_windows(replay, name, base, cells, counts[name])
        return digest, counts, result.stdout


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--historical", action="store_true", help="only the pinned September PIEs")
    parser.add_argument("--runner", type=Path, help="also replay this archive and attribute modular windows")
    parser.add_argument("pie", type=Path)
    args = parser.parse_args()
    replay = None
    if args.runner:
        import check_os_replay
        args.starknet, args.eth = None, []
        replay, _ = check_os_replay.audit(args.pie, args)
    digest, counts, output = audit(args.pie, args.historical, replay=replay)
    print(output, end="")
    print(json.dumps(counts, sort_keys=True))
    print("Historical" if args.historical else "December snapshot", digest)
    print("PIE observations only. Circuit execution and deployed AIR correspondence remain open.")


if __name__ == "__main__":
    main()
