"""Check executed EvalCircuit fragments for one Sierra class in a December PIE.

Use the pinned cairo-lang environment, hc-oracle 2.22.0 and a secure os-replay.
Fresh VM steps, original segmented memory and the rebuilt class are required.
The reader accepts direct-buffer success exits with nonempty addition and
multiplication tables. An unsupported evaluation fails the entire sample.
"""
import argparse
from bisect import bisect_right
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import zipfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_os_batch as batch  # noqa: E402
import check_os_replay as replay  # noqa: E402
import os_class_identity as identity  # noqa: E402
import os_corpus as corpus  # noqa: E402
from check_contract_class import call  # noqa: E402
from check_os_replay import Ptr, need  # noqa: E402

ROOT = Path(__file__).resolve().parents[1]


def rebuild(args, tmp):
    """Hash the original ABI string before decoding it for the compiler."""
    need(call(args.oracle, "version").strip() == identity.VERSION, "wrong pinned oracle")
    source = identity.read(args.sierra, args.class_hash)
    selectors = identity.selectors(source)
    key = corpus.felt(identity.query(args.oracle, "class-hash", source))
    need(key == args.class_hash, "different Sierra identifier")
    artifact, casm, parts = tmp/"class.json", tmp/"casm.json", tmp/"parts"
    artifact.write_bytes(corpus.canonical(dict(source, abi=json.loads(source["abi"]))))
    call(args.oracle, "class-casm", artifact, "-o", casm)
    call(args.oracle, "class-inputs", artifact, "-o", parts)
    compiled = json.loads(casm.read_bytes())
    need(set(corpus.class_table(compiled)[2]) == selectors, "different rebuilt selectors")
    return compiled, parts/"input.sierra.json"


def sites(sierra, compiled):
    """Pair static evaluator sites in emission order. Lean checks each visited specialization."""
    types = {}
    for item in sierra["libfunc_declarations"]:
        op = item["long_id"]
        if op["generic_id"] == "eval_circuit":
            arg, = op["generic_args"]
            ident = item["id"]["id"]
            need(ident not in types, "duplicate evaluator declaration")
            types[ident] = arg["Type"]["id"]
    declarations = []
    for i, stmt in enumerate(sierra["statements"]):
        if "Invocation" in stmt:
            key = stmt["Invocation"]["libfunc_id"]["id"]
            if key in types:
                declarations.append((i, types[key]))
    hints = [(pc, hint["EvalCircuit"]) for pc, group in compiled["hints"]
             for hint in group if "EvalCircuit" in hint]
    pcs = [pc for pc, _ in hints]
    need(hints and len(hints) == len(declarations), "missing EvalCircuit site or declaration")
    need(pcs == sorted(set(pcs)), "duplicate or reordered evaluator sites")
    return {pc: (*decl, hint) for decl, (pc, hint) in zip(declarations, hints, strict=True)}


def reference(buf):
    """The hint is at AP + 1 relative to the start of this specific fragment."""
    need(set(buf) == {"Deref"}, "unsupported evaluator buffer")
    arg = buf["Deref"]
    reg, offset = arg["register"], arg["offset"]
    need(reg in ("AP", "FP") and type(offset) is int and -32768 <= offset < 32768,
         "invalid hint reference")
    return [reg == "FP", offset + int(reg == "AP")]


def operands(code, pc, hint):
    """Recover candidate refs. Re-emission must reproduce all 25 original words."""
    need(19 <= pc and pc+6 <= len(code), "evaluator outside class")

    def dst(i):
        # All assertions after the first have already allocated the base cell.
        w = code[pc+i]
        fp = bool(w & (1 << 48))
        return [fp, (w & 65535)-32768 + int(not fp and i != -19)]

    need(reference(hint["n_add_mods"]) == dst(-7), "hint addition count differs")
    refs = [reference(hint["add_mod_builtin"]), reference(hint["mul_mod_builtin"]),
            dst(-8), dst(-7), dst(-1), reference(hint["n_mul_mods"]), dst(-19),
            *(dst(i) for i in range(-6, -2)), dst(-16), dst(-17)]
    need(2 < code[pc+5] < len(code) - pc - 4, "unsupported failure displacement")
    return refs, 23+code[pc+5]


def check_path(rows, pc):
    """Both next-PC and allocation effects are taken from the secure trace."""
    need(len(rows) == 23, "missing evaluator state")
    _, ap, fp = rows[0]
    expected = [pc-19, *range(pc-17, pc+1), pc+1, pc+3, pc+4, pc+6]
    for j, (address, ptr, frame) in enumerate(rows):
        delta = 0 if j == 0 else min(4, max(1, j-17))
        need((address, ptr, frame) == (expected[j], ap+delta, fp), "evaluator transition or exit differs")


class Visits:
    """Project only executed evaluators, without trusting a supplied PC list."""

    def __init__(self, key, sierra, compiled, bases, sizes, cells):
        self.key, self.bases, self.sizes, self.cells = key, bases, sizes, cells
        self.classes = corpus.CheckClass({key: corpus.class_table(compiled)})
        self.sites = sites(sierra, compiled)
        self.code = [int(w, 16) for w in compiled["bytecode"]]
        self.visits = {}
        self.calls = 0

    def relocate(self, p, *, endpoint=False):
        need(isinstance(p, Ptr) and 0 <= p.segment < len(self.sizes) and
             0 <= p.offset < self.sizes[p.segment] + int(endpoint), "address outside original segment")
        return self.bases[p.segment] + p.offset

    def observe(self, memory, p):
        value = memory[p]
        n = self.relocate(value, endpoint=True) if isinstance(value, Ptr) else value
        need(type(n) is int and 0 <= n < batch.PRIME, "noncanonical fragment cell")
        need(self.cells.setdefault(self.relocate(p), n) == n, "projection and execution disagree")
        return value

    def check_projection(self, memory):
        """Confirm every projected address in the runner's segmented memory reader."""
        for addr in self.cells:
            # Empty segments can share a base. The rightmost one at or
            # below the address must contain the actual observed word.
            seg = bisect_right(self.bases, addr) - 1
            need(seg >= 0, "projected address before program")
            p = Ptr(seg, addr - self.bases[seg])
            need(self.relocate(p) == addr, "different address in replay")
            self.observe(memory, p)

    def sample(self, stream, memory, start, ret, entry, i, pc):
        stmt, ty, hint = self.sites[pc]
        refs, jump = operands(self.code, pc, hint)
        need(start.index <= i-18 and i+4 < ret.index, "evaluator outside call")
        rows = []
        for j in range(i-18, i+5):
            s, p, a, f = replay.REGS.unpack_from(stream, replay.REGS.size*j)
            need(s == entry.segment, "evaluation left class segment")
            rows.append([self.relocate(Ptr(s, p)), self.relocate(Ptr(1, a), endpoint=True),
                         self.relocate(Ptr(1, f), endpoint=True)])
        check_path(rows, self.relocate(entry+pc))
        for off in range(pc-19, pc+6):
            need(self.observe(memory, entry+off) == self.code[off], "different executed code")
        ap, fp = (Ptr(1, v-self.bases[1]) for v in rows[0][1:])
        # The final JNZ fetches op0 at FP - 1 even on fallthrough.
        self.observe(memory, fp-1)
        args = [self.observe(memory, (fp if use_fp else ap)+off) for use_fp, off in refs]
        add, mul, ao, na, mo, nm, tail, *rest = args
        need(isinstance(add, Ptr) and isinstance(mul, Ptr) and add.segment == 11 and mul.segment == 12,
             "different modular segments")
        need(type(na) is int and type(nm) is int and na > 0 and nm > 0, "unsupported empty table")
        need(isinstance(ao, Ptr) and ao.segment == entry.segment and mo == ao+3*na and
             entry.offset <= ao.offset and mo.offset+3*nm <= entry.offset+len(self.code),
             "descriptor outside class")
        need(isinstance(tail, Ptr) and tail.segment == 10 and rest[-2:] == [0, 1], "invalid circuit input")
        need(all(type(x) is int and 0 <= x < 2**96 for x in rest[:4]), "invalid modulus limb")
        vs = self.observe(memory, ap)
        need(isinstance(vs, Ptr) and vs.segment == 10 and tail == vs+self.code[pc-18],
             "different values base")
        need([self.observe(memory, vs+j) for j in range(4)] == [1, 0, 0, 0], "invalid constant one")
        for p, table, count in [(add, ao, na), (mul, mo, nm)]:
            need([self.observe(memory, p+j) for j in range(7)] == [*rest[:4], vs, table, count],
                 "evaluator header differs from arguments")
        need([self.observe(memory, ap+j) for j in range(1, 4)] == [nm, 7*nm, 0],
             "actual count, advance or comparison differs")
        return dict(statement=stmt, ty=ty, refs=refs, jump=jump, rows=rows, step=i-18,
                    add=add.offset, mul=mul.offset, na=na, nm=nm)

    def trace(self, stream, frames, memory):
        self.trace_sha256 = hashlib.sha256(stream).hexdigest()
        self.classes.trace(stream, frames, memory)
        for index, (caller, start, ret, *_) in enumerate(frames):
            if hex(memory[memory[caller.fp-3]+1]) != self.key:
                continue
            need(caller.pc.offset == 6918, "legacy call to Sierra class")
            entry = memory[memory[caller.fp+1]+8]
            samples = []
            for i in range(start.index, ret.index):
                s, pc, _, _ = replay.REGS.unpack_from(stream, replay.REGS.size*i)
                need(s == entry.segment, "different class segment")
                rel = pc-entry.offset
                if rel in self.sites:
                    samples.append(self.sample(stream, memory, start, ret, entry, i, rel))
            if samples:
                self.visits[index] = samples
        self.check_projection(memory)

    def __call__(self, memory, key, *args):
        if hex(key) == self.key:
            self.classes.calls = self.calls
            self.classes(memory, key, *args)
        self.calls += 1


def schedule(key, visits, summary, ends):
    """Require all and only the selected class's nonempty paired slices."""
    windows = {}
    for name in batch.FAMILIES:
        rows = [w for w in summary["modular_windows"][name] if w["class_hash"] == key and w["first"] < w["stop"]]
        need(all(w["selected"] for w in rows), "unselected modular port advanced")
        windows[name] = {w["call"]: w for w in rows}
        need(len(rows) == len(windows[name]) and set(windows[name]) == set(visits),
             "unmatched modular call")
    need(visits, "no circuit evaluations for class")
    result = []
    previous_add = previous_mul = last = 0
    for i, samples in sorted(visits.items()):
        a, m = (windows[n][i] for n in batch.FAMILIES)
        need(all(a[k] == m[k] for k in ("kind", "selector", "entry", "status")), "different call identity")
        x, y = a["first"]*7, m["first"]*7
        stop, end = a["stop"]*7, m["stop"]*7
        need(previous_add <= x < stop <= ends[1]-ends[0] and previous_mul <= y < end <= ends[3]-ends[2],
             "call advances outside segment")
        previous_add, previous_mul = stop, end
        for sample in samples:
            need(all(type(sample[k]) is int and sample[k] > 0 for k in ("na", "nm")),
                 "unsupported empty or invalid table")
            need((x, y) == (sample["add"], sample["mul"]), "skipped or repeated modular headers")
            need(last <= sample["step"], "overlapping fragment")
            last = sample["step"]+22
            x += 7*sample["na"]
            y += 7*sample["nm"]
        need((x, y) == (stop, end), "unattributed modular rows")
        result.append(dict(call=i, samples=samples, add=[ends[0]+7*a["first"], ends[0]+stop],
                           mul=[ends[2]+7*m["first"], ends[2]+end]))
    return result


def totals(windows):
    """Aggregate only the matched class's evaluated calls."""
    samples = [s for w in windows for s in w["samples"]]
    return dict(calls=len(windows), evaluations=len(samples), steps=22*len(samples),
                add_rows=sum(s["na"] for s in samples), mul_rows=sum(s["nm"] for s in samples),
                circuit_types=len({s["ty"] for s in samples}),
                statements=len({s["statement"] for s in samples}))


def run_lean(tmp, sierra, windows, ends, cells):
    """Run the step and batch decisions in one address space."""
    projection, visits = tmp/"observed.txt", tmp/"visits.json"
    with projection.open("x") as out:
        print(*ends, file=out)
        for k, v in sorted(cells.items()):
            print(k, v, file=out)
    visits.write_bytes(corpus.canonical(windows))
    measured = totals(windows)
    result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--run",
                             "../tools/check_os_circuits.lean", sierra, projection, visits],
                            cwd=ROOT/"checker", text=True, stdout=subprocess.PIPE)
    if result.returncode:
        sys.stderr.write(result.stdout)
        result.check_returncode()
    line = ("Checked {evaluations} successful evaluations, {calls} call(s), {steps} steps, "
            "{add_rows} AddMod and {mul_rows} MulMod rows.").format(**measured)
    need(result.stdout.splitlines().count(line) == 1, "different Lean evaluator totals")
    return dict(measured, observed_cells=len(cells),
                visits_sha256=hashlib.sha256(visits.read_bytes()).hexdigest(),
                observations_sha256=hashlib.sha256(projection.read_bytes()).hexdigest())


def coverage(summary, full):
    """Report full CPU checks separately from the always-checked evaluator steps."""
    checked = summary["lean_steps"]
    need(type(checked) is int and checked == (summary["steps"] if full else 0), "partial Lean trace")
    result = dict(all_steps=summary["steps"], all_calls=summary["calls"], lean_steps=checked)
    if full:
        digest = summary.get("lean_frames_sha256")
        need(isinstance(digest, str) and len(digest) == 64 and
             all(c in "0123456789abcdef" for c in digest), "missing Lean frame comparison")
        result.update(lean_frames_sha256=digest)
    return result


def audit(args):
    with tempfile.TemporaryDirectory() as directory:
        tmp = Path(directory).resolve()
        archive = tmp/"run.zip"
        shutil.copyfile(args.pie, archive)
        with archive.open("rb") as f:
            sha = hashlib.file_digest(f, "sha256").hexdigest()
        compiled, sierra = rebuild(args, tmp)
        with zipfile.ZipFile(archive) as z:
            ends, cells = batch.extract(z)
            bases, sizes = batch.relocate(json.loads(z.read("metadata.json")))
        counts = batch.compare(ends, cells)
        observer = Visits(args.class_hash, json.loads(sierra.read_bytes()), compiled, bases, sizes, cells)
        options = argparse.Namespace(historical=False, runner=args.runner, eth=[], starknet=None,
                                     observe_class=observer, lean=args.lean)
        summary, _ = replay.audit(archive, options)
        need(summary["sha256"] == sha and observer.calls == summary["calls"], "different execution or calls")
        trace = coverage(summary, args.lean)
        for name, base in zip(batch.FAMILIES, ends[::2], strict=True):
            batch.bind_windows(summary, name, base, cells, counts[name])
        windows = schedule(args.class_hash, observer.visits, summary, ends)
        return dict(run_lean(tmp, sierra, windows, ends, cells), **trace, blocks=summary["blocks"],
                    sha256=sha, class_hash=args.class_hash,
                    trace_sha256=observer.trace_sha256,
                    casm_sha256=hashlib.sha256(corpus.canonical(compiled)).hexdigest(),
                    indices=[w["call"] for w in windows], contract_coverage="excluded",
                    deployment_correspondence="open")


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("pie", type=Path)
    parser.add_argument("--runner", type=Path, required=True)
    parser.add_argument("--oracle", type=Path, required=True)
    parser.add_argument("--sierra", type=Path, required=True, help="cached getClass directory")
    parser.add_argument("--class-hash", required=True, type=corpus.felt)
    parser.add_argument("--lean", action="store_true",
                        help="also check every CPU transition and dispatch frame in Lean")
    args = parser.parse_args()
    print(json.dumps(audit(args), sort_keys=True))


if __name__ == "__main__":
    main()
