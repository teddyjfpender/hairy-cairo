"""Offline checks of the replay rules. No PIE, RPC, Rust or Cairo installation needed."""
from pathlib import Path
import sys
import zipfile
from types import SimpleNamespace
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_os_replay as r  # noqa: E402


class Replay(unittest.TestCase):
    def test_segment_index_preserves_sparse_holes_and_stored_values(self):
        def seg(i, n):
            return SimpleNamespace(index=i, size=n)

        def cell(i, off, value):
            return (2**63 + (i << 47) + off).to_bytes(8, "little") + value.to_bytes(32, "little")

        meta = SimpleNamespace(program_segment=seg(0, 3), execution_segment=seg(1, 1),
                               builtin_segments={}, extra_segments=[seg(15, 2**46)])
        first = cell(0, 1, 23)
        last = cell(15, 2**46 - 1, 2**255 + (15 << 47) + 2**46)
        raw = first + cell(1, 0, 0) + last
        mem = r.Cells(raw, meta)
        self.assertEqual(mem[0, 1], 23)
        self.assertEqual(mem[1, 0], 0)
        self.assertEqual(mem[15, 2**46 - 1], r.Ptr(15, 2**46))
        for at in ((0, 0), (1, -1), (15, 2**46), (15, 7), (2, 0)):
            with self.subTest(at=at), self.assertRaises(ValueError):
                _ = mem[at]
        for bad in (b"", raw[1:], raw + first, raw + last, cell(0, 3, 0), cell(2, 0, 0), bytes(40)):
            with self.assertRaises(ValueError):
                r.Cells(bad, meta)
        for invalid in (seg(0, 3), seg(5, -1), seg(15, 2**47), seg(True, 0), seg(15, False)):
            meta.extra_segments = [invalid]
            with self.assertRaises(ValueError):
                r.Cells(first, meta)

    def test_shared_memory_member_is_unique_and_complete(self):
        with tempfile.TemporaryDirectory() as tmp:
            base = Path(tmp)
            for i, records in enumerate(([], [b""], [b"x"], [bytes(40), bytes(40)], [bytes(40)])):
                target = base / str(i)
                with zipfile.ZipFile(base / "pie.zip", "w", zipfile.ZIP_DEFLATED) as z:
                    for j, data in enumerate(records):
                        if j:
                            with self.assertWarns(UserWarning):
                                z.writestr("memory.bin", data)
                        else:
                            z.writestr("memory.bin", data)
                with zipfile.ZipFile(base / "pie.zip") as z:
                    if records == [bytes(40)]:
                        r.memory_image(z, target)
                        self.assertEqual(target.read_bytes(), bytes(40))
                    else:
                        with self.assertRaises(ValueError):
                            r.memory_image(z, target)

    def test_proposed_outputs_cannot_replace_sparse_trace(self):
        sparse = "Lean checked 27 transitions in sparse PIE memory."
        complete = "Lean checked 27 transitions in completed builtin memory."
        guard = "Lean checked an output-only extension of the original PIE."
        evidence = ["Proposed 7 missing builtin outputs.", guard,
                    "Lean checked complete numeric records and original range cells.",
                    "Lean checked all seven segment kinds on the proposed completion.",
                    "Lean rechecked the chain rules with zero for remaining holes.", sparse, complete]
        r.confirm_memory(evidence, 27, 7)
        r.confirm_memory([sparse], 27, None)
        for skip in range(len(evidence)):
            with self.subTest(skip=skip), self.assertRaises(ValueError):
                r.confirm_memory(evidence[:skip] + evidence[skip+1:], 27, 7)
        for lines, steps, missing in ((evidence, 28, 7), (evidence, 27, 6), (evidence, 27, None),
                                      ([sparse, guard], 27, None), (evidence + [guard], 27, 7),
                                      (evidence + [sparse], 27, 7)):
            with self.assertRaises(ValueError):
                r.confirm_memory(lines, steps, missing)

    def test_dispatch_coverage_is_profile_specific(self):
        line = "Lean checked December setup, exit and 2 compiled dispatches."
        r.confirm_dispatch(["log", line], 16090, 2)
        r.confirm_dispatch([], 16077, 2)
        total = "Lean rechecked compiled dispatches on the same total memory."
        r.confirm_dispatch([line, total], 16090, 2, completed=True)
        for lines, main, completed in (([line], 16090, True), ([line, total, total], 16090, True),
                                       ([total], 16077, True), ([line, total], 16090, False)):
            with self.assertRaisesRegex(ValueError, "completed dispatch"):
                r.confirm_dispatch(lines, main, 2, completed)
        for lines, main, count in (([], 16090, 2), ([line], 16090, 1),
                                   ([line, line], 16090, 2), ([line], 16077, 2),
                                   ([line], 16091, 2), ([], 16090, 0),
                                   ([line.replace("compiled", "Cairo 1")], 16090, 2)):
            with self.subTest(main=main, lines=lines, count=count), self.assertRaises(ValueError):
                r.confirm_dispatch(lines, main, count)

    def test_deployment_is_a_linked_call(self):
        for main in (16077, 16090):
            for pc, path in r.deploy_sites(main).items():
                program = SimpleNamespace(main=main, prime=2**251+17*2**192+1,
                                          data={pc: 0x1104800180018000})
                program.data[pc+1] = (9010-pc) % program.prime
                call = r.Step(1, r.Ptr(0, pc), r.Ptr(1, 10), r.Ptr(1, 6))
                target = r.Step(2, r.Ptr(0, 9010), call.ap+2, call.ap+2)
                rows = {k: [] for k in r.deploy_sites(main)}
                rows.update({pc: [call], 9010: [target]})
                memory = {call.ap: call.fp, call.ap+1: call.pc+2}
                self.assertEqual(r.deploy_paths(program, rows, memory), {path: 1})
                for bad in ([], [target._replace(index=3)], [target._replace(fp=call.fp)]):
                    with self.assertRaises(ValueError):
                        r.deploy_paths(program, rows | {9010: bad}, memory)
                with self.assertRaisesRegex(ValueError, "return linkage"):
                    r.deploy_paths(program, rows, memory | {call.ap+1: call.pc+1})
                program.data[pc+1] -= 1
                with self.assertRaisesRegex(ValueError, "instruction"):
                    r.deploy_paths(program, rows, memory)

    def test_runner_output_has_exact_extent(self):
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            raw = r.REGS.pack(0, 20, 12, 11)
            for steps, data in [(1, raw), (2, raw), (1, raw+b"x"), (0, b""), (True, raw)]:
                target = root / "trace.bin"
                with self.subTest(steps=steps, size=len(data)), patch.object(
                        r.subprocess, "run", side_effect=lambda *a, **kw: kw["stdout"].write(data)):
                    if type(steps) is int and steps == 1 and data == raw:
                        r.runner_trace(root/"runner", root/"input", target, steps)
                        self.assertEqual(target.read_bytes(), raw)
                        with self.assertRaises(FileExistsError):
                            r.runner_trace(root/"runner", root/"input", target, steps)
                    else:
                        with self.assertRaisesRegex(ValueError, "runner trace extent"):
                            r.runner_trace(root/"runner", root/"input", target, steps)
                target.unlink()

    def test_cross_reader_exact_rows(self):
        # Segmented observations and the independently relocated Lean values.
        p = r.Ptr
        site = r.Step(11, p(0, 22), p(1, 1), p(1, 2))
        start = r.Step(12, p(2, 20), p(1, 3), p(1, 3))
        end = r.Step(16, p(0, 23), p(1, 8), p(1, 2))
        update = r.Step(22, p(0, 20), p(1, 29), p(1, 30))
        mem = {p(1, 24): p(1, 40), p(1, 30): p(1, 50), p(1, 22): p(2, 0)}
        rows = []
        for i in range(10):
            fp = p(1, 70 + 7*i)
            rows.append(r.Step(30+i, p(0, 4), fp, fp))
            mem[fp-5], mem[fp-4], mem[fp-6], mem[p(2, i)] = p(2, i), p(2, i+1), p(2, i), 1
        frame = (site, start, end, update, None, rows)
        args = [frame], mem, [1, 51, 201], [50, 150, 22]
        numbers = [12, 4, 221, 54, 54, 24, 59, 53, 91, 101, 201]
        for i in range(10):
            numbers.extend([201+i, 202+i, 1])

        def line(values):
            return "OS_FRAME " + " ".join(map(str, values))

        self.assertEqual(len(r.check_frames([line(numbers)], *args)), 64)
        for i in range(len(numbers)):
            changed = numbers.copy()
            changed[i] += 1
            with self.assertRaisesRegex(ValueError, "Lean frame 0"):
                r.check_frames([line(changed)], *args)
        with self.assertRaisesRegex(ValueError, "count"):
            r.check_frames([], *args)
        mem[update.fp] = p(2, 23)
        with self.assertRaisesRegex(ValueError, "invalid frame pointer"):
            r.check_frames([line(numbers)], *args)


    def test_profiles_do_not_mix(self):
        key = next(iter(r.FIXTURES))
        case = r.FIXTURES[key]
        r.provenance(key, True, r.HISTORICAL, *case)
        with self.assertRaisesRegex(ValueError, "December 28"):
            r.provenance(key, False, r.HISTORICAL, *case)
        with self.assertRaisesRegex(ValueError, "unknown historical"):
            r.provenance("0" * 64, True, r.HISTORICAL, *case)
        with self.assertRaisesRegex(ValueError, "wrong historical"):
            r.provenance(key, True, r.HISTORICAL - 1, *case)

    def test_only_the_expected_relative_calls_can_move(self):
        from check_os_snapshot import fragments
        program = SimpleNamespace(main=16077, prime=2**251 + 17*2**192 + 1, data=[0]*16363)
        for name, pc, words in fragments():
            begin = pc - 13 if name == "main_exit" else pc
            program.data[begin:begin+len(words)] = words
        with self.assertRaisesRegex(ValueError, "main_exit"):
            r.compare_sites(program, True)
        for offset in (16138, 16142):
            program.data[offset] += 13
        r.compare_sites(program, True)
        program.data[1384] += 1
        with self.assertRaisesRegex(ValueError, "validate_builtins"):
            r.compare_sites(program, True)

    def test_closing_sources(self):
        end = r.Step(400, r.Ptr(0, 16169), r.Ptr(1, 321), r.Ptr(1, 13))
        cells = dict(pedersen=22, range_check=21, bitwise=24, ec_op=298, poseidon=299,
                     range_check96=26, add_mod=27, mul_mod=28)
        stops = {name: r.Ptr(i, 10) for i, name in enumerate(cells, 2)}
        memory = {r.Ptr(1, cells[name]): stop for name, stop in stops.items()}
        r.returned_slots(memory, end, stops)
        for slot, stop in memory.items():
            with self.assertRaisesRegex(ValueError, "O1"):
                r.returned_slots({**memory, slot: stop+1}, end, stops)

    def test_outer_boundaries(self):
        seg = SimpleNamespace(index=4, size=14)
        r.boundary(r.Ptr(4, 0), r.Ptr(4, 14), seg)
        with self.assertRaisesRegex(ValueError, "O1"):
            r.boundary(r.Ptr(4, 0), r.Ptr(3, 14), seg)

    def test_selector_and_slots(self):
        # Both Cairo conventions, including legacy fallback. Entry point 0 has
        # selector 123 (or the fallback 0), offset 4 and a single Pedersen slot.
        for legacy in (False, True):
            call = r.Step(0, r.Ptr(0, 8906 if legacy else 6918), r.Ptr(1, 100), r.Ptr(1, 20))
            start = r.Step(1, r.Ptr(5, 4), r.Ptr(1, 102), r.Ptr(1, 102))
            end = r.Step(2, call.pc + 1, r.Ptr(1, 150), call.fp)
            update = r.Step(3, r.Ptr(0, 1501), r.Ptr(1, 170), r.Ptr(1, 170))
            ctx, cls, table, names = (r.Ptr(i, 0) for i in (10, 11, 12, 13))
            spec = cls + 7 if legacy else table + 2
            code = cls + (10 if legacy else 7)
            back = end.ap + (-3 if legacy else -6)
            arg = r.Ptr(14, 1) if legacy else start.fp - 7
            m = {call.fp - 3: ctx, ctx: 0, ctx + 4: ctx + 5, ctx + 9: 123,
                 call.fp + (0 if legacy else 1): cls, cls+1: 1, cls+2: table,
                 table: 0 if legacy else 123, table+1: 4, code: 10, code+1: r.Ptr(5, 0),
                 spec: 1, spec+1: names, names: int.from_bytes(b'pedersen', 'big'),
                 update.fp - 5: 1, update.fp - 4: names, update.fp - 3: back,
                 call.fp + 2: table, ctx+1: 1234, end.ap - 3: 0, arg: r.Ptr(3, 0)}
            m[back] = r.Ptr(3, 3)
            m[call.fp + (2 if legacy else 4)] = start.pc
            if legacy:
                m[start.fp - 6] = 123
                m[start.fp - 5] = r.Ptr(14, 0)
            self.assertEqual(r.slots(m, call, start, end, update)[0], {"pedersen": (r.Ptr(3, 0), r.Ptr(3, 3))})
            if not legacy:
                m[end.ap - 3] = 1  # A panic uses the same locations.
                self.assertEqual(r.slots(m, call, start, end, update)[0]['pedersen'][1], r.Ptr(3, 3))
            m[table+1] = 5
            with self.assertRaisesRegex(ValueError, "O2: entry offset"):
                r.slots(m, call, start, end, update)

    def test_every_advance_including_omitted_and_zero(self):
        p, cell, split = r.Ptr(3, 50), r.Ptr(4, 7), r.Ptr(4, 8)
        r.record("pedersen", p, p, 3, 0, None, cell, cell, split)
        r.record("pedersen", p, p+6, 3, 2, None, cell, cell, split)
        with self.assertRaisesRegex(ValueError, "O2"):
            r.record("pedersen", p, p+6, 3, 2, (p, p+3), cell, cell, split)
        for after, width, count in [(p+2, 2, 1), (p+2, 3, 1), (p - 3, 3, -1), (p + 3*2**128, 3, 2**128)]:
            with self.assertRaisesRegex(ValueError, "O3"):
                r.record("pedersen", p, after, width, count, None, cell, cell, split)
        with self.assertRaisesRegex(ValueError, "O5"):
            r.record("pedersen", p, p+6, 3, 2, None, split, split, split)

    def test_ordered_reservations(self):
        base = r.Ptr(4, 0)
        split = base+31
        cursor = r.reservation(base+1, base+1, split)
        self.assertEqual(r.reservation(cursor, base+21, split), split)
        for start in [base, base+1, base+10, base+22, r.Ptr(2, 11)]:
            with self.assertRaisesRegex(ValueError, "O5"):
                r.reservation(cursor, start, split)

    def test_gap_bounds(self):
        p = r.Ptr(3, 25)
        self.assertEqual(r.gap('range_check', p, p), 0)
        self.assertEqual(r.gap('poseidon', p, p+12), 2)
        for name, diff in [('range_check', 1), ('poseidon', 5), ('poseidon', -6), ('poseidon', 6*2**64)]:
            with self.assertRaisesRegex(ValueError, "O4"):
                r.gap(name, p, p+diff)

    def test_length_is_independent_of_split(self):
        b = r.Ptr(4, 1)
        r.closing(b, b+6, b+10, 4)
        for split, end, length, rule in [(6, 10, 3, 'O6'), (0, 0, 0, 'O6'), (-1, 10, 11, 'O5'),
                                         (1, 2**64, 2**64-1, 'O1')]:
            with self.assertRaisesRegex(ValueError, rule):
                r.closing(b, b+split, b+end, length)

    def test_missing_returns_and_unrecognized_transfers(self):
        def trace(*pcs):
            return b''.join(r.REGS.pack(s, pc, 100, 100) for s, pc in pcs)
        with self.assertRaisesRegex(ValueError, "unknown OS transfer"):
            r.sites(trace((0, 16090), (0, 6940), (15, 10)), 16090, 3)
        with self.assertRaisesRegex(ValueError, "unexpected return"):
            r.sites(trace((0, 16090), (0, 6918), (15, 10), (0, 6920)), 16090, 4)


if __name__ == "__main__":
    unittest.main()
