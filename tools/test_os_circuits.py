"""Offline controls for the direct-buffer evaluator's trace projection."""
import copy
from pathlib import Path
import sys
from types import SimpleNamespace
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_os_circuits as reader  # noqa: E402


def deref(offset, register="AP"):
    return {"Deref": dict(register=register, offset=offset)}


class Sites(unittest.TestCase):
    def setUp(self):
        op = dict(generic_id="eval_circuit", generic_args=[{"Type": dict(id=6)}])
        invoke = {"Invocation": dict(libfunc_id=dict(id=2))}
        self.sierra = dict(libfunc_declarations=[dict(id=dict(id=2), long_id=op)],
                           statements=[invoke, {"Return": []}, invoke])
        self.hints = [[102, [{"EvalCircuit": {}}]], [219, [{"EvalCircuit": {}}]]]

    def test_matching_statement_indices(self):
        self.assertEqual(reader.sites(self.sierra, dict(hints=self.hints)),
                         {102: (0, 6, {}), 219: (2, 6, {})})

    def test_reject_malformed_sites(self):
        for hints in [[], self.hints[:1], self.hints[::-1], self.hints[:1]*2, self.hints*2]:
            with self.subTest(hints=hints), self.assertRaises(ValueError):
                reader.sites(self.sierra, dict(hints=hints))
        self.sierra["libfunc_declarations"] *= 2
        with self.assertRaises(ValueError):
            reader.sites(self.sierra, dict(hints=self.hints))

    def test_reference_register_and_offset(self):
        self.assertEqual(reader.reference(deref(-8)), [False, -7])
        self.assertEqual(reader.reference(deref(5, "FP")), [True, 5])
        for ref in [deref(0, "PC"), deref(32768), deref(-32769), deref(True),
                    {"DoubleDeref": [deref(-8), 0]}]:
            with self.subTest(ref=ref), self.assertRaises(ValueError):
                reader.reference(ref)

    def test_operands_and_distinct_failure_exit(self):
        hint = dict(n_add_mods=deref(-6), n_mul_mods=deref(6, "FP"),
                    add_mod_builtin=deref(-12), mul_mod_builtin=deref(-11))
        code = [32768] * 40
        code[19-7], code[19+5] = 32768-6, 3
        refs, jump = reader.operands(code, 19, hint)
        self.assertEqual((len(refs), jump), (13, 26))
        self.assertEqual(refs[:2], [[False, -11], [False, -10]])
        self.assertEqual((refs[3], refs[5]), ([False, -5], [True, 6]))
        for step in [2, 0, -1, 17]:
            with self.subTest(step=step), self.assertRaises(ValueError):
                reader.operands([*code[:24], step, *code[25:]], 19, hint)
        hint["n_add_mods"] = deref(-5)
        with self.assertRaises(ValueError):
            reader.operands(code, 19, hint)


class Projection(unittest.TestCase):
    def test_full_trace_requires_every_step_and_frame_comparison(self):
        summary = dict(steps=102, calls=4, lean_steps=0)
        self.assertEqual(reader.coverage(summary, False), dict(all_steps=102, all_calls=4, lean_steps=0))
        for change in [dict(), dict(lean_steps=101), dict(lean_steps=102),
                       dict(lean_steps=102, lean_frames_sha256="z"*64)]:
            with self.subTest(change=change), self.assertRaises(ValueError):
                reader.coverage(dict(summary, **change), True)
        summary.update(lean_steps=102, lean_frames_sha256="f"*64)
        self.assertEqual(reader.coverage(summary, True)["lean_frames_sha256"], "f"*64)
        with self.assertRaises(ValueError):
            reader.coverage(summary, False)

    def test_every_state_register(self):
        pcs = [21, *range(23, 42), 43, 44, 46]
        aps = [100] + [101]*18 + [102, 103, 104, 104]
        rows = [[pc, ap, 80] for pc, ap in zip(pcs, aps, strict=True)]
        reader.check_path(rows, 40)
        for j in range(len(rows)):
            for k in range(3):
                bad = copy.deepcopy(rows)
                bad[j][k] += 1
                with self.subTest(state=j, register=k), self.assertRaises(ValueError):
                    reader.check_path(bad, 40)
        with self.assertRaises(ValueError):
            reader.check_path(rows[:-1], 40)

    def test_same_segment_same_observations(self):
        v = reader.Visits.__new__(reader.Visits)
        v.bases, v.sizes, v.cells = [1, 11], [10, 8], {}
        cell, target = reader.Ptr(1, 2), reader.Ptr(0, 10)
        self.assertEqual(v.observe({cell: target}, cell), target)
        self.assertEqual(v.cells, {13: 11})
        for changed in [7, reader.batch.PRIME, -1, reader.Ptr(-1, 2), reader.Ptr(0, 11)]:
            with self.subTest(changed=changed), self.assertRaises(ValueError):
                v.observe({cell: changed}, cell)
        with self.assertRaises(ValueError):
            v.observe({target: 11}, target)

    def test_every_projected_cell_agrees_with_execution(self):
        v = reader.Visits.__new__(reader.Visits)
        v.bases, v.sizes = [1, 4, 4, 4], [3, 0, 0, 2]
        v.cells = {1: 7, 4: 9, 5: 3}
        memory = {reader.Ptr(0, 0): 7, reader.Ptr(3, 0): 9, reader.Ptr(3, 1): reader.Ptr(0, 2)}
        v.check_projection(memory)
        for p in memory:
            with self.subTest(cell=p), self.assertRaises(ValueError):
                v.check_projection({**memory, p: 13})
        for addr in (0, 6):
            with self.subTest(address=addr), self.assertRaises(ValueError):
                v.cells[addr] = 1
                v.check_projection(memory)
            del v.cells[addr]


class Sample(unittest.TestCase):
    """An isolated frame for checking original pointer tags before relocation."""

    def setUp(self):
        p = reader.Ptr
        self.visit = v = reader.Visits.__new__(reader.Visits)
        v.bases = [1 + j*1000 for j in range(14)]
        v.sizes = [1000]*14
        hint = dict(n_add_mods=deref(-6), n_mul_mods=deref(-4),
                    add_mod_builtin=deref(-56), mul_mod_builtin=deref(-55))
        v.sites = {19: (3, 8, hint)}
        v.code = [32768] * 40
        for j, off in [(-19, -33), (-17, -2), (-16, -3), (-8, -7), (-7, -6),
                       (-6, -166), (-5, -165), (-4, -164), (-3, -163), (-1, -5)]:
            v.code[19+j] += off
        v.code[1], v.code[24] = 8, 3
        self.entry, self.ap, self.fp = p(13, 100), p(1, 300), p(1, 230)
        self.add, self.mul, self.vs = p(11, 0), p(12, 0), p(10, 0)
        ao, mo = self.entry+26, self.entry+29
        modulus = [17, 0, 0, 0]
        self.mem = {self.entry+j: w for j, w in enumerate(v.code)}
        self.mem[self.fp-1] = self.entry+39
        offsets = [-55, -54, -6, -5, -4, -3, -33, -165, -164, -163, -162, -2, -1]
        values = [self.add, self.mul, ao, 1, mo, 1, self.vs+8, *modulus, 0, 1]
        for off, value in zip(offsets, values, strict=True):
            self.mem[self.ap+off] = value
        for base, data in [(self.ap, [self.vs, 1, 7, 0]), (self.vs, [1, 0, 0, 0]),
                           (self.add, [*modulus, self.vs, ao, 1]), (self.mul, [*modulus, self.vs, mo, 1])]:
            self.mem.update({base+j: w for j, w in enumerate(data)})
        pcs = [0, *range(2, 21), 22, 23, 25]
        aps = [300] + [301]*18 + [302, 303, 304, 304]
        self.trace = b"".join(reader.replay.REGS.pack(13, pc+100, ap, 230)
                              for pc, ap in zip(pcs, aps, strict=True))

    def sample(self, memory):
        self.visit.cells = {}
        return self.visit.sample(self.trace, memory, SimpleNamespace(index=0),
                                 SimpleNamespace(index=23), self.entry, 18, 19)

    def test_records_real_addresses(self):
        got = self.sample(self.mem)
        self.assertEqual((got["statement"], got["ty"], got["step"], got["jump"]), (3, 8, 0, 26))
        self.assertEqual((got["add"], got["mul"], got["na"], got["nm"]), (0, 0, 1, 1))
        self.assertIn(self.visit.relocate(self.fp-1), self.visit.cells)

    def test_reject_mistagged_changed_or_missing_operands(self):
        for cell, bad in [(self.ap-55, self.mul), (self.ap-54, self.add),
                          (self.ap-55, self.visit.relocate(self.add)), (self.ap-5, 0),
                          (self.ap-4, self.entry+30), (self.ap-33, self.vs+4),
                          (self.vs, reader.Ptr(0, 0)), (self.vs+1, 1), (self.ap-165, 2**96),
                          (self.add+6, 0), (self.mul+4, self.vs+1), (self.mul, 23),
                          (self.entry+1, 10), (self.ap+2, 14), (self.ap+3, 1)]:
            with self.subTest(cell=cell), self.assertRaises(ValueError):
                self.sample({**self.mem, cell: bad})
        del self.mem[self.fp-1]
        with self.assertRaises(KeyError):
            self.sample(self.mem)


class Slices(unittest.TestCase):
    def setUp(self):
        self.ends = [700, 742, 800, 856]
        self.samples = [dict(step=11, statement=13, ty=4, add=7, mul=14, na=2, nm=3),
                        dict(step=55, statement=13, ty=4, add=21, mul=35, na=1, nm=1)]
        self.visits = {3: self.samples}
        common = dict(call=3, class_hash="0x2", selector=300, kind="external",
                      entry=17, status="returned", selected=True)
        self.a, self.m = dict(common, first=1, stop=4), dict(common, first=2, stop=6)
        self.windows = dict(add_mod=[self.a], mul_mod=[self.m])

    def schedule(self):
        return reader.schedule("0x2", self.visits, dict(modular_windows=self.windows), self.ends)

    def test_exact_advances_and_totals(self):
        result = self.schedule()
        self.assertEqual(result, [dict(call=3, samples=self.samples, add=[707, 728], mul=[814, 842])])
        self.assertEqual(reader.totals(result), dict(calls=1, evaluations=2, steps=44,
                         add_rows=3, mul_rows=4, circuit_types=1, statements=1))

    def test_reject_gap_duplicate_and_crossing(self):
        for change in [dict(step=32), dict(add=14), dict(mul=42), dict(na=2),
                       dict(nm=0), dict(nm=True), dict(nm=-1)]:
            with self.subTest(change=change), self.assertRaises(ValueError):
                self.visits[3] = [self.samples[0], dict(self.samples[1], **change)]
                self.schedule()

    def test_refuse_mismatched_calls(self):
        for change in [dict(first=1), dict(stop=7), dict(stop=9), dict(selected=False),
                       dict(call=4), dict(class_hash="0x3"), dict(selector=2), dict(kind="handler"),
                       dict(entry=16), dict(status="failed")]:
            with self.subTest(change=change), self.assertRaises(ValueError):
                self.windows["mul_mod"] = [dict(self.m, **change)]
                self.schedule()
        self.windows["mul_mod"] = [self.m, self.m]
        with self.assertRaises(ValueError):
            self.schedule()

    def test_reject_reuse_across_calls(self):
        self.windows["add_mod"].append(dict(self.a, call=5))
        self.windows["mul_mod"].append(dict(self.m, call=5))
        self.visits[5] = [dict(s, step=s["step"]+200) for s in self.samples]
        with self.assertRaises(ValueError):
            self.schedule()


if __name__ == "__main__":
    unittest.main()
