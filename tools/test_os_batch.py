"""Offline controls for extraction. Lean checks the equations in check_os_batch.lean."""
import io
import json
from pathlib import Path
import sys
import unittest
import warnings
import zipfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_os_batch as batch  # noqa: E402


def pointer(segment, offset=0):
    return (1 << 255) + (segment << 47) + offset


class Attribution(unittest.TestCase):
    def setUp(self):
        self.windows = [dict(call=0, first=0, stop=1, status="returned", selected=True),
                        dict(call=2, first=1, stop=1, status="failed", selected=True),
                        dict(call=3, first=1, stop=3, status="failed", selected=True),
                        dict(call=4, first=4, stop=5, status="legacy", selected=False)]
        self.replay = dict(calls=5, slots=dict(add_mod=3), instances=dict(add_mod=4),
                           own=dict(add_mod=1), modular_windows=dict(add_mod=self.windows))

    def bound(self):
        cells = {400+7*i+6: n for i, n in enumerate([3, 2, 1, 1, 1])}
        return batch.bind_windows(self.replay, "add_mod", 400, cells, dict(rows=5, batches=3))

    def test_crossing_and_empty_windows(self):
        result = self.bound()
        self.assertEqual(result["advanced_by_exit"], {"returned": 1, "failed": 1})
        self.assertEqual(result["rows_without_port"], 1)
        self.assertEqual(result["rows_outside_calls"], 1)
        self.assertEqual(result["contract_coverage"], "excluded")
        self.assertEqual([w["required_after_stop"] for w in result["windows"]], [2, 0, 0, 0])
        self.assertEqual([w["continuation"] for w in result["windows"]], [False, False, True, False])
        self.assertEqual([w["starts"] for w in result["windows"]], [1, 0, 0, 1])

    def test_reject_reordered_overlapping_and_unbalanced(self):
        for change in [dict(call=2), dict(first=0), dict(stop=6), dict(stop=4), dict(first=True),
                       dict(selected=False), dict(status="missing")]:
            with self.subTest(change=change):
                old = self.windows[2]
                self.windows[2] = {**old, **change}
                with self.assertRaises(ValueError):
                    self.bound()
                self.windows[2] = old


class Modular(unittest.TestCase):
    def setUp(self):
        def seg(i, n=0):
            return {"index": i, "size": n}
        builtins = {k: seg(i, 7 if k in batch.FAMILIES else 0)
                    for i, k in enumerate(batch.MAIN_BUILTINS, 2)}
        self.meta = dict(program=dict(builtins=batch.MAIN_BUILTINS), program_segment=seg(0, 3),
                         execution_segment=seg(1, 9), builtin_segments=builtins,
                         ret_fp_segment=seg(13), ret_pc_segment=seg(14), extra_segments=[seg(15, 16), seg(16, 6)])
        self.resources = dict(builtin_instance_counter=dict(add_mod_builtin=1, mul_mod_builtin=1))
        self.rows = {
            11: [17, 0, 0, 0, pointer(15), pointer(16), 1],
            12: [17, 0, 0, 0, pointer(15), pointer(16, 3), 1],
            15: [14, 0, 0, 0, 9, 0, 0, 0, 6, 0, 0, 0, 7, 0, 0, 0],
            16: [0, 4, 8, 0, 4, 12],
        }

    def extract(self, duplicate=False, allow_empty=False, duplicate_member=None, trailing=False):
        buf = io.BytesIO()
        memory = bytearray()
        for segment, words in self.rows.items():
            for i, value in enumerate(words):
                if value is None:
                    continue
                a = batch.encoded(batch.Ptr(segment, i))
                memory.extend(batch.CELL.pack(a, value.to_bytes(32, "little")))
        if duplicate:
            memory.extend(memory[:40])
        if trailing:
            memory.append(0)
        with zipfile.ZipFile(buf, "w") as z:
            z.writestr("metadata.json", json.dumps(self.meta))
            z.writestr("execution_resources.json", json.dumps(self.resources))
            z.writestr("memory.bin", memory)
            if duplicate_member is not None:
                with warnings.catch_warnings():
                    warnings.filterwarnings("ignore", message="Duplicate name", category=UserWarning)
                    z.writestr(duplicate_member, b"")
        with zipfile.ZipFile(buf) as z:
            return batch.extract(z, allow_empty=allow_empty)

    def test_shared_values_different_offset_rows(self):
        bounds, mem = self.extract()
        self.assertEqual(bounds, [13, 20, 20, 27])
        self.assertEqual(len(mem), 36)
        self.assertEqual((mem[17], mem[18], mem[24], mem[25]), (27, 43, 27, 46))
        self.assertEqual((mem[35], mem[39]), (6, 7))

    def test_equations_and_batch_continuation(self):
        bounds, mem = self.extract()
        counts = batch.compare(bounds, mem)
        self.assertEqual(counts["add_mod"]["batches"], 1)
        self.assertEqual(counts["mul_mod"]["longest"], 1)
        for i, value in [(35, 7), (39, 6), (13, 2**96), (19, 2), (26, 2), (27, 2**96)]:
            with self.subTest(addr=i):
                with self.assertRaises(ValueError):
                    batch.compare(bounds, {**mem, i: value})

    def test_segment_identity(self):
        for segment, i, wrong in [(11, 4, 27), (11, 5, pointer(16, 4)), (12, 4, pointer(17)),
                                  (11, 5, pointer(16) | 2**72), (16, 2, 14), (16, 1, 2**64),
                                  (11, 0, pointer(15)), (15, 1, batch.PRIME)]:
            original = self.rows[segment][i]
            with self.subTest(segment=segment, index=i, value=wrong):
                self.rows[segment][i] = wrong
                with self.assertRaises(ValueError):
                    self.extract()
            self.rows[segment][i] = original

    def test_holes_and_duplicates(self):
        with self.assertRaisesRegex(ValueError, "duplicate"):
            self.extract(duplicate=True)
        for segment in self.rows:
            original = self.rows[segment][0]
            self.rows[segment][0] = None
            with self.assertRaisesRegex(ValueError, "missing"):
                self.extract()
            self.rows[segment][0] = original

    def test_empty_is_zero_evidence(self):
        for k in batch.FAMILIES:
            self.meta["builtin_segments"][k]["size"] = 0
            self.resources["builtin_instance_counter"][k+"_builtin"] = 0
        self.rows.clear()
        with self.assertRaisesRegex(ValueError, "no modular rows"):
            self.extract()
        counts = batch.compare(*self.extract(allow_empty=True))
        self.assertTrue(all(c["rows"] == c["batches"] == 0 for c in counts.values()))

    def test_header_extent(self):
        self.meta["builtin_segments"]["add_mod"]["size"] = 6
        with self.assertRaisesRegex(ValueError, "extent"):
            self.extract()
        self.meta["builtin_segments"]["add_mod"]["size"] = 7
        self.resources["builtin_instance_counter"]["mul_mod_builtin"] = 2
        with self.assertRaisesRegex(ValueError, "extent"):
            self.extract()

    def test_unique_members_and_whole_cells(self):
        for name in ("memory.bin", "metadata.json", "execution_resources.json"):
            with self.subTest(member=name), self.assertRaisesRegex(ValueError, "duplicate"):
                self.extract(duplicate_member=name)
        with self.assertRaisesRegex(ValueError, "partial PIE word"):
            self.extract(trailing=True)

    def test_strict_integer_metadata(self):
        self.meta["program_segment"]["index"] = False
        with self.assertRaisesRegex(ValueError, "segment"):
            self.extract()
        self.meta["program_segment"]["index"] = 0
        self.resources["builtin_instance_counter"]["add_mod_builtin"] = True
        with self.assertRaisesRegex(ValueError, "extent"):
            self.extract()

    def test_declared_headers_must_fit_actual_file(self):
        self.meta["builtin_segments"]["add_mod"]["size"] = 42
        self.resources["builtin_instance_counter"]["add_mod_builtin"] = 6
        with self.assertRaisesRegex(ValueError, "missing words"):
            self.extract()

    def test_huge_ranges_need_no_materialized_keys(self):
        base = batch.encoded(batch.Ptr(11, 0))
        end = base + 7*2**41
        other = batch.encoded(batch.Ptr(12, 0))
        keys = batch.HeaderRanges([range(base, end), range(other, other+7)])
        self.assertEqual(len(keys), 7*(2**41+1))
        for k in (base, end-1, other, other+6):
            self.assertIn(k, keys)
        for k in (base-1, end, other-1, other+7):
            self.assertNotIn(k, keys)


if __name__ == "__main__":
    unittest.main()
