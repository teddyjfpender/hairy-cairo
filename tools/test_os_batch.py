"""Offline controls for extraction. Lean checks the equations in check_os_batch.lean."""
import io
import json
from pathlib import Path
import sys
import unittest
import zipfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_os_batch as batch  # noqa: E402


def pointer(segment, offset=0):
    return (1 << 255) + (segment << 47) + offset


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

    def extract(self, duplicate=False, allow_empty=False):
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
        with zipfile.ZipFile(buf, "w") as z:
            z.writestr("metadata.json", json.dumps(self.meta))
            z.writestr("execution_resources.json", json.dumps(self.resources))
            z.writestr("memory.bin", memory)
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


if __name__ == "__main__":
    unittest.main()
