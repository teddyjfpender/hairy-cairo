"""Offline checks. Add --reference in the snapshot environment to test cairo-lang."""
import hashlib
import io
from pathlib import Path
import sys
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch
import zipfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_os_records as records  # noqa: E402
import check_os_completion as completion  # noqa: E402


def bitwise(x, y):
    return x & y, x ^ y, x | y


class Records(unittest.TestCase):
    def setUp(self):
        self.segs = {name: SimpleNamespace(index=i, size=0)
                     for i, name in enumerate(records.MAIN_BUILTINS, 2)}
        self.segs["output"].size = 4
        self.segs["bitwise"].size = 5
        self.counts = {name+"_builtin": int(name == "bitwise") for name in records.TRACKED}
        self.words = [(2, 2, 14), (2, 3, 17), (6, 0, 5), (6, 1, 6), (6, 4, 7)]

    def extract(self, words, junk=b""):
        program = SimpleNamespace(prime=records.PRIME, builtins=records.MAIN_BUILTINS)
        meta = SimpleNamespace(program=program, builtin_segments=self.segs)
        stream = io.BytesIO()
        data = b"".join(records.CELL.pack((1 << 63) | (seg << 47) | off,
                                          value.to_bytes(32, "little"))
                        for seg, off, value in words)
        with zipfile.ZipFile(stream, "w") as z:
            z.writestr("memory.bin", data+junk)
        with zipfile.ZipFile(stream) as z:
            return records.extract(z, meta, self.counts)

    def test_sparse_real_addresses(self):
        first, last, slots = self.extract(list(reversed(self.words)))
        self.assertEqual((first, last), (15, 17))
        self.assertEqual(slots["bitwise"], [5, 6, None, None, 7])
        self.assertEqual(slots["range_check96"], [])
        self.assertEqual(records.compare("bitwise", slots["bitwise"], bitwise)["partial"], 1)

    def test_reference_rows(self):
        data = io.StringIO()
        records.compare("bitwise", [5, 6, None, None, 7], bitwise, rows_out=data)
        self.assertEqual(data.getvalue(), "6 0 4 3 7\n")

    def test_only_missing_outputs_are_proposed(self):
        out = io.BytesIO()
        row = records.compare("bitwise", [5, 6, None, None, 7], bitwise, proposals=out)
        base = 1 << 63 | 6 << 47
        self.assertEqual(list(records.CELL.iter_unpack(out.getvalue())),
                         [(base+2, (4).to_bytes(32, "little")), (base+3, (3).to_bytes(32, "little"))])
        self.assertEqual(hashlib.sha256(out.getvalue()).hexdigest(), row["candidate_fills_sha256"])
        with self.assertRaisesRegex(ValueError, "missing output"):
            records.compare("bitwise", [5, 6, None, None, 7], bitwise, True, proposals=out)
        records.compare("bitwise", [5, 6, 4, 3, 7], bitwise, proposals=out)
        self.assertEqual(len(out.getvalue()), 2 * records.CELL.size)

    def test_ephemeral_copy_and_full_trace_comparison(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            source, copy = root / "source.zip", root / "derived.zip"
            with zipfile.ZipFile(source, "w") as z:
                z.writestr("memory.bin", b"prior")
                z.writestr("metadata.json", b"header")
            initial = source.read_bytes()
            with self.assertRaisesRegex(ValueError, "incomplete"):
                completion.propose(source, copy, b"partial")
            proposal = b"x" * records.CELL.size
            completion.propose(source, copy, proposal)
            self.assertEqual(source.read_bytes(), initial)
            with zipfile.ZipFile(copy) as z:
                self.assertEqual(z.read("memory.bin"), b"prior" + proposal)
                self.assertEqual(z.read("metadata.json"), b"header")

            def changed(_, pie, dest, steps):
                dest.write_bytes((b"a" if pie == source else b"b") * 32 * steps)

            with patch.object(completion, "runner_trace", changed):
                with self.assertRaisesRegex(ValueError, "different execution"):
                    completion.traces(None, [source, copy], root, 1)

    def test_address_and_field(self):
        for bad in [(6, 4, 7), (6, 5, 0), (6, 2, records.PRIME), (6, 2, 1 << 255)]:
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                self.extract(self.words+[bad])
        with self.assertRaisesRegex(ValueError, "partial PIE"):
            self.extract(self.words, b"x")
        with self.assertRaisesRegex(ValueError, "height pair"):
            self.extract(self.words[1:])

    def test_extent_and_segment_identity(self):
        self.segs["bitwise"].index = 7
        with self.assertRaisesRegex(ValueError, "segment index"):
            self.extract(self.words)
        self.segs["bitwise"].index = 6
        self.counts["bitwise_builtin"] = 0
        with self.assertRaisesRegex(ValueError, "extent"):
            self.extract(self.words)
        self.segs["bitwise"].size = 0
        with self.assertRaisesRegex(ValueError, "empty builtin"):
            self.extract(self.words)

    def test_lanes_and_holes(self):
        cells = [5, 6, 4, 3, 7, 5, 6, None, 3, None, 5, 6, None, None, None]
        fills = b"".join(records.CELL.pack((1 << 63) | (6 << 47) | off,
                                          value.to_bytes(32, "little"))
                         for off, value in [(7, 4), (9, 7), (12, 4), (13, 3), (14, 7)])
        self.assertEqual(records.compare("bitwise", cells, bitwise),
                         dict(rows=3, complete=1, partial=1, inputs_only=1,
                              candidate_fills_sha256=hashlib.sha256(fills).hexdigest(),
                              checked_outputs=[1, 2, 1], missing_outputs=[2, 1, 2]))
        with self.assertRaisesRegex(ValueError, "reference returned non-felt"):
            records.compare("pedersen", [0, 0, None], lambda x, y: [records.PRIME])
        with self.assertRaisesRegex(ValueError, "missing output"):
            records.compare("bitwise", cells, bitwise, require_complete=True)
        cells[8] = 0
        with self.assertRaisesRegex(ValueError, "output mismatch at offset 8"):
            records.compare("bitwise", cells, bitwise)
        with self.assertRaisesRegex(ValueError, "partial record extent"):
            records.compare("bitwise", cells[:-1], bitwise)

    def test_every_input_and_output(self):
        for name in records.TRACKED:
            k = records.INPUTS[name]
            width = records.WIDTH[name]
            row = list(range(width))

            def check(*args):
                self.assertEqual(args, tuple(row[:k]))
                return row[k:]

            self.assertEqual(records.compare(name, row, check)["complete"], 1)
            for i in range(width):
                changed = row.copy()
                changed[i] = None if i < k else width
                reason = "missing input" if i < k else "output mismatch"
                with self.subTest(name=name, lane=i), self.assertRaisesRegex(ValueError, reason):
                    records.compare(name, changed, check)
        with self.assertRaisesRegex(ValueError, "wrong output count"):
            records.compare("poseidon", [0]*6, lambda *args: [0])


if "--reference" in sys.argv:
    sys.argv.remove("--reference")

    # First complete records, each at offset 0 in 15627902-15627907.zip.
    EXAMPLES = {
        "pedersen": [
            0x14897cd5c31e24200a2c868e7b25f8a4fa7628a045bbe67f411fafd8281c536, 0,
            0x421ea0d841ff4073a21931030a806c3524951acba67cf4d5f0785bc316fe0e7,
        ],
        "poseidon": [
            0x535441524b4e45545f53544154455f5630,
            0x2b337c10f0deb479e5482e6c80cf14d390f92f7f59b9081732b73eef1c8709e, 0,
            0x4ad3062efdca937586bf33005468d4d610e3b660869211ff5d46d02f3d01552,
            0x18d140f9a753efdaed706e2018352f604450b8444f63d58e86e240f9a41431e,
            0x5480ee9d1b24883a2120cee27ffb4e7d446d346d448e7e36896d66dc74f7776,
        ],
        "ec_op": [
            0xc83c680cd517744f46c3a8b791b146e6b0a3e2afff6287d8fde49a564c644d,
            0x33c2f563835a9395bc81e6ba7ca01e4cfd924ebf832b392136b280a2b305ee8,
            0x6a16e6e707714e19c4d231a94db7a6aaf5002b41019b8394de3740389cdd705,
            0x2b449de89d9c9f07bf49adb4c4a2df8b89171ee87f9159f2b6b56bd697db581,
            0x593de1017e2815f05ae7f558fb686e4cad0c6c23a457401be8bd434993e5f0b,
            0x54d3afdbe1b61e3dd521ddd2ee0d23a9f8ec77a67f549add90ea3617e8de66,
            0x2b5a2f5b5a3957b7e3a80fc0785564ccf3f21b94b8d5aa53d2f2510ec299f12,
        ],
    }

    class Reference(unittest.TestCase):
        @classmethod
        def setUpClass(cls):
            cls.refs = records.references()

        def test_vectors(self):
            for name, cells in {**EXAMPLES, "bitwise": [5, 6, 4, 3, 7]}.items():
                self.assertEqual(records.compare(name, cells, self.refs[name])["complete"], 1)
                for lane in range(records.INPUTS[name], len(cells)):
                    changed = cells.copy()
                    changed[lane] ^= 1
                    with self.subTest(name=name, lane=lane), self.assertRaisesRegex(
                            ValueError, "output mismatch"):
                        records.compare(name, changed, self.refs[name])

        def test_domains(self):
            for name, bits in [("range_check", 128), ("range_check96", 96)]:
                records.compare(name, [0, 2**bits-1], self.refs[name])
                with self.assertRaisesRegex(ValueError, "invalid input"):
                    records.compare(name, [2**bits], self.refs[name])
            with self.assertRaisesRegex(ValueError, "invalid input"):
                records.compare("bitwise", [2**251, 0, None, None, None], self.refs["bitwise"])
            p = EXAMPLES["ec_op"][:2]
            for bad in [[0, 0, *p], [*p, 0, 0], [*p, *p]]:
                with self.assertRaisesRegex(ValueError, "invalid input"):
                    records.compare("ec_op", bad+[0, None, None], self.refs["ec_op"])


if __name__ == "__main__":
    unittest.main()
