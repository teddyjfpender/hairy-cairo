"""Offline tests for typed packing plans and semantic schedules."""

import random
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import slh_bits as bits
import slh_layout as layout
from slh_experiment import fixture


def evaluate(x, mode):
    result = []
    pending = x[0] >> 192
    for i in range(3):
        result.append((x[0] >> (64 * i)) % 2**64)
    for j in range(1, 8):
        values = [pending, x[j] % 2**128, x[j] >> 128]
        for op, i, k in bits.plan(64 - 8 * j, mode):
            if op == "join":
                values[i : i + 2] = [values[i] + (values[i + 1] << k)]
            else:
                hi, lo = divmod(values[i], 1 << k)
                values[i : i + 1] = [lo, hi]
        result.extend(values[:4])
        pending = values[4] if len(values) > 4 else 0
    return result


class DecodeTests(unittest.TestCase):
    def test_graph(self):
        graph = bits.saturate((0, 8, 136, 256), (0, 64, 128, 192, 256))
        self.assertGreater(len(graph[0, 64]), 1)
        self.assertNotIn((0, 256), graph)
        self.assertNotEqual(bits.plan(56, "B"), bits.plan(56, "C"))

    def test_boundaries(self):
        rng = random.Random(42)
        for mode in ("B", "C"):
            bits.check_group(mode)
            cases = [[0] * 8, [2**248 - 1] * 8, [1 << 127, 1 << 128] * 4]
            cases.extend([rng.getrandbits(248) for _ in range(8)] for _ in range(128))
            for case in cases:
                packed = b"".join(x.to_bytes(31, "little") for x in case)
                words = evaluate(case, mode)
                self.assertEqual(packed, b"".join(x.to_bytes(8, "little") for x in words))

    def test_forged_steps(self):
        valid = bits.plan(56, "B")
        for bad in (valid[:-1], (("join", 0, 55),) + valid[1:], (("split", 0, 0),), (("join", -1, 120),)):
            with self.assertRaises(ValueError):
                bits.replay(56, bad)
        with self.assertRaises(ValueError):
            bits.replay(8, valid)

    def test_schedules(self):
        for n in (0, 1, 7, 8, 31, 32, 256):
            for w in (1, 3, 4, 8, 15, 31):
                chunks = layout.schedule(n, w)
                layout.check_schedule(n, chunks)
                self.assertEqual(chunks, [w] * (n // w) + [1] * (n % w))
        for invalid in ([15, 15], [31, 0], [32]):
            with self.assertRaises(ValueError):
                layout.check_schedule(31, invalid)

    def test_refusals(self):
        with self.assertRaises(ValueError):
            layout.reduction("checked_u32_sum", 4)
        with self.assertRaises(ValueError):
            layout.Decode(0, True).chunks()
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / layout.LANES).parent.mkdir(parents=True)
            (root / layout.LANES).write_text("unexpected source")
            with self.assertRaises(ValueError):
                layout.original(root)
            with self.assertRaises(ValueError):
                fixture(root / layout.LANES)


if __name__ == "__main__":
    unittest.main()
