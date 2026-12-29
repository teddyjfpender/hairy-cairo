"""Offline controls on the historical outer-page mapping. No archive, Cairo or Keccak dependency."""
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_os_binding as binding  # noqa: E402


class OuterPage(unittest.TestCase):
    def setUp(self):
        pin = json.loads(binding.BINDING.read_text())
        self.tasks = [int(x, 16) for x in pin["task_metadata"]]
        self.aux = [int(x, 16) for x in pin["aux_input"]]
        self.config = int(pin["loader_config"], 16)
        self.program = list(range(1182))  # Distinguishable stand-ins for address-order tests.

    def page(self):
        return binding.main_page(self.program, self.config, self.tasks, self.aux)

    def test_compiled_loader_words(self):
        pin = json.loads(binding.BINDING.read_text())
        fragments = pin["loader_fragments"]
        for offset, data in fragments.items():
            start = int(offset)
            self.program[start:start+len(data)] = [int(x, 16) for x in data]
        binding.check_loader_fragments(pin, self.program)
        for offset, data in fragments.items():
            for i in range(int(offset), int(offset)+len(data)):
                with self.subTest(pc=i):
                    self.program[i] += 1
                    with self.assertRaisesRegex(ValueError, "loader word sequence"):
                        binding.check_loader_fragments(pin, self.program)
                    self.program[i] -= 1

    def test_public_memory_order(self):
        pairs = self.page()
        self.assertEqual((len(pairs), binding.MASK), (1218, 0x97))
        self.assertEqual(pairs[:1182], list(enumerate(self.program, 1)))
        self.assertEqual(pairs[1182:1184], [(1183, 1185), (1184, 0)])
        inputs = [3286802, 3286966, 3385270, 0, 3909558, 0, 0, 6530998, 0, 0, 0]
        outputs = [3286966, 3292156, 3531800, 0, 5000218, 0, 0, 6715888, 0, 0, 0]
        self.assertEqual(pairs[1184:1195], list(enumerate(inputs, 1185)))
        self.assertEqual(pairs[1195:1206], list(enumerate(outputs, 3286791)))
        self.assertEqual(pairs[1206:1208], [(3286802, self.config), (3286803, 5)])
        self.assertEqual(pairs[-2:], [(3286942, 24), (3286943, self.tasks[-4])])

    def test_pointer_checks(self):
        for index, value, issue in [(14, self.aux[13] - 1, "order"), (11, 2**64, "bounds"),
                                    (16, self.aux[16] - 1, "alignment"), (18, self.aux[17] + 6 * 2**20, "capacity"),
                                    (10, self.aux[10] - 1, "output stop")]:
            with self.subTest(index=index):
                old = self.aux[index]
                self.aux[index] = value
                with self.assertRaisesRegex(ValueError, issue):
                    self.page()
                self.aux[index] = old

    def test_non_output_stop_bound_is_additional(self):
        # Ordered and comfortably within layout 7's step budget. The stronger bound still matters.
        self.aux[13:15] = [2**64 - 1, 2**64]
        with self.assertRaisesRegex(ValueError, "64-bit"):
            self.page()

    def test_page_boundaries(self):
        for index in [5, 7, 21, 22, 24, 25, 36, 37]:
            with self.subTest(index=index):
                old = self.aux[index]
                self.aux[index] = 0
                with self.assertRaises(ValueError):
                    self.page()
                self.aux[index] = old

    def test_only_observed_tree_shape(self):
        for index in [0, 1, 3, 4, 5, 24, 25]:
            with self.subTest(index=index):
                self.tasks[index] += 1
                with self.assertRaises(ValueError):
                    self.page()
                self.tasks[index] -= 1

    def test_bad_abi_offsets_and_lengths(self):
        for start, length in [(0, 1), (33, 1), (64, 9), (128, 0)]:
            with self.assertRaises(ValueError):
                binding.array([start, 0, length], 0, 2)
        self.assertEqual(binding.array([64, 0, 1, 3], 0, 2), [3])
        with self.assertRaises(ValueError):
            binding.words("0x01")

    def test_metadata_exception_cannot_mask_instruction_changes(self):
        trailer = bytes.fromhex("a2646970667358221220") + bytes(32) + bytes.fromhex("64736f6c634300060c0033")
        obj = (b"\x7f" + bytes(32)) * 2 + trailer
        compiled = {"object": obj.hex(), "immutableReferences": {
            "1": [{"start": 1, "length": 32}, {"start": 34, "length": 32}]}}
        chain = bytearray(obj)
        chain[32] = chain[65] = 99
        chain[-43:-11] = b"c" * 32
        binding.compare_runtime(compiled, chain)
        for i in [0, 32, 33, 65, -44, -11, -2]:
            with self.subTest(i=i):
                changed = chain.copy()
                changed[i] ^= 1
                with self.assertRaises(ValueError):
                    binding.compare_runtime(compiled, changed)


if __name__ == "__main__":
    unittest.main()
