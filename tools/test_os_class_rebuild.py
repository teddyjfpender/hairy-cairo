"""The class rebuild gates compare each part of the entry definition independently."""
import copy
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import os_class_rebuild as rebuild  # noqa: E402


class Rebuild(unittest.TestCase):
    def test_compiler_table(self):
        candidate = dict(bytecode=["0x1", "0x2"], bytecode_segment_lengths=[1, 1],
                         entry_points_by_type=dict(EXTERNAL=[dict(selector="0x11", offset=0,
                                                                  builtins=["pedersen", "poseidon"])],
                                                   CONSTRUCTOR=[], L1_HANDLER=[]))
        expected = rebuild.corpus.class_table(candidate)
        self.assertEqual(rebuild.compare(expected, candidate), dict(words=2, entries=1, segment_heads=2))
        with self.assertRaisesRegex(ValueError, "bytecode"):
            rebuild.compare(expected, dict(candidate, bytecode=["0x1", "0x3"]))
        for lengths in (None, [0], [2]):
            with self.assertRaisesRegex(ValueError, "segmentation"):
                rebuild.compare(expected, dict(candidate, bytecode_segment_lengths=lengths))
        for key, val in (("offset", 1), ("selector", "0x10"), ("builtins", ["poseidon", "pedersen"])):
            changed = copy.deepcopy(candidate)
            changed["entry_points_by_type"]["EXTERNAL"][0][key] = val
            with self.assertRaisesRegex(ValueError, "selector, offset or builtin order"):
                rebuild.compare(expected, changed)
        with self.assertRaisesRegex(ValueError, "legacy"):
            rebuild.compare((True, *expected[1:]), candidate)
        rows = candidate["entry_points_by_type"]["EXTERNAL"]
        rows.append(dict(selector="0x12", offset=1, builtins=[]))
        ordered = rebuild.corpus.class_table(candidate)
        rows.reverse()
        with self.assertRaisesRegex(ValueError, "selector, offset or builtin order"):
            rebuild.compare(ordered, candidate)

    def test_finished_table(self):
        job = dict(external=[["13", 2, 8]], constructor=[], l1_handler=[])
        entry = dict(kind="external", selector="13", function=2, offset=8, reason="")
        result = dict(ok=True, whole=True, entries=[entry])
        self.assertEqual(rebuild.finished(job, result)["finished_class"], "conditional")
        for key, val in (("kind", "constructor"), ("selector", "12"), ("function", 4), ("offset", 7)):
            with self.assertRaisesRegex(ValueError, "rows differ"):
                rebuild.finished(job, dict(result, entries=[dict(entry, **{key: val})]))
        for entries in ([], [entry, entry]):
            with self.assertRaisesRegex(ValueError, "rows differ"):
                rebuild.finished(job, dict(result, entries=entries))
        with self.assertRaisesRegex(ValueError, "L1 handlers"):
            rebuild.finished(dict(job, l1_handler=[["6", 1, 3]]), result)
        self.assertEqual(rebuild.finished(job, dict(result, whole=False))["finished_class"], "incomplete")
        incomplete = rebuild.finished(job, dict(result, entries=[dict(entry, reason="refused")]))
        self.assertEqual(incomplete["finished_class"], "incomplete")
        with self.assertRaisesRegex(ValueError, "class refused"):
            rebuild.finished(job, dict(ok=False))


if __name__ == "__main__":
    unittest.main()
