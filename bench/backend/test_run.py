"""Failure paths for the paired backend benchmark."""
from copy import deepcopy
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import run  # noqa: E402


class Benchmark(unittest.TestCase):
    def setUp(self):
        self.row = dict(cairo="2.22.0", name="case", words=12, statements=8,
                        entry_statements=1, hint_pcs=2, sierra_sha256="a" * 64,
                        field_sha256="b" * 64, pairs_ns=[[15, 9], [11, 14]])
        self.pins = {"format": "hc-backend-pins/v1", "oracle": self.row["cairo"],
                     "programs": {"case": {k: self.row[k] for k in run.KEYS}}}

    def test_positive(self):
        self.assertEqual(run.validate([self.row], 2, self.pins, {"case": "a" * 64}), 2)
        self.assertEqual(run.stats(self.row["pairs_ns"])[3], 1)

    def test_full_inventory(self):
        for rows in ([], [self.row] * 2, [dict(self.row, name="other")]):
            with self.assertRaises(ValueError):
                run.validate(rows, pins=self.pins)
        with self.assertRaises(ValueError):
            run.validate([self.row], expected={"case": None, "missing": None})
        with self.assertRaises(ValueError):
            run.validate([self.row], expected={"case": "c" * 64})

    def test_invalid_timing(self):
        for pair in ([], [1], [1, 2, 3], [0, 2], [-1, 2], [True, 2], [1, 1.1]):
            with self.assertRaises(ValueError):
                run.validate([dict(self.row, pairs_ns=[pair])])
        with self.assertRaises(ValueError):
            run.validate([self.row], 3)

    def test_wrong_artifact_or_oracle(self):
        for pins in ({}, dict(self.pins, format="v0"), dict(self.pins, oracle="2.21.0")):
            with self.assertRaises(ValueError):
                run.validate([self.row], pins=pins)
        for key in run.KEYS:
            pins = deepcopy(self.pins)
            pins["programs"]["case"][key] = None
            with self.assertRaises(ValueError):
                run.validate([self.row], pins=pins)
        with self.assertRaises(ValueError):
            run.validate([self.row, dict(self.row, name="new", cairo="2.21.0")])

    def test_replay_requires_requested_release_and_rounds(self):
        self.assertEqual(2, run.validate([self.row], rounds=2, target="2.22.0"))
        with self.assertRaises(ValueError):
            run.validate([self.row], rounds=1, target="2.22.0")
        with self.assertRaises(ValueError):
            run.validate([self.row], rounds=2, target="2.21.0")

    def test_wrong_dimensions(self):
        for key, value in (("name", ""), ("words", -2), ("entry_statements", False),
                           ("sierra_sha256", "a" * 63), ("field_sha256", "x" * 64)):
            with self.assertRaises(ValueError):
                run.validate([dict(self.row, **{key: value})])


if __name__ == "__main__":
    unittest.main()
