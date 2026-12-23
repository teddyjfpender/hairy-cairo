#!/usr/bin/env python3
"""The weakest semantic level is measured, and it can never pass for a stronger one."""
from copy import deepcopy
from pathlib import Path
import sys
import unittest
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_automatic_coverage as auto  # noqa: E402
import check_release_coverage as release  # noqa: E402
import safe_coverage as safe  # noqa: E402
import semantic_coverage as semantic  # noqa: E402


class SafeTyping(unittest.TestCase):
    version = "2.22.0"

    def setUp(self):
        backend = {"sierra_sha256": "a" * 64}
        self.receipt = safe.contract(self.version, backend, 2, 3)
        self.row = {"case": "case", "functions": 2, "statements": 3,
                    "operations": {"reference": {"backend": backend}},
                    "semantics": {"reference": {"refusal": "open"}},
                    "safe_typing": {"reference": self.receipt}}
        patch = mock.patch.object(safe, "ONLY_SAFE", {self.version: frozenset({"case"})})
        patch.start()
        self.addCleanup(patch.stop)

    def verify(self, row):
        return safe.verify(self.version, [row], False)["reference"]

    def test_counts_are_separate(self):
        self.assertEqual(self.verify(self.row), {"programs": 1, "functions": 2, "statements": 3,
                                                 "without_stronger_level": 1})

    def test_no_field_can_change(self):
        for key, value in self.receipt.items():
            with self.subTest(key=key), self.assertRaises(ValueError):
                row = deepcopy(self.row)
                row["safe_typing"]["reference"][key] = (not value) if type(value) is bool else "other"
                self.verify(row)

    def test_loss_and_unreviewed_gain_fail(self):
        row = deepcopy(self.row)
        row["safe_typing"]["reference"] = {"refusal": "OBL-AUTO-SAFE: lost"}
        with self.assertRaises(ValueError):
            self.verify(row)
        with self.assertRaises(ValueError):
            self.verify(dict(self.row, case="other"))

    def test_a_stronger_level_implies_this_one(self):
        row = deepcopy(self.row)
        row["semantics"]["reference"] = {"returns": "unique-raw"}
        row["safe_typing"]["reference"] = {"refusal": "OBL-AUTO-SAFE: lost"}
        with self.assertRaisesRegex(ValueError, "stronger"):
            self.verify(row)

    def test_the_gate_does_not_accept_the_label(self):
        with self.assertRaises(ValueError):
            semantic.exactness(self.receipt)
        with self.assertRaises(ValueError):
            semantic.exactness(dict(self.receipt, returns="exact-family", exactness_theorem="x"))
        self.assertNotIn(safe.LABEL, release.WEAKER.values())
        for case in safe.ONLY_SAFE[self.version]:
            self.assertIsNone(semantic.policy(case, "reference", auto.TYPED_FLOOR, auto.OUTCOME_FLOOR))


if __name__ == "__main__":
    unittest.main()
