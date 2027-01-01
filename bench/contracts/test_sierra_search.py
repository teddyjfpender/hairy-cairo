"""Offline tests for the measured Sierra search driver."""
from __future__ import annotations

import json
from pathlib import Path
import sys
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import sierra_search as search  # noqa: E402


def report():
    call = dict(test="valid", number=1, old=1000, new=900, change=-100,
                failed={"old": False, "new": False}, unknown=None)
    return dict(format="hc-gas-diff/v1", result="complete", exit_code=0, failed_tests=[],
                untraced=[], new_calls=[], removed_calls=[], fuzz_tests=[], prices={},
                profiles={"old": ["dev"], "new": ["dev"]}, entries=[dict(entry="C.f", calls=[call])])


class TestSelection(unittest.TestCase):
    def test_pairs(self):
        self.assertEqual(search.measurements(report(), "C.f", 1)[1:], ([1000], [900]))

    def test_incomplete(self):
        for key in ("untraced", "new_calls", "removed_calls", "failed_tests", "fuzz_tests"):
            with self.subTest(key=key), self.assertRaises(ValueError):
                search.measurements(dict(report(), **{key: ["x"]}), "C.f", 1)
        with self.assertRaises(ValueError):
            search.measurements(report(), "C.f", 2)

    def test_bad_call(self):
        for change in (dict(new=1001, change=1), dict(unknown="missing"),
                       dict(change=0), dict(failed={"old": False, "new": True})):
            data = report()
            data["entries"][0]["calls"][0].update(change)
            with self.subTest(change=change), self.assertRaises(ValueError):
                search.measurements(data, "C.f", 1)

    def run_search(self, threshold, drift=False):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            original = root / "original.json"
            original.write_text(json.dumps(dict(sierra_program=[1], abi=[], entry_points_by_type={},
                                                contract_class_version="0.1.0")))
            args = SimpleNamespace(out=root / "out", original=original, entry="C.f", calls=1,
                                   rules=["share", "joins", "inline"], min_saving=threshold)
            tried = []

            def trial(_, rules, directory):
                i = len(tried)
                tried.append(rules)
                return ((drift and i, [1000], [[900], [980], [850]][i]), original)

            with patch.object(search, "trial", trial):
                search.search(args)
            return tried, search.read(args.out / "selection.json")["selected_rules"]

    def test_feedback(self):
        tried, selected = self.run_search(1)
        self.assertEqual(tried, [["share"], ["share", "joins"], ["share", "inline"]])
        self.assertEqual(selected, ["share", "inline"])

    def test_ties(self):
        self.assertLess(search.rank([95, 95], 60), search.rank([90, 100], 50))
        self.assertLess(search.rank([95, 95], 49), search.rank([95, 95], 50))

    def test_original_fallback(self):
        self.assertEqual(self.run_search(200)[1], [])

    def test_drift(self):
        with self.assertRaisesRegex(ValueError, "baseline"):
            self.run_search(1, drift=True)


if __name__ == "__main__":
    unittest.main()
