"""Negative controls for the two pinned automatic semantic typing floors."""

import json
from pathlib import Path
import sys
from unittest import TestCase, main

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_automatic_coverage as coverage  # noqa: E402


class TestAutomaticCoverage(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.version = "2.19.6"
        cls.cases = coverage.pinned(cls.version, coverage.LEGACY)
        cls.baseline = {}
        for name in cls.cases:
            program = json.loads((coverage.LEGACY / name / "program.sierra.json").read_bytes())
            cls.baseline[name] = dict(case=name, functions=len(program["funcs"]),
                                      statements=len(program["statements"]),
                                      status="typed" if name in coverage.TYPED_FLOOR else "conditional")

    def check(self, **edits):
        rows = [dict(row, **edits.get(name, {})) for name, row in self.baseline.items()]
        coverage.check_floor(self.version, self.cases, rows)

    def test_preserve_cases_even_when_totals_rise(self):
        self.check()
        self.check(loop_sum=dict(status="typed"))
        for name in coverage.TYPED_FLOOR:
            with self.subTest(case=name), self.assertRaisesRegex(ValueError, "typing proof"):
                self.check(**{name: dict(status="conditional"), "loop_sum": dict(status="typed"),
                              "serde_roundtrip": dict(status="typed")})

    def test_no_conditional_downgrade(self):
        for status in ("partial", "unsupported", "unknown"):
            with self.subTest(status=status), self.assertRaisesRegex(ValueError, "backend proof"):
                self.check(loop_sum=dict(status=status))

    def test_fixed_denominator(self):
        rows = list(self.baseline.values())
        with self.assertRaisesRegex(ValueError, "coverage case"):
            coverage.check_floor(self.version, self.cases, rows[:-1])
        with self.assertRaisesRegex(ValueError, "coverage case"):
            self.check(loop_sum=dict(case="int_consts"))
        with self.assertRaisesRegex(ValueError, "typing proof"):
            self.check(ap_revocation=dict(functions=1), boolean_ops=dict(functions=3))
        for field in ("functions", "statements"):
            with self.assertRaisesRegex(ValueError, "denominator"):
                self.check(loop_sum={field: self.baseline["loop_sum"][field] + 1})
        with self.assertRaisesRegex(ValueError, "invalid program size"):
            self.check(loop_sum=dict(functions=True))


if __name__ == "__main__":
    main()
