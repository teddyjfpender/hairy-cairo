"""Regression tests for native gas comparisons and per-program gates."""

from copy import deepcopy
import json
from pathlib import Path
import sys
from unittest import TestCase, main

TOOLS = Path(__file__).resolve().parent
PORTFOLIO = TOOLS.parent / "bench/portfolio"
sys.path[:0] = [str(TOOLS), str(PORTFOLIO)]
import check_budgets as budgets  # noqa: E402
import gas  # noqa: E402


class TestBudgets(TestCase):
    def test_neighbours(self):
        for at in (0, 1, 5000, 465270, budgets.GAS):
            for spend in (0, 1, 462260, budgets.GAS):
                self.assertEqual(budgets.transition(lambda n: n >= at, spend), at)
        with self.assertRaises(ValueError):
            budgets.transition(lambda _: False, 18)
        with self.assertRaises(ValueError):
            budgets.transition(lambda _: True, -1)

    def test_non_monotone(self):
        # A gas observer can return the same value at disjoint budgets.
        def matches(n):
            return 200 <= n <= 230 or n >= 333
        for seed in (7, 210, 301):
            edge = budgets.transition(matches, seed)
            self.assertTrue(matches(edge))
            self.assertFalse(matches(edge - 1))

    def test_individual_floors(self):
        for file, fun in (("gas", gas.check_floor), ("transitions", budgets.check_floor)):
            old = json.loads((PORTFOLIO / f"results/{file}.json").read_bytes())
            fun(old, deepcopy(old))
            for key, replacement in [("native", 1), ("reference", -1), ("changed_status_or_values", [7]),
                                     *([("parity", False)] if file == "gas"
                                       else [("changed_gas", [1]), ("sierra_sha256", "x")])]:
                new = deepcopy(old)
                new["corpus/loop_sum"][key] = replacement
                with self.assertRaises(ValueError, msg=key):
                    fun(new, old)
            incomplete = deepcopy(old)
            incomplete.pop("corpus/loop_sum")
            with self.assertRaises(ValueError):
                fun(incomplete, old)


if __name__ == "__main__":
    main()
