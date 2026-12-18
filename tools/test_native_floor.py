"""Per-case checks for Sierra normalization and VM resource parity."""

from copy import deepcopy
import json
from pathlib import Path
import sys
from unittest import TestCase, main

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_native as native  # noqa: E402


def passing(name, mode, exact=True):
    metered = mode == "metered"
    ref = dict(steps=7, memory_holes=0, builtins={"range_check": 1},
               bytecode_len=15, gas=metered, gas_consumed="700" if metered else None,
               status="success", values=["7"])
    got = ref if exact else dict(ref, steps=8)
    return dict(status="pass", renumbered=exact, samples=[
        native.measurement(inputs, got, ref, metered) for inputs in native.sample_inputs(name)
    ])


class TestNativeFloor(TestCase):
    def setUp(self):
        self.rows = {name: {mode: passing(name, mode, name != "corpus/second")
                            for mode in native.MODES}
                     for name in ("corpus/first", "corpus/second", "o1/fib")}
        self.rows["corpus/second"]["unmetered"] = {"status": "both_reject"}
        self.floor = json.loads(native.proposed_floor(self.rows))

    def test_roundtrip_and_improvement(self):
        native.check_floor(self.rows, self.floor, self.rows)
        self.rows["corpus/second"]["metered"] = passing("corpus/second", "metered")
        native.check_floor(self.rows, self.floor, self.rows)
        self.assertNotEqual(self.floor, json.loads(native.proposed_floor(self.rows)))

    def test_swapping_matches_cannot_hide_a_regression(self):
        for metric in ("renumbered", "same_resources"):
            rows = deepcopy(self.rows)
            for name, value in (("corpus/first", False), ("corpus/second", True)):
                result = rows[name]["metered"]
                if metric == "renumbered":
                    result[metric] = value
                    result["renumbered_without_names"] = True
                else:
                    result["samples"][0][metric] = value
            with self.assertRaisesRegex(ValueError, f"first metered: lost {metric}"):
                native.check_floor(rows, self.floor, self.rows)

    def test_all_inputs_and_both_modes(self):
        samples = self.rows["o1/fib"]["unmetered"]["samples"]
        samples[-1]["same_resources"] = False
        with self.assertRaisesRegex(ValueError, "o1/fib unmetered: lost same_resources"):
            native.check_floor(self.rows, self.floor, self.rows)
        samples.pop()
        with self.assertRaisesRegex(ValueError, "VM samples"):
            native.proposed_floor(self.rows)

    def test_paired_rejection_is_separate(self):
        self.rows["corpus/first"]["unmetered"] = {"status": "both_reject"}
        with self.assertRaisesRegex(ValueError, "corpus/first unmetered"):
            native.check_floor(self.rows, self.floor, self.rows)
        self.rows["corpus/first"]["metered"] = {"status": "both_reject"}
        with self.assertRaisesRegex(ValueError, "cannot score"):
            native.proposed_floor(self.rows)

    def test_partial_runs_require_an_explicit_selection(self):
        subset = {"corpus/first": self.rows["corpus/first"]}
        with self.assertRaisesRegex(ValueError, "incomplete"):
            native.check_floor(subset, self.floor, self.rows)
        native.check_floor(subset, self.floor, self.rows, ("metered",), selected=subset)
        with self.assertRaisesRegex(ValueError, "case set"):
            native.check_floor(subset, self.floor, subset)

    def test_incomplete_or_malformed_floor(self):
        for field, value in (("inputs", []), ("metered", []), ("unmetered", ["unexpected"])):
            floor = deepcopy(self.floor)
            floor["o1/fib"][field] = value
            with self.assertRaises(ValueError):
                native.check_floor(self.rows, floor, self.rows)


if __name__ == "__main__":
    main()
