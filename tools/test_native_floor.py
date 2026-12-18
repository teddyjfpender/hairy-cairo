"""Per-case checks for Sierra normalization and VM resource parity."""

from copy import deepcopy
import json
from pathlib import Path
import sys
import tempfile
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


class TestSourceDifferences(TestCase):
    def test_every_section_and_utf8_source_anchor(self):
        program = {
            "type_declarations": [{"long_id": {"generic_args": [], "generic_id": "felt252"}}],
            "libfunc_declarations": [{"long_id": {"generic_args": [{"Type": {"id": 0}}],
                                                  "generic_id": "store_temp"}}],
            "funcs": [{"id": {"debug_name": "example::sum::{loop#0}"}, "entry_point": 0}],
            "statements": [{"Invocation": {"libfunc_id": {"id": 0}, "args": [{"id": 1}]}}, {"Return": []}]}
        upstream = deepcopy(program)
        upstream["type_declarations"][0]["long_id"]["generic_id"] = "u64"
        upstream["libfunc_declarations"][0]["long_id"]["generic_id"] = "dup"
        upstream["funcs"][0]["id"]["debug_name"] = "core::other"
        upstream["statements"][0]["Invocation"]["args"][0]["id"] = 2
        source = '// π fn sum()\nfn sum() { "fn sum()" }'.encode()
        with tempfile.TemporaryDirectory() as td:
            path = Path(td) / "example.cairo"
            path.write_bytes(source)
            rows = native.first_differences(program, upstream, path)
            self.assertEqual(rows.keys(), program.keys())
            for row in rows.values():
                decl = row["locations"]["native"]["declaration"]
                self.assertEqual(decl["line"], 2)
                self.assertEqual(decl["bytes"], [source.index(b"sum", 14), source.index(b"sum", 14)+3])
                self.assertNotIn("declaration", row["locations"]["reference"])
            self.assertEqual(rows["statements"]["pointer"], "/statements/0/Invocation/args/0/id")
            self.assertEqual((rows["statements"]["native"], rows["statements"]["reference"]), (1, 2))
            self.assertFalse(native.first_differences(program, program, path))
            shorter = dict(program, statements=program["statements"][:1])
            row = native.first_differences(shorter, program, path)["statements"]
            self.assertEqual(row["pointer"], "/statements/1")
            self.assertNotIn("native", row)
            self.assertIsNone(row["locations"]["native"])
            path.write_bytes(source + b"\nfn sum() {}")
            row = native.first_differences(program, upstream, path)["funcs"]
            self.assertNotIn("declaration", row["locations"]["native"])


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
