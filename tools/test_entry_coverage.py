"""The preflight must reject missing, substituted or inflated execution proofs."""
from copy import deepcopy
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import entry_coverage as runs  # noqa: E402


class Executions(unittest.TestCase):
    def setUp(self):
        self.route = "reference"
        self.version = "2.22.0"
        self.digests = {}
        receipts, proofs, bindings, traces = {}, {}, {}, {}
        for route in ("reference", "native"):
            target = dict(upstream="cairo-lang-" + self.version, backend={"sierra": route},
                          route="sierra" if route == "reference" else "lir-sierra",
                          functions=2, statements=12, returns="unique-raw")
            if route == "native":
                target.update(lir_sha256="1"*64, lir_certificate_sha256="2"*64)
            bindings[route] = target
            proofs[route] = dict(target, execution="all-source-inputs-through-ret", every_invocation=True,
                                 theorem="HairyCairoChecker.Source.Invocations.sound")
            traces[route] = dict(entries=2, runs=3, steps=11, sha256={"trials": "3"*64})
            receipt = runs.expected(target, "4"*64, traces[route])
            self.digests[route] = runs.pin(self.version, route, [("sample", receipt, "3"*64)])
            receipts[route] = deepcopy(receipt)
        self.row = dict(case="sample", semantics=bindings, entry_runs=receipts, typed_executions=traces)
        self.source = dict(case="source", semantics=deepcopy(bindings), source_receipts=proofs)
        self.refused = dict(case="open", semantics={r: {"refusal": "unproved"} for r in bindings})

    def check(self, *rows, paired=True):
        with patch.dict(runs.PINS, {self.version: self.digests}):
            return runs.review(self.version, rows, paired, {"source"})

    def test_positive_scope(self):
        result = self.check(self.source, self.refused, self.row)
        for route in ("reference", "native"):
            self.assertEqual(result[route], dict(source_programs=1, source_entries=2,
                                                 sampled_programs=1, sampled_entries=2,
                                                 calls=3, steps_including_ret=11))
        for field in ("semantics", "entry_runs", "typed_executions"):
            del self.row[field]["native"]
        self.assertEqual(self.check(self.row, paired=False)["reference"]["sampled_entries"], 2)

    def test_exact_receipt(self):
        for route in ("reference", "native"):
            for key, value in dict(production=0, steps_including_ret=10, entries=1, calls=4,
                                   scope="all-inputs", executions_sha256="9"*64, extra="unreviewed",
                                   placement="wrong", bindings={}, theorem="unchecked").items():
                with self.subTest(route=route, key=key), self.assertRaises(ValueError):
                    row = deepcopy(self.row)
                    row["entry_runs"][route][key] = value
                    self.check(row)

    def test_reject_cross_route_and_dropped_evidence(self):
        with self.assertRaises(ValueError):
            self.check(self.source, self.refused)
        with self.assertRaises(ValueError):
            self.check(self.row, self.row)
        for other in (self.source, self.refused):
            with self.assertRaises(ValueError):
                self.check(self.row, dict(other, entry_runs=self.row["entry_runs"]))
        for route in ("reference", "native"):
            row = deepcopy(self.row)
            del row["entry_runs"][route]
            with self.assertRaises(ValueError):
                self.check(row)
            row["entry_runs"][route] = next(iter(row["entry_runs"].values()))
            with self.assertRaises(ValueError):
                self.check(row)

    def test_cannot_rewrite_both_sides(self):
        for route in ("reference", "native"):
            for key in ("steps", "runs", "trials", "target"):
                with self.subTest(route=route, key=key), self.assertRaises(ValueError):
                    row = deepcopy(self.row)
                    trace = row["typed_executions"][route]
                    target = row["semantics"][route]
                    if key == "trials":
                        trace["sha256"]["trials"] = "0"*64
                    elif key == "target":
                        target["backend"] = {"sierra": "other"}
                    else:
                        trace[key] += 1
                    row["entry_runs"][route] = runs.expected(target, "4"*64, trace)
                    self.check(row)

    def test_source_proof_must_cover_same_target(self):
        for key, value in dict(execution="examples", every_invocation=1, theorem="partial",
                               backend={}, lir_sha256="9"*64, functions=3, route="sierra").items():
            with self.subTest(key=key), self.assertRaises(ValueError):
                row = deepcopy(self.source)
                row["source_receipts"]["native"][key] = value
                self.check(self.row, row)


if __name__ == "__main__":
    unittest.main()
