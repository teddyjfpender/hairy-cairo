"""The preflight must reject missing, substituted or inflated execution proofs."""
from copy import deepcopy
from pathlib import Path
import sys
from types import SimpleNamespace
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import construct_entries as generator  # noqa: E402
import entry_coverage as runs  # noqa: E402


class Constructors(unittest.TestCase):
    def test_nested_sparse_nominal_inputs(self):
        types = {12: dict(generic_id="u128", generic_args=[]),
                 20: dict(generic_id="Struct", generic_args=[{"UserType": {}}, {"Type": {"id": 12}},
                                                            {"Type": {"id": 12}}]),
                 57: dict(generic_id="NonZero", generic_args=[{"Type": {"id": 20}}]),
                 99: dict(generic_id="Enum", generic_args=[{"UserType": {}}, {"Type": {"id": 12}},
                                                          {"Type": {"id": 20}}, {"Type": {"id": 57}}])}
        widths = {"12": 1, "20": 2, "57": 2, "99": 3}
        self.assertEqual(generator.inhabit(types, widths, {"id": 99}), [5, 0, 1])
        self.assertEqual(generator.inhabit(types, widths, {"id": 57}), [1, 1])
        with self.assertRaises(ValueError):
            generator.inhabit(types, dict(widths, **{"20": 1}), {"id": 57})
        types[57]["generic_args"] = [{"Type": {"id": 57}}]
        with self.assertRaises(ValueError):
            generator.inhabit(types, widths, {"id": 57})

    def test_a_long_loop_is_retried_with_less_gas_and_other_failures_are_not(self):
        types = [dict(id=dict(id=1), long_id=dict(generic_id="GasBuiltin", generic_args=[])),
                 dict(id=dict(id=2), long_id=dict(generic_id="u8", generic_args=[]))]
        tried = []

        def machine(error, fits):
            def build(casm, pc, inputs):
                tried.append(inputs)
                if inputs[0][0] > fits:
                    raise error("run")
                return SimpleNamespace(build=lambda i: dict(cells=[i]))
            return build

        def propose(param):
            tried.clear()
            sierra = dict(type_declarations=types, funcs=[dict(signature=dict(param_types=[dict(id=param)]))])
            return generator.propose(sierra, {}, dict(functions=[dict(entry_pc=0)]), {"1": 1, "2": 1},
                                     dict(functions=1))
        with patch.object(generator, "Arithmetic", machine(generator.Oversized, 2**12)):
            self.assertEqual(propose(1)["calls"][0]["args"], [[2**12]])
        # A run that never fits, or a function without gas, is a refusal.
        for param, limit in ((1, -1), (2, 0)):
            with patch.object(generator, "Arithmetic", machine(generator.Oversized, limit)), \
                    self.assertRaises(generator.Oversized):
                propose(param)
            self.assertEqual(len(tried), len(generator.GAS) if param == 1 else 1)
        # Any other failure is reported at once.
        with patch.object(generator, "Arithmetic", machine(ValueError, 0)), self.assertRaises(ValueError):
            propose(1)
        self.assertEqual(len(tried), 1)

    def test_bounds_and_refusal(self):
        args = [{"Value": [-1, [8]]}, {"Value": [-1, [3]]}]
        types = {7: dict(generic_id="BoundedInt", generic_args=args)}
        self.assertEqual(generator.inhabit(types, {"7": 1}, {"id": 7}), [generator.P - 3])
        types[7] = dict(generic_id="Unsupported", generic_args=[])
        with self.assertRaises(ValueError):
            generator.inhabit(types, {"7": 1}, {"id": 7})

    def test_generated_ledger_is_mandatory(self):
        rows = [dict(case="example", semantics={"reference": {}})]
        digest = runs.pin("v", "reference", [("example", {"calls": 1})])
        with patch.dict(runs.CONSTRUCTED, {"v": {"reference": digest}}), \
                patch.object(runs, "automatic", return_value={"calls": 2}):
            with self.assertRaises(ValueError):
                runs.verify_automatic(None, "v", None, None, rows, False, 1)
            with self.assertRaises(ValueError):
                runs.verify_automatic(None, "v", None, None, [], False, 1)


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
                                   placement="wrong", bindings={}, theorem="unchecked",
                                   ownership="claimed", linear="unchecked", isolated_payloads=False,
                                   format="hc-check/entry-runs/v1").items():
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

    def test_structural_case_needs_one_constructed_run_per_entry(self):
        row = deepcopy(self.row)
        del row["typed_executions"], row["entry_runs"]
        row.update(constructed_runs={}, entry_runs={})
        pins = {}
        for route, target in row["semantics"].items():
            target["returns"] = "exact-family"
            trace = dict(entries=2, runs=2, steps=9, allocations=1, sha256="5"*64)
            receipt = runs.expected(target, "5"*64, trace)
            row["constructed_runs"][route], row["entry_runs"][route] = trace, receipt
            pins[route] = runs.pin(self.version, route, [("sample", receipt, runs.trial_digest(trace))])

        def check(changed, table):
            with patch.dict(runs.PINS, {self.version: pins}), patch.object(runs, "STRUCTURAL", table):
                return runs.review(self.version, [changed], True, set())
        self.assertEqual(check(row, {"sample": {}})["native"]["calls"], 2)
        # Constructed runs cannot stand in for the samples of a named policy.
        with self.assertRaises((ValueError, KeyError)):
            check(row, {})
        for route in ("reference", "native"):
            for key, value in (("runs", 1), ("runs", 3), ("sha256", "6"*64)):
                with self.subTest(route=route, key=key), self.assertRaises(ValueError):
                    bad = deepcopy(row)
                    bad["constructed_runs"][route][key] = value
                    check(bad, {"sample": {}})
            bad = deepcopy(row)
            bad["constructed_runs"]["other"] = bad["constructed_runs"][route]
            with self.assertRaises(ValueError):
                check(bad, {"sample": {}})


if __name__ == "__main__":
    unittest.main()
