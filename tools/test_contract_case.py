"""Check the user case parser and decision against committed differential data."""
from copy import deepcopy
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import REPO, sha256_file  # noqa: E402
from check_class_binding import Rejected, decode  # noqa: E402
from check_contract_case import check, contract_spec  # noqa: E402
from check_contract_vm import MINIMAL, RECORD  # noqa: E402


class ContractTest(unittest.TestCase):
    def setUp(self):
        self.data = decode((REPO / "docs/guide/examples/minimal-case.json").read_bytes())
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.files = [Path(self.tmp.name) / name for name in ("class", "casm")]
        for label, path in zip(("class_sha256", "casm_sha256"), self.files, strict=True):
            path.write_text(label)
            self.data[label] = sha256_file(path)

    def test_example(self):
        original = REPO / "docs/guide/examples/minimal-case.json"
        data = decode(original.read_bytes())
        report = decode((REPO / "conformance/minimal-call.json").read_bytes())
        self.assertEqual(report["claims"], [])
        self.assertEqual(report["case_sha256"], sha256_file(original))
        for key in ("class_sha256", "casm_sha256", "address", "property"):
            self.assertEqual(report[key], data[key])
        for row, q in zip(report["observations"], data["calls"], strict=True):
            for k, value in q.items():
                self.assertEqual(row["gas_counter" if k == "gas_left" else k], value)

    def test_exact_inputs(self):
        for f in self.files:
            original = f.read_bytes()
            f.write_bytes(original + b" ")
            with self.assertRaises(Rejected):
                contract_spec(self.data, *self.files)
            f.write_bytes(original)
        for name, value in [("callee", "other"), ("gas", True), ("caller", -1), ("calldata", ["00"]),
                            ("values", [1]), ("status", "either"), ("gas_left", 2**65)]:
            changed = deepcopy(self.data)
            changed["calls"][0][name] = value
            with self.assertRaises(Rejected):
                contract_spec(changed, *self.files)

    def test_expected_results_are_independent(self):
        requests = contract_spec(self.data, *self.files)
        vm = decode(RECORD.read_bytes())["classes"][MINIMAL]["observations"][:2]
        entry = {"calls": [dict(q, selector="1", offset=0) for q in requests]}
        context = {"caller_address": "9", "contract_address": "77", "entry_point_selector": "1"}
        rust = [dict(v, execution_context=context, gas_consumed=v["gas"]-v["gas_counter"],
                     builtins={"range_check_builtin": v["range_check"]}) for v in vm]
        receipt = check(self.data, requests, entry, rust, vm)
        self.assertEqual(receipt["claims"], [])
        for key, wrong in [("values", []), ("effects", [["EmitEvent"]]), ("gas_left", 1), ("status", "success")]:
            changed = deepcopy(self.data)
            changed["calls"][1][key] = wrong
            with self.assertRaises(Rejected):
                check(changed, requests, entry, rust, vm)
        for key in context:
            wrong = deepcopy(rust)
            wrong[0]["execution_context"][key] = "123"
            with self.assertRaises(Rejected):
                check(self.data, requests, entry, wrong, vm)


if __name__ == "__main__":
    unittest.main()
