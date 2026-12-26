"""Check the recorded first-withdrawal evidence without a VM checkout.

This checks report consistency only. The external job reruns both VMs and
the proof-producing recognizer on the pinned original files.
"""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import REPO, UPSTREAM_VERSION, sha256_file  # noqa: E402
from check_class_binding import decode  # noqa: E402
from check_contract_vm import VM_PIN  # noqa: E402
from contract_coverage import COUNTS, PAIRS  # noqa: E402
from metered_gas import RECORD, later_gas_panics  # noqa: E402


class WithdrawalTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.report = decode(RECORD.read_bytes())
        cls.inventory = decode((REPO / "conformance/contract-coverage.json").read_bytes())["classes"]

    def entries(self):
        for cls in self.report["classes"].values():
            yield from cls["entries"]

    def test_dispatch(self):
        self.assertEqual(self.report["cairo"], UPSTREAM_VERSION)
        self.assertEqual(self.report["vm_source_sha256"], VM_PIN)
        self.assertEqual(self.report["class_pins_sha256"], sha256_file(PAIRS))
        self.assertEqual(self.report["classes"].keys(), self.inventory.keys())
        self.assertEqual((len(self.inventory), len(list(self.entries()))), COUNTS)
        for name, cls in self.report["classes"].items():
            expected = self.inventory[name]
            self.assertEqual(cls["class_sha256"], expected["identity"]["original_sha256"])
            self.assertRegex(cls["gas_metadata_sha256"], r"^[a-f0-9]{64}$")
            dispatch = {(x["kind"], x["selector"]): x for x in expected["entries"]}
            for row in cls["entries"]:
                entry = dispatch.pop((row["kind"].lower().replace("_", "-"), hex(int(row["selector"]))))
                self.assertEqual((row["offset"], row["name"]), (entry["offset"], entry["name"]))
                self.assertIn(row["statement"] - entry["statement"], (0, 1, 3))
            self.assertFalse(dispatch)

    def test_runner_prices(self):
        # cairo-lang-runner 2.22.0 in metadata order, not memory offsets.
        prices = (4050, 491, 583, 4085, 230, 604, 3334)
        for row in self.entries():
            total = row["constant"] + sum(n * p for n, p in zip(row["tokens"], prices, strict=True))
            self.assertEqual(row["cost"], total)
            self.assertEqual(row["initial_budget"], total + 10000)
            self.assertIs(row["uses_prices"], any(row["tokens"]))
        self.assertEqual(sum(x["uses_prices"] for x in self.entries()), 48)

    def test_charge_boundary(self):
        count = steps = 0
        error = [str(int.from_bytes(b"Out of gas", "big"))]
        for row in self.entries():
            self.assertEqual("below" in row, row["cost"] > 0)
            if "below" in row:
                low = row["below"]
                self.assertEqual((low["status"], low["values"], low["gas_counter"], low["effects"],
                                  low["range_check"]), ("panic", error, row["cost"] - 1, 0, 1))
                count += 1
                steps += low["steps"]
            count += 1
            steps += row["at"]["steps"]
        self.assertEqual(sum("below" in row for row in self.entries()), 109)
        self.assertEqual((count, steps), (225, 7212))
        self.assertEqual((count, steps), (self.report["boundary_calls"], self.report["class_steps"]))

    def test_later_gas_panics(self):
        for reason, contract, expected in (
            (b"Out of gas", "account__account", {"__execute__", "__validate__"}),
            (b"Syscall out of gas", "proxy__proxy", {"get_counter", "increase_counter", "decrease_counter"}),
        ):
            payload = [str(int.from_bytes(reason, "big"))]
            names = {row["name"] for row in self.report["classes"][contract]["entries"]
                     if row["at"]["status"] == "panic" and row["at"]["values"] == payload}
            self.assertEqual(names, expected)
            success = {"status": "success", "values": payload}
            self.assertEqual(later_gas_panics([{"at": success}]), (0, 0))
        self.assertEqual(later_gas_panics(self.entries()), (2, 3))


if __name__ == "__main__":
    unittest.main()
