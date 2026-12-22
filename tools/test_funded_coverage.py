"""Regression checks for both funded policies, exact declaration order and the gas boundary."""
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import charged_runs as runs  # noqa: E402
import charged_network as network  # noqa: E402
import check_automatic_coverage as coverage  # noqa: E402
import funded_coverage as gate  # noqa: E402
import semantic_coverage as semantic  # noqa: E402


class Guarded(unittest.TestCase):
    def setUp(self):
        self.version = "2.22.0"
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.base = Path(tmp.name)
        self.name = "felt_div"
        self.program = self.base/self.name
        self.program.mkdir()
        self.raw = json.dumps(dict(funcs=[dict(id={"id": 300-i}, entry_point=i*3) for i in range(6)],
                                   statements=[{}]*20)).encode()
        (self.program/"program.sierra.json").write_bytes(self.raw)
        backend = dict(sierra_sha256=sha256(self.raw).hexdigest(), kernel=True, mode="metered",
                       scope="complete", casm_sha256="a"*64, certificate_sha256="b"*64,
                       costs_sha256="d"*64, meta_sha256="c"*64)
        self.receipt = gate.expected(self.version, self.name, backend, self.raw, None)
        self.row = dict(case=self.name, status="conditional",
                        operations={"reference": dict(backend=deepcopy(backend))},
                        semantics={"reference": dict(refusal="unguarded")},
                        funded={"reference": self.receipt})
        self.extra = dict(case="other", funded={"reference": dict(refusal="OBL-FUNDED")})
        self.pins = {self.version: {"reference": self.digest(self.receipt)}}
        self.structural = {}

    def digest(self, row):
        return sha256(gate.encoded([(self.name, row)])).hexdigest()

    def check(self, rows):
        with patch.object(gate, "PINS", self.pins), \
             patch.dict(semantic.STRUCTURAL, self.structural, clear=True), \
             patch.object(gate, "WALLETS", {self.name: gate.WALLETS[self.name]}):
            return gate.review(self.version, self.base, rows, False)

    def test_exact_thresholds(self):
        limits = self.receipt["limits"]
        self.assertEqual([r["headroom"] for r in limits], [800, 800, 800, 0, 0, 0])
        self.assertEqual([r["wallet"] for r in limits], [3170, 3670, 1870, 700, 700, 400])
        self.assertEqual([r["id"] for r in limits], list(range(300, 294, -1)))
        self.assertEqual(self.check([self.row, self.extra])["reference"],
                         dict(programs=1, functions=6, statements=20, net_refund=1, entry_reserve=0))
        with patch.object(gate, "REFUNDS", {}):
            other = gate.expected(self.version, self.name, self.receipt["backend"], self.raw, None)
            self.assertEqual(other["policy"], "entry-reserve")
            self.assertTrue(all(row["wallet"] == row["headroom"] for row in other["limits"]))
            with self.assertRaisesRegex(ValueError, "entry domain"):
                self.check([self.row])

    def test_no_reordering_or_truncation_even_with_a_fresh_pin(self):
        for edit in ("id", "entry", "headroom", "wallet", "reverse", "drop", "bool"):
            row = deepcopy(self.row)
            receipt = row["funded"]["reference"]
            limits = receipt["limits"]
            if edit == "reverse":
                limits.reverse()
            elif edit == "drop":
                limits.pop()
            elif edit == "bool":
                limits[0]["entry"] = False
            else:
                limits[2][edit] += 1
            self.pins[self.version]["reference"] = self.digest(receipt)
            with self.subTest(edit=edit), self.assertRaisesRegex(ValueError, "entry domain"):
                self.check([row])

    def test_no_unconditional_promotion(self):
        for field, value in [("status", "typed"), ("semantics", {"reference": {}}),
                             ("source_receipts", {})]:
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, "promoted"):
                self.check([{**self.row, field: value}])
        for field in ["machine_existence", "production", "source_preservation", "domain", "budget",
                      "guard", "theorem", "policy", "route"]:
            row = deepcopy(self.row)
            row["funded"]["reference"][field] = True
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, "invalid funded"):
                self.check([row])

    def test_a_typed_program_needs_its_own_unguarded_receipt(self):
        backend = self.row["operations"]["reference"]["backend"]
        own = gate.contract(self.version, "exact-family", backend, 6, 20)
        # The policy decides. Without a structural entry the same receipt is a promotion.
        with self.assertRaisesRegex(ValueError, "promoted"):
            self.check([dict(self.row, semantics={"reference": own})])
        self.structural = {self.name: {"reference": (6, 20)}}
        self.assertEqual(self.check([dict(self.row, semantics={"reference": own})])["reference"]["programs"], 1)
        strong = gate.contract(self.version, "unique-raw", backend, 6, 20)
        detached = gate.contract(self.version, "exact-family", dict(backend, casm_sha256="0"*64), 6, 20)
        for wrong in (dict(refusal="unguarded"), {}, self.receipt, strong, detached, dict(own, functions=5),
                      dict(own, production=True), dict(own, refusal="x")):
            with self.subTest(wrong=wrong), self.assertRaisesRegex(ValueError, "promoted"):
                self.check([dict(self.row, semantics={"reference": wrong})])
        self.structural = {self.name: {"reference": (6, 21)}}
        with self.assertRaisesRegex(ValueError, "promoted"):
            self.check([dict(self.row, semantics={"reference": own})])

    def test_detached_or_surplus(self):
        wrong = deepcopy(self.row)
        wrong["operations"]["reference"]["backend"]["costs_sha256"] = "0"*64
        wrong["funded"]["reference"]["backend"]["costs_sha256"] = "0"*64
        with self.assertRaisesRegex(ValueError, "bindings changed"):
            self.check([wrong])
        for rows in [[], [self.row]*2, [dict(self.row, funded={})],
                     [self.row, dict(self.extra, funded=self.row["funded"])]]:
            with self.assertRaises(ValueError):
                self.check(rows)
        (self.program/"program.sierra.json").write_bytes(self.raw+b"\n")
        with self.assertRaisesRegex(ValueError, "detached funded"):
            self.check([self.row])

    def test_machine_witnesses_must_cover_every_guarded_entry(self):
        coverage.check_funded_policy()
        for module in (network, runs):
            reduced = dict(module.FLOOR)
            del reduced[next(iter(reduced))]
            with patch.object(module, "FLOOR", reduced), self.assertRaisesRegex(ValueError, "execution policy"):
                coverage.check_funded_policy()
        with patch.object(network, "FLOOR", {**network.FLOOR, self.name: None}):
            with self.assertRaisesRegex(ValueError, "execution policy"):
                coverage.check_funded_policy()

    def test_recursive_proof_must_use_full_wallet(self):
        limits = self.receipt["limits"]
        wallets = [r["wallet"] for r in limits]
        self.receipt["policy"] = "entry-reserve"
        for row in limits:
            row["headroom"] = row["wallet"]
        hashes = {key: self.receipt["backend"][key+"_sha256"]
                  for key in ("sierra", "casm", "certificate", "meta", "costs")}
        proof = dict(case=self.name, profile=self.version, entries=6, statements=20, guard=gate.GUARD,
                     reserve=wallets, sha256=dict(hashes, trials="0"*64), lir=None,
                     runs=15, steps=125, allocations=9)
        self.row["network_executions"] = {"reference": proof}
        with patch.object(network, "PINS", {self.version: {"reference": self.digest(proof)}}), \
             patch.object(network, "FLOOR", {self.name: None}):
            def review(row):
                return network.review(self.version, [row], False)
            self.assertEqual(review(self.row)["reference"]["entries"], 6)
            for field, value in (("reserve", wallets[::-1]), ("steps", 124), ("allocations", 10),
                                 ("entries", 5), ("lir", {}), ("guard", "unrestricted")):
                changed = deepcopy(self.row)
                changed["network_executions"]["reference"][field] = value
                with self.subTest(field=field), self.assertRaises(ValueError):
                    review(changed)
            limits[-1]["headroom"] -= 1
            with self.assertRaisesRegex(ValueError, "headroom"):
                review(self.row)

    def test_each_boundary_binds_all_charged_witnesses(self):
        receipt = self.receipt
        hashes = {key: receipt["backend"][key+"_sha256"]
                  for key in ("sierra", "casm", "certificate", "meta", "costs")}
        proof = dict(case=self.name, profile=self.version, entries=6, statements=20, guard=gate.GUARD,
                     reserve=[3170, 3670, 1870], headroom=800, sha256=dict(hashes, trials="0"*64),
                     lir=None, runs=10, steps=44, allocations=3, excluded=2)
        self.row["charged_executions"] = {"reference": proof}
        with patch.object(runs, "PINS", {self.version: {"reference": self.digest(proof)}}), \
             patch.object(runs, "FLOOR", {self.name: None}):
            def review(row):
                return runs.review(self.version, [row], False)
            self.assertEqual(review(self.row)["reference"]["excluded"], 2)
            for field, value in [("excluded", 0), ("headroom", 799), ("runs", 11),
                                 ("reserve", [3170, 3670, 700]), ("guard", "unrestricted"),
                                 ("sha256", dict(proof["sha256"], trials="1"*64)),
                                 ("sha256", dict(proof["sha256"], costs="1"*64))]:
                changed = deepcopy(self.row)
                changed["charged_executions"]["reference"][field] = value
                with self.subTest(field=field), self.assertRaises(ValueError):
                    review(changed)


if __name__ == "__main__":
    unittest.main()
