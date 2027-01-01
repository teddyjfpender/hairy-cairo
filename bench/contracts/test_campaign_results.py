"""Cross-check recorded measurements across proof and execution boundaries."""

import json
import unittest
from pathlib import Path


class RecordedCampaigns(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = json.loads(
            Path(__file__).with_name("campaign-proof-results.json").read_bytes()
        )

    def test_boundaries(self):
        for name, case in self.data["proofs"].items():
            with self.subTest(case=name):
                audit = case["audit"]
                result = case["result"]
                proof = audit["lean"]
                self.assertTrue(proof["theorem"])
                if name in ("book", "map"):
                    self.assertEqual(proof["original"], result["baseline"]["sha"])
                    self.assertEqual(proof["candidate"], audit["rebuilt"])
                    self.assertNotEqual(
                        result["choices"]["fastest"], proof["candidate"]
                    )
                    self.assertEqual(
                        proof["removed"],
                        sum(
                            s["original_reads"] - s["candidate_reads"]
                            for s in proof["checked"]
                        ),
                    )
                else:
                    self.assertTrue(audit["sierra"])
                    selected = next(
                        row
                        for row in result["frontier"]
                        if row["sha"] == result["choices"]["fastest"]
                    )
                    self.assertEqual(selected["sierra_from"], audit["rebuilt"])
                    self.assertEqual(
                        proof["target_ir"]["function"], proof["original_ir"]["function"]
                    )
                    self.assertFalse(proof["original_ir"]["omitted_plugins"])

    def test_same_combined_class(self):
        d = self.data["combined"]
        foundry = self.data["native"]["combined_claims"]
        self.assertEqual(d["original"], foundry["original"]["sha"])
        self.assertEqual(d["final"], foundry["candidate"]["sha"])
        self.assertEqual(67, d["sierra_entries"])
        for split in d["proof"]["checked"]:
            row = d[split["split"]]
            self.assertEqual(split["calls"], row["cheaper"] + row["tied"])
            self.assertLess(row["after"]["total"], row["before"]["total"])
            self.assertLessEqual(row["words"], 81920)

    def test_equal_budget(self):
        t = self.data["transfer"]
        for key in (
            "training_calls",
            "validation_calls",
            "trials",
            "builds",
            "baseline",
            "validation_baseline",
        ):
            self.assertEqual(t["cold"][key], t["informed"][key])
