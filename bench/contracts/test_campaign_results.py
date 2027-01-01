"""Cross-check recorded measurements across proof and execution boundaries."""

import hashlib
import json
import unittest
from pathlib import Path


class RecordedCampaigns(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = json.loads(
            Path(__file__).with_name("campaign-proof-results.json").read_bytes()
        )

    def test_storage_model_bindings(self):
        for case in ["book", "map"]:
            root = Path(__file__).parent / "campaign-proofs"
            receipt = json.loads((root / f"{case}.json").read_bytes())
            proof = (root / f"{case}.lean").read_bytes()
            self.assertEqual(hashlib.sha256(proof).hexdigest(), receipt["theorem"])
            self.assertEqual(receipt["model_theorem"], "ReadReuse.allPrograms")
            self.assertEqual(proof.count(b"theorem replay"), receipt["shapes"])
            self.assertEqual(receipt["trace_theorem"], "directional")
            self.assertIn(b"theorem filteredState", proof)
            self.assertEqual(
                proof.count(b" : filterReads true true []"), receipt["shapes"]
            )
            self.assertEqual(
                receipt["candidate"], self.data["proofs"][case]["audit"]["rebuilt"]
            )

    def test_isolated_budget_snapshots(self):
        root = Path(__file__).parent
        history = json.loads((root / "campaign-boundaries.json").read_bytes())
        self.assertTrue(history)
        for revision, reports in history.items():
            self.assertRegex(revision, "^[0-9a-f]{40}$")
            for name, row in reports.items():
                with self.subTest(revision=revision, name=name):
                    probes = row["boundaries"]
                    self.assertGreater(probes["probes"], 0)
                    self.assertEqual(probes["probes"], sum(probes["counts"].values()))
                    self.assertEqual(
                        set(row["examples"]), set(probes["counts"]) - {"matched"}
                    )
                    self.assertEqual(probes["passed"], not row["examples"])
                    self.assertEqual(
                        row["passed"],
                        probes["passed"]
                        and row["effects_and_results_match"]
                        and row["non_regressing"],
                    )
                    for site in row["examples"].values():
                        self.assertIn(site["scenario"], range(len(row["inputs"])))
                        self.assertGreaterEqual(
                            site["budget"], max(site["before"], site["after"])
                        )
        # These two campaigns share their class identities with the saved
        # directional proof inputs. Link evidence only for the measured revision.
        for name in ("book", "map"):
            receipt = json.loads(
                (root / "campaign-proofs" / f"{name}.json").read_bytes()
            )
            row = history["271223fa5ebccfd95d465ac79a3c3e5ad7c15183"][name]
            self.assertEqual(row["incumbent"]["sha256"], receipt["original"])
            self.assertEqual(row["candidate"]["sha256"], receipt["candidate"])
            self.assertEqual(row["totals"]["reads_removed"], receipt["removed"])

    def test_revision_snapshots(self):
        records = json.loads(
            Path(__file__).with_name("campaign-history.json").read_bytes()
        )
        self.assertTrue(records)
        for commit, row in records.items():
            self.assertRegex(commit, "^[0-9a-f]{40}$")
            for case in row["kernels"].values():
                audit = case["audit"]
                self.assertTrue(audit["sierra"])
                binding = audit["lean"]["canonical_classes"]
                self.assertEqual(binding["original"]["class"], case["baseline"]["sha"])
                self.assertEqual(
                    binding["candidate"]["class"], case["selected"]["verified_from"]
                )
            for case in row["holdout"].values():
                self.assertEqual(
                    case["audit"]["rebuilt"], case["selected"]["verified_from"]
                )
            cold, warm = [row["transfer"][k] for k in ("cold", "informed")]
            for k in (
                "training",
                "validation",
                "trials",
                "baseline",
                "model",
                "source",
            ):
                self.assertEqual(cold[k], warm[k])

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
