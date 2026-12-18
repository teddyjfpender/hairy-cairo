"""Ensure a green regression floor cannot substitute for checked evidence."""
from hashlib import sha256
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from unittest import TestCase, main

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_readiness as report  # noqa: E402


class Readiness(TestCase):
    def test_transition_requires_same_inputs_and_all_probes(self):
        native = {"native_sha256": "a", "reference_sha256": "b"}
        row = {"native_sierra_sha256": "a", "sierra_sha256": "b", "native": 1,
               "reference": 0, "budgets": [0, 1, 2], "changed_status_or_values": [0],
               "changed_gas": []}
        report.check_transition("toy", row, native)
        for key, value in [("native_sierra_sha256", "b"), ("sierra_sha256", "a"),
                           ("budgets", [1, 2]), ("native", True), ("reference", -1),
                           ("changed_gas", [3]), ("changed_status_or_values", [0, 0])]:
            with self.subTest(key=key), self.assertRaises(ValueError):
                report.check_transition("toy", {**row, key: value}, native)

    def test_proof_input_and_publication_are_bound(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            source = root / "corpus" / "toy" / "program.sierra.json"
            source.parent.mkdir(parents=True)
            source.write_text(json.dumps({"statements": [{"Return": []}],
                                          "libfunc_declarations": [], "funcs": []}))
            digest = sha256(source.read_bytes()).hexdigest()
            (root / "registry-floor.json").write_text(json.dumps(
                {"toy": {"sha256": digest, "unproved": []}}))
            data = report.proof_gaps.report(root)
            receipt = {"scope": "complete", "mode": "metered", "kernel": True,
                       "format": "hc-check/sierra-casm/v1", "proof_scopes": {"allocation": 1},
                       "sierra_sha256": digest}
            data["receipts"] = {"toy": receipt}
            with self.assertRaisesRegex(ValueError, "regression floor"):
                report.checked_proofs(data, root / "corpus")
            data["basis"] = "checked-certificates"
            report.checked_proofs(data, root / "corpus")
            for key, value in [("scope", "partial"), ("mode", "unmetered"), ("kernel", 1),
                               ("sierra_sha256", "stale"), ("proof_scopes", {"bad": -1})]:
                bad = {**data, "receipts": {"toy": {**receipt, key: value}}}
                with self.subTest(key=key), self.assertRaises(ValueError):
                    report.checked_proofs(bad, root / "corpus")
            for patch in [{"receipts": {}}, {"complete": 0}, {"by_operation": {"drop": 1}}]:
                with self.subTest(patch=patch), self.assertRaises(ValueError):
                    report.checked_proofs({**data, **patch}, root / "corpus")

    def test_optimizer_must_replay_both_frontends(self):
        with self.assertRaisesRegex(ValueError, "replay inventory"):
            report.optimized_cases({}, {})


if __name__ == "__main__":
    main()
