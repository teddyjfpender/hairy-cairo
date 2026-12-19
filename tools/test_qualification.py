"""Qualification controls for the inert data boundary and proof-before-score order."""

import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import qualify_closed as gate  # noqa: E402


class QualificationTest(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.root = Path(folder.name)
        self.source = self.root / "submission"
        for case in gate.WORKLOADS:
            sub = self.source / case
            sub.mkdir(parents=True)
            for name in gate.FILES:
                (sub / name).write_text("{}")

    def test_snapshot(self):
        dest = self.root / "copy"
        digest = gate.snapshot(self.source, dest)
        self.assertEqual(len(digest), len(gate.FILES) * len(gate.WORKLOADS))
        for key, value in digest.items():
            (self.source / key).write_text("different")
            self.assertEqual(gate.file_hash(dest / key), value)

    def test_no_criteria_or_executables(self):
        for name in ("Makefile", "hc-check", "policy.json", "test.lean", "runtime/new-source.cairo"):
            file = self.source / name
            file.write_text("unused")
            with self.assertRaises(ValueError):
                gate.snapshot(self.source, self.root / name.replace("/", "-"))
            file.unlink()

    def test_link_and_missing(self):
        file = self.source / "runtime" / gate.FILES[0]
        file.unlink()
        with self.assertRaises(ValueError):
            gate.snapshot(self.source, self.root / "a")
        file.symlink_to(self.source / "declared" / gate.FILES[0])
        with self.assertRaises(ValueError):
            gate.snapshot(self.source, self.root / "b")

    def test_refusal_before_measurement(self):
        for failure in ("trusted-tests", "translation"):
            with patch.object(gate, "measure") as score, patch.object(gate, "tools_env"), \
                    patch.object(gate, "trusted_files"), patch.object(gate, "prove") as replay, \
                    patch.object(gate.subprocess, "run") as test:
                test.return_value = subprocess.CompletedProcess([], int(failure == "trusted-tests"))
                replay.side_effect = ValueError("missing semantic proof")
                report = {}
                with self.assertRaises(ValueError):
                    gate.qualify(self.source, Path("never-called"), report)
                self.assertEqual(report["stage"], failure)
                self.assertNotIn("measurements", report)
                score.assert_not_called()

    def test_no_weighted_tradeoff(self):
        rows = {case: {who: dict(steps=10, memory_cells=100) for who in ("native", "submission", "upstream")}
                for case in gate.WORKLOADS}
        self.assertFalse(gate.improves(rows))
        rows["runtime"]["submission"]["steps"] = 9
        self.assertTrue(gate.improves(rows))
        rows["runtime"]["upstream"]["steps"] = 8
        self.assertFalse(gate.improves(rows))
        rows["runtime"]["submission"]["steps"] = 8
        self.assertTrue(gate.improves(rows))
        rows["builtin"]["submission"]["memory_cells"] = 101
        self.assertFalse(gate.improves(rows))

    def test_verifier_drift_withholds_measurements(self):
        for when, identities in (("trusted-tests", [1, 2]), ("translation", [1, 1, 2]),
                                 ("independent-execution", [1, 1, 1, 2])):
            with self.subTest(when=when), patch.object(gate, "measure") as score, \
                    patch.object(gate, "tools_env"), patch.object(gate, "trusted_files"), \
                    patch.object(gate, "verifier_identity", side_effect=identities), \
                    patch.object(gate, "prove"), patch.object(gate.subprocess, "run") as tests:
                tests.return_value = subprocess.CompletedProcess([], 0)
                report = {}
                with self.assertRaisesRegex(ValueError, "changed"):
                    gate.qualify(self.source, Path("never-called"), report)
                self.assertIn("assurance-coverage", tests.call_args.args[0])
                self.assertEqual(report["stage"], when)
                self.assertNotIn("measurements", report)
                self.assertEqual(score.called, when == "independent-execution")

    def test_semantic_failure_keeps_reason(self):
        verdict = {"accepted": False, "reason": "OBL-SRC-VALUE", "candidate_correct": False}
        failed = subprocess.CompletedProcess([], 1, json.dumps(verdict), "")
        journal = []
        with patch.object(gate.subprocess, "run", return_value=failed), self.assertRaisesRegex(
                ValueError, "OBL-SRC-VALUE"):
            gate.run({}, gate.CHECK, "source-compare", log=journal)
        self.assertEqual(journal, [{"command": "source-compare", "exit": 1, "comparison": verdict}])

    def test_truncated_vm_output(self):
        blob = json.dumps({"bytecode": [str(gate.ocaml_execution.RET)],
                           "instructions": [{"pc": 0, "size": 1, "hints": []}]}).encode()
        for trace_len, memory_len, failure in [(23, 40, "trace length"), (24, 39, "memory size")]:
            def truncated(*args, cwd, **kwargs):
                (cwd / "trace").write_bytes(bytes(trace_len))
                (cwd / "memory").write_bytes(bytes(memory_len))
            with patch.object(gate.subprocess, "run", side_effect=truncated), self.assertRaisesRegex(
                    ValueError, failure):
                gate.ocaml_execution.execute(Path(__file__), blob)


if __name__ == "__main__":
    unittest.main()
