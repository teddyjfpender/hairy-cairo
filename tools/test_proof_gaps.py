"""Check coverage accounting independently of changes to the full registry."""
from hashlib import sha256
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from unittest import TestCase, main

sys.path.insert(0, str(Path(__file__).resolve().parent))
import proof_gaps as gaps  # noqa: E402


class ProofGaps(TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.base = Path(tmp.name)
        self.program = self.base / "corpus" / "toy" / "program.sierra.json"
        self.program.parent.mkdir(parents=True)
        self.program.write_text(json.dumps({
            "statements": [{"Invocation": {"libfunc_id": {"id": 29, "debug_name": "untrusted"}}},
                           {"Return": []}],
            "libfunc_declarations": [{"id": {"id": 29}, "long_id": {"generic_id": "drop"}}],
            "funcs": [{"entry_point": 0, "id": {"id": 55, "debug_name": "example"}}]}))
        self.digest = sha256(self.program.read_bytes()).hexdigest()
        self.floor = self.base / "registry-floor.json"
        self.floor.write_text(json.dumps({"toy": {"sha256": self.digest, "unproved": [0]}}))
        self.cert = self.base / "checked" / "toy" / "cert.json"
        self.cert.parent.mkdir(parents=True)

    def test_position_and_label(self):
        doc = gaps.report(self.base)
        self.assertEqual(doc["complete"], 0)
        self.assertEqual(doc["proved"], 1)
        self.assertEqual(doc["by_operation"], {"drop": 1})
        self.assertIn("#0  drop", gaps.display(doc, "toy"))
        self.program.write_bytes(self.program.read_bytes() + b" ")
        with self.assertRaisesRegex(ValueError, "SHA-256"):
            gaps.report(self.base)

    def test_coverage_must_be_well_formed(self):
        for ids in [[-1], [True], [1, 1], [1, 0], [2]]:
            with self.subTest(ids=ids), self.assertRaises(ValueError):
                gaps.describe(self.program.read_bytes(), self.digest, ids)
        self.floor.write_text("{}")
        with self.assertRaisesRegex(ValueError, "every pinned"):
            gaps.report(self.base)

    def test_live_results_can_improve_on_the_floor(self):
        accepted = {"impl": "proved"}
        missed = {"impl": "uncertified"}
        self.cert.write_text(json.dumps({"scope": "complete", "statements": [accepted, accepted]}))
        result = gaps.report(self.base, self.base / "checked")
        self.assertEqual((result["complete"], result["unproved"]), (1, 0))
        self.assertEqual(result["basis"], "checked-certificates")
        for scope, stmts in [("complete", [accepted]), ("complete", [missed, accepted]),
                             ("partial", [accepted, missed])]:
            self.cert.write_text(json.dumps({"scope": scope, "statements": stmts}))
            with self.subTest(stmts=stmts), self.assertRaises(ValueError):
                gaps.report(self.base, self.base / "checked")


if __name__ == "__main__":
    main()
