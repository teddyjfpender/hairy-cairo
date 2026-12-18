"""Keep the ordinary Sierra proof gate separate from contract entry pricing."""
from hashlib import sha256
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from unittest import TestCase, main
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_external_proofs as gate  # noqa: E402


class ExternalProofs(TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        base = Path(tmp.name)
        self.files = {key: base / key for key in ("sierra", "casm", "certificate", "meta", "costs")}
        for name, path in self.files.items():
            path.write_text(name)
        self.hashes = {name + "_sha256": sha256(path.read_bytes()).hexdigest()
                       for name, path in self.files.items()}

    def test_ordinary_only(self):
        src, table = self.files["sierra"], self.files["costs"]
        valid = {"format": "hc-meta/gas-costs/v1", "sierra_sha256": self.hashes["sierra_sha256"]}
        table.write_text(json.dumps(valid))
        gate.ordinary_costs(src, table)
        for extra in ({"entry_costs": []}, {"format": "hc-meta/gas-costs/v2"},
                      {"entry_costs": [{"statement": 0, "cost": 10000}]},
                      {"sierra_sha256": self.hashes["casm_sha256"]}):
            table.write_text(json.dumps({**valid, **extra}))
            with self.subTest(extra=extra), self.assertRaisesRegex(ValueError, "ordinary v1"):
                gate.ordinary_costs(src, table)

    def test_only_complete_bound_receipts(self):
        receipt = {**self.hashes, "format": "hc-check/sierra-casm/v1", "mode": "metered",
                   "scope": "complete", "kernel": True, "proof_scopes": {"external_air": 3}}

        def verify(changes):
            with patch.object(gate, "run", return_value=json.dumps({**receipt, **changes}).encode()):
                return gate.verify_receipt(Path("checker"), *self.files.values())

        self.assertEqual(verify({}), receipt)
        altered = [{"format": "other"}, {"kernel": 1}, {"kernel": False}, {"scope": "partial"},
                   {"mode": "unmetered"}, {"proof_scopes": None}, {"proof_scopes": {"x": -1}},
                   {"proof_scopes": {"x": True}}, {"proof_scopes": {"x": 0}}]
        altered.extend({k: "0" * 64} for k in self.hashes)
        for extra in altered:
            with self.subTest(extra=extra), self.assertRaises(ValueError):
                verify(extra)


if __name__ == "__main__":
    main()
