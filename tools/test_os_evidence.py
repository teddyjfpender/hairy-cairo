"""Offline controls for OS command scope and fail-closed reporting."""
import contextlib
import io
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import os_evidence as oscheck  # noqa: E402


class Evidence(unittest.TestCase):
    def test_offline(self):
        with patch.object(oscheck.snapshot, "rpc", side_effect=AssertionError):
            d = oscheck.run(oscheck.parse(["inspect"]))
        self.assertEqual(len(d["assumptions"]), 6)
        self.assertEqual(set(d["assumptions"].values()), {"unchecked"})
        self.assertEqual(d["modular_contract_coverage"], "excluded")
        self.assertEqual(d["deployment_correspondence"], "open")
        self.assertNotIn("archive", d)

    def test_incomplete_requests(self):
        for args in ["inspect --historical", "inspect --check-assumptions", "inspect --lean",
                     "inspect --finalized", "verify p", "replay --runner os-replay",
                     "replay p --runner os-replay --require-complete",
                     "inspect p --historical --require-pinned-program",
                     "inspect p --historical --eth x --finalized"]:
            with self.subTest(args=args), self.assertRaises(SystemExit), contextlib.redirect_stderr(io.StringIO()):
                oscheck.parse(args.split())

    def test_existing_file(self):
        with tempfile.TemporaryDirectory() as tmp, contextlib.redirect_stdout(io.StringIO()):
            path = Path(tmp) / "r.json"
            args = ["inspect", "--report", str(path)]
            oscheck.main(args)
            self.assertEqual(json.loads(path.read_text())["owner_review"], "open")
            with self.assertRaises(FileExistsError):
                oscheck.main(args)

    def test_required_stages(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "inputs"
            path.write_bytes(b"not an actual archive")
            a = oscheck.parse(["verify", "--runner", str(path), "--", str(path)])
            self.assertTrue(a.lean)
            self.assertFalse(a.historical)
            sha = oscheck.digest(path)
            obs = dict(sha256=sha, steps=5, lean_steps=0, blocks=[1, 2])
            with (patch.object(oscheck, "version", return_value="0.14.3a3"),
                  patch.object(oscheck, "inspect", return_value={"declared_steps": 5}),
                  patch.object(oscheck.replay, "audit", return_value=(obs, [])),
                  patch.object(oscheck.records, "references", return_value={}),
                  patch.object(oscheck.records, "audit", return_value=dict(obs, records={})),
                  patch.object(oscheck.batch, "audit", return_value=("wrong", {}, "")) as batches):
                with self.assertRaisesRegex(ValueError, "incomplete Lean"):
                    oscheck.run(a)
                obs["lean_steps"] = 5
                with self.assertRaisesRegex(ValueError, "different archives"):
                    oscheck.run(a)
                batches.return_value = (sha, {}, "")
                self.assertEqual(oscheck.run(a)["owner_review"], "open")

    def test_failed_rpc_publishes_nothing(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "r.json"
            with patch.object(oscheck.snapshot, "rpc", side_effect=ValueError("no response")):
                with self.assertRaisesRegex(ValueError, "no response"):
                    oscheck.main(["inspect", "--report", str(path), "--eth", "url", "--finalized"])
            self.assertFalse(path.exists())


if __name__ == "__main__":
    unittest.main()
