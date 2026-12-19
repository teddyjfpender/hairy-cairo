"""Check the final coverage decision independently of compiler availability."""
from copy import deepcopy
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_release_coverage as gate  # noqa: E402


class Qualification(unittest.TestCase):
    def setUp(self):
        self.checker = Path(__file__)
        self.report = dict(format="hc-automatic-coverage/v1", mode="metered", production=False,
                           checker_sha256=gate.auto.digest(self.checker), profiles={})
        for version, (manifest, _) in gate.auto.MANIFESTS.items():
            row = dict(case="example", functions=1, statements=1, status="typed", signature_refusals=[],
                       source_proof={"native": {"sha256": {"source": "f" * 64}},
                                     "sha256": {"source": "f" * 64}})
            self.report["profiles"][version] = dict(manifest_sha256=manifest, cases=[row])
        ids = [f"op_{i}" for i in range(288)]
        self.catalog = dict(upstream=gate.math.VERSION, ids=ids)
        self.math = dict(upstream=gate.math.VERSION, disjoint_groups=dict(bridge_and_local_witness=ids.copy()))

    def gaps(self):
        with patch.object(gate.auto, "pinned", return_value=["example"]), \
             patch.object(gate.auto, "check_floor"), \
             patch.object(gate.auto, "digest", return_value="f" * 64), \
             patch.object(Path, "read_bytes", return_value=b'{"funcs":[1],"statements":[1]}'):
            return gate.gaps(self.report, self.catalog, self.math, self.checker)

    def test_rows_override_summary(self):
        self.report["checker_sha256"] = "f" * 64
        self.assertEqual(self.gaps(), [])
        for version, profile in self.report["profiles"].items():
            profile["summary"] = {"typed": 100}
            row = profile["cases"][0]
            for edit in (dict(status="conditional"), dict(signature_refusals=["Array"]), dict(source_proof={})):
                with self.subTest(version=version, edit=edit):
                    profile["cases"][0] = {**deepcopy(row), **edit}
                    self.assertTrue(self.gaps())
            profile["cases"][0] = row
        self.math["disjoint_groups"]["bridge_and_local_witness"].pop()
        self.assertEqual(self.gaps(), ["op_287: missing bridge"])

    def test_stale_or_missing(self):
        with self.assertRaisesRegex(ValueError, "checker"):
            self.gaps()
        self.report["checker_sha256"] = "f" * 64
        del self.report["profiles"]["2.19.6"]
        with self.assertRaisesRegex(ValueError, "profile"):
            self.gaps()


if __name__ == "__main__":
    unittest.main()
