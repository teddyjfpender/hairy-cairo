"""Controls for the cross-repository result reader. No real contract proof is issued here."""

from copy import deepcopy
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_class_binding import Rejected  # noqa: E402
from check_contract_applications import FORMAT, PROFILES, check  # noqa: E402


class ConsumerTest(unittest.TestCase):
    def test_evidence(self):
        expected = {"asset": {"sierra_class_sha256": "a"*64, "compiled_class_sha256": "b"*64},
                    "vault": {"sierra_class_sha256": "c"*64, "compiled_class_sha256": "d"*64}}
        for profile in PROFILES:
            main = "asset" if profile == PROFILES[0] else "vault"
            good = {"profile": profile, "stage": "complete", "status": "passed", "production": False,
                    "format": FORMAT, "identity": expected[main], "asset": {"identity": expected["asset"]}}
            good["execution"] = (
                {"application": "ERC20Upgradeable", "calls": 1, "journal_vm": {"steps": 42, "calls": 2}}
                if main == "asset" else
                {"application": "ERC4626Mock + ERC20Upgradeable", "calls": 2, "frames": 3,
                 "cpu": {"steps": 100}, "peer": {"frames": 3}})
            check(profile, good, expected)
            for key in ["application", "calls", "peer" if main == "vault" else "journal_vm"]:
                changed = deepcopy(good)
                del changed["execution"][key]
                with self.assertRaises(Rejected):
                    check(profile, changed, expected)
            for field, replacement in (("profile", "compiler"), ("status", "described"),
                                       ("status", "unsupported"), ("production", True),
                                       ("stage", "compile"), ("format", "old")):
                with self.assertRaises(Rejected):
                    check(profile, {**good, field: replacement}, expected)
            for key in expected[main]:
                changed = deepcopy(good)
                changed["identity"][key] = "f"*64
                with self.assertRaises(Rejected):
                    check(profile, changed, expected)
                if main == "vault":
                    changed = deepcopy(good)
                    changed["asset"]["identity"][key] = "f"*64
                    with self.assertRaises(Rejected):
                        check(profile, changed, expected)


if __name__ == "__main__":
    unittest.main()
