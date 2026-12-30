"""The machine comparison must choose a reviewed source set before it builds."""

from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_vm_agreement as agreement  # noqa: E402

# Independent expectations keep a changed pin from becoming its own test input.
REVIEWED = {
    91: "15c2eb12bd158e366108efd825d7bc03ae9c25436c5cbb8174962405ab90b250",
    90: "9cae92aecfb6f480bcdab57a056456a33fa23b8fac30aba6717c6491dbde3290",
    87: "5f2da80f718b21dc3f47b64416c0b63a9ffc2dc2e4158c7139fb970451235442",
}


class AgreementSources(unittest.TestCase):
    def test_reviewed_pins(self):
        self.assertEqual(agreement.VM_PINS, REVIEWED)
        for count, digest in REVIEWED.items():
            with (self.subTest(count=count), patch.object(agreement, "sources") as sources,
                  patch.object(agreement, "prepare") as prepare, redirect_stdout(StringIO()) as log):
                sources.return_value = range(count), digest
                agreement.prepare_vm("vm", "work")
                sources.assert_called_once_with("vm", agreement.VM_ROOTS)
                prepare.assert_called_once_with("vm", "work", agreement.VM_ROOTS, digest, timeout=1500)
                self.assertIn(f"{count} modules, SHA-256 {digest}", log.getvalue())

    def test_unreviewed_sources_never_compile(self):
        pairs = ((count, digest) for count in (*REVIEWED, 88, 92)
                 for digest in (*REVIEWED.values(), "0" * 64, "f" * 64))
        for count, digest in pairs:
            if REVIEWED.get(count) == digest:
                continue
            with (self.subTest(count=count, digest=digest), patch.object(agreement, "sources") as sources,
                  patch.object(agreement, "prepare") as prepare):
                sources.return_value = range(count), digest
                with self.assertRaisesRegex(SystemExit, "unexpected cairo-vm-lean source set"):
                    agreement.prepare_vm("vm", "work")
                prepare.assert_not_called()


if __name__ == "__main__":
    unittest.main()
