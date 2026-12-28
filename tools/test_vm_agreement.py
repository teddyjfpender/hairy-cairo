"""The machine comparison must choose a reviewed source set before it builds."""

from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_vm_agreement as agreement  # noqa: E402


class AgreementSources(unittest.TestCase):
    def test_reviewed_pins(self):
        self.assertEqual(set(agreement.VM_PINS), {90, 91})
        for count, digest in agreement.VM_PINS.items():
            with (self.subTest(count=count), patch.object(agreement, "sources") as sources,
                  patch.object(agreement, "prepare") as prepare, redirect_stdout(StringIO()) as log):
                sources.return_value = range(count), digest
                agreement.prepare_vm("vm", "work")
                sources.assert_called_once_with("vm", agreement.VM_ROOTS)
                prepare.assert_called_once_with("vm", "work", agreement.VM_ROOTS, digest, timeout=1500)
                self.assertIn(digest, log.getvalue())

    def test_unreviewed_sources_never_compile(self):
        for count, digest in [(90, "0" * 64), (91, "f" * 64), (90, agreement.VM_PINS[91]),
                              (91, agreement.VM_PINS[90]), (92, agreement.VM_PINS[90])]:
            with (self.subTest(count=count, digest=digest), patch.object(agreement, "sources") as sources,
                  patch.object(agreement, "prepare") as prepare):
                sources.return_value = range(count), digest
                with self.assertRaisesRegex(SystemExit, "unexpected cairo-vm-lean source set"):
                    agreement.prepare_vm("vm", "work")
                prepare.assert_not_called()


if __name__ == "__main__":
    unittest.main()
