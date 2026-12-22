"""Held-out control for receipt-free layout families.

Runs tools/check_generic_ops.lean and requires the exact number of
Option-like enum_match_v2 declarations that disappear when the typed
enumeration rule and the dispatch family are withheld and that the generic
dispatch family alone restores with the identical rules version, then the
same for the interval trim family, the constant withdrawal family and the
width-generic array read and box families, and the families built from an
operation's own relation. A
change in any count needs review: it means the fixtures or a rule changed.
"""
from pathlib import Path
import subprocess
import unittest

ROOT = Path(__file__).resolve().parents[1]
CORPUS = ROOT / "build/targets/2.22.0/corpus"
EXPECTED = [
    "held-out struct_option: 1 Option-like enum_match_v2 declarations withheld and restored",
    "held-out tuple_struct: 1 Option-like enum_match_v2 declarations withheld and restored",
    "held-out dispatch restored 2 declarations with its own receipt-free version",
    "held-out trim family restored 4 declarations",
    "held-out withdrawal family restored 1 declarations",
    "held-out array read family restored 4 declarations",
    "held-out box family restored 2 declarations",
    "held-out relational families restored 93 declarations",
]


class HeldOut(unittest.TestCase):
    @unittest.skipUnless(CORPUS.is_dir(), "Cairo 2.22.0 corpus is not built")
    def test_withhold_and_restore(self):
        proc = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--run",
                               "../tools/check_generic_ops.lean", str(CORPUS)],
                              cwd=ROOT / "checker", text=True, capture_output=True, timeout=600)
        self.assertEqual(proc.returncode, 0, proc.stderr[-2000:])
        self.assertEqual(proc.stdout.strip().splitlines(), EXPECTED)


if __name__ == "__main__":
    unittest.main()
