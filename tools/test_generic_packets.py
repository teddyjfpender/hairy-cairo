"""Held-out control for opaque-leaf packet movement (the layout domain).

Builds metered reference bundles (certificate, gas metadata and costs)
with the 2.22.0 oracle for four corpus programs, then runs
tools/check_generic_packets.lean. It requires the exact number of
single-field result stores that the packet route restores, with the
identical version, when the independent store rules are withheld, and the
exact number of opaque dictionary stores and uninitialized-local drops
that only the layout domain covers. A change in any count needs review:
it means the fixtures or a rule changed.
"""
from pathlib import Path
import os
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
CORPUS = ROOT / "build/targets/2.22.0/corpus"
ORACLE = Path(os.environ.get("HC_ORACLE", ROOT / "rs/target/release/hc-oracle"))
FIXTURES = ["felt_div", "recursion_fib", "erc20_allowance", "dict_felt"]
EXPECTED = [
    "held-out result stores restored by the packet route: 12 (0 via the layout domain)",
    "opaque Felt252Dict stores covered only by the layout domain: 20 (40 substitutions refused)",
    "opaque Uninitialized drops covered only by the layout domain: 7 (4 substitutions refused)",
]


class HeldOutPackets(unittest.TestCase):
    @unittest.skipUnless(CORPUS.is_dir() and ORACLE.is_file(), "Cairo 2.22.0 corpus or oracle is not built")
    def test_withhold_and_restore(self):
        with tempfile.TemporaryDirectory(prefix="hc-generic-packets-") as work:
            for case in FIXTURES:
                sierra = CORPUS / case / "program.sierra.json"
                out = Path(work) / case
                out.mkdir()
                for kind, name, extra in (("gas-meta", "meta.json", []), ("gas-costs", "costs.json", []),
                                          ("cert", "cert.json", ["--claims", "registry"])):
                    proc = subprocess.run([str(ORACLE), kind, str(sierra), *extra, "-o", str(out / name)],
                                          text=True, capture_output=True, timeout=300)
                    self.assertEqual(proc.returncode, 0, f"{case}: oracle {kind}: {proc.stderr[-500:]}")
            proc = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--run",
                                   "../tools/check_generic_packets.lean", str(CORPUS), work],
                                  cwd=ROOT / "checker", text=True, capture_output=True, timeout=1200)
        self.assertEqual(proc.returncode, 0, proc.stderr[-2000:])
        self.assertEqual(proc.stdout.strip().splitlines(), EXPECTED)


if __name__ == "__main__":
    unittest.main()
