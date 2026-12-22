"""Controls for `hc-check qualify` (issue #44): the proved runtime checker of
model.builtin_segments on one witnessed execution.

Usage: python3 -I tools/test_contract_qualify.py [path/to/hc-check]

Synthetic dense images exercise the receipt: a valid AddMod batch and
Bitwise row pass; a wrong AddMod result, a Pedersen segment that computes two
different outputs for the same inputs, and a RangeCheck96 cell of 2^96 fail
with exit status 1; unknown segment kinds, a segments file bound to another
execution and an execution bound to another CASM are rejected. A pass never
discharges a row (`discharges: []`, `scope: this-execution`).
"""

from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
CHECKER = Path(sys.argv.pop(1)) if len(sys.argv) > 1 else ROOT / "checker/.lake/build/bin/hc-check"
ADD_MOD = [0, 7, 0, 0, 0, 11, 8, 1, 0, 4, 8, 3, 0, 0, 0, 5, 0, 0, 0, 1, 0, 0, 0]


class QualifyCli(unittest.TestCase):
    def setUp(self):
        if not CHECKER.is_file():
            self.skipTest(f"{CHECKER} is not built")
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.dir = Path(folder.name)
        self.casm = self.dir / "casm.json"
        self.casm.write_text('{"bytecode":["0"],"instructions":[]}')

    def witness(self, name, memory, segments, casm_sha=None, execution_sha=None):
        execution = self.dir / f"{name}.execution.json"
        execution.write_text(json.dumps({
            "format": "hc-execution/closed/v1",
            "casm_sha256": casm_sha or sha256(self.casm.read_bytes()).hexdigest(),
            "steps": 0, "memory": [str(x) for x in memory]}))
        table = self.dir / f"{name}.segments.json"
        table.write_text(json.dumps({
            "format": "hc-builtin-segments/v1",
            "execution_sha256": execution_sha or sha256(execution.read_bytes()).hexdigest(),
            "segments": segments}))
        return execution, table

    def qualify(self, execution, table):
        return subprocess.run([str(CHECKER), "qualify", str(self.casm), str(execution), str(table), "--json"],
                              capture_output=True, text=True, check=False)

    def verdict(self, run):
        field = json.loads(run.stdout)["contract_qualification"]
        self.assertEqual(field["scope"], "this-execution")
        self.assertEqual(field["discharges"], [])
        self.assertEqual(field["hash_identity"], "not-claimed")
        self.assertEqual(field["checker"], "HairyCairoChecker.V1.Qualify.segmentValidB_sound")
        return field

    def test_valid_segments_pass(self):
        run = self.qualify(*self.witness("good", ADD_MOD + [1, 1, 1, 0, 1], {
            "AddMod": {"base": 1, "rows": 1}, "Bitwise": {"base": 23, "rows": 1}}))
        self.assertEqual(run.returncode, 0, run.stderr)
        field = self.verdict(run)
        self.assertEqual(field["status"], "pass")
        self.assertEqual(sorted(field["segments"]), ["AddMod", "Bitwise"])
        self.assertTrue(all(s["valid"] for s in field["segments"].values()))
        self.assertEqual(len(field["implies"]), 7)

    def test_invalid_segments_fail(self):
        wrong = list(ADD_MOD)
        wrong[19] = 2
        cases = {
            "add_mod_result": (wrong, {"AddMod": {"base": 1, "rows": 1}}),
            "pedersen_inconsistent": ([0, 5, 6, 9, 5, 6, 8], {"Pedersen": {"base": 1, "rows": 2}}),
            "rc96_bound": ([0, 2 ** 96], {"RangeCheck96": {"base": 1, "rows": 1}}),
            "past_image": ([0, 1, 1, 1, 0, 1], {"Bitwise": {"base": 1, "rows": 2}}),
        }
        for name, (memory, segments) in cases.items():
            with self.subTest(name=name):
                run = self.qualify(*self.witness(name, memory, segments))
                self.assertEqual(run.returncode, 1)
                self.assertEqual(self.verdict(run)["status"], "fail")

    def test_bindings_and_schema_are_refused(self):
        refusals = {
            "unknown_kind": self.witness("unknown", ADD_MOD, {"Keccak": {"base": 1, "rows": 1}}),
            "extra_field": self.witness("extra", ADD_MOD, {"AddMod": {"base": 1, "rows": 1, "note": 0}}),
            "other_execution": self.witness("other", ADD_MOD, {"AddMod": {"base": 1, "rows": 1}},
                                            execution_sha="0" * 64),
            "other_casm": self.witness("casm", ADD_MOD, {"AddMod": {"base": 1, "rows": 1}}, casm_sha="0" * 64),
        }
        for name, (execution, table) in refusals.items():
            with self.subTest(name=name):
                run = self.qualify(execution, table)
                self.assertEqual(run.returncode, 1)
                self.assertEqual(run.stdout, "")
                self.assertIn("rejected", run.stderr)


if __name__ == "__main__":
    unittest.main()
