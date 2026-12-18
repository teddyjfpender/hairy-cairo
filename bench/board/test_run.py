#!/usr/bin/env python3
"""Release checks for the measured board, including unavailable baselines."""

from copy import deepcopy
from hashlib import sha256
from pathlib import Path
from subprocess import CompletedProcess
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import run as board  # noqa: E402


class Board(unittest.TestCase):
    def setUp(self):
        src = Path(__file__)
        self.programs = {
            "o1/demo": {
                "src": src,
                "cairo0": [{"file": Path("best.cairo")}, {"file": Path("other.cairo")}],
            },
        }
        h = sha256(src.read_bytes()).hexdigest()
        self.rows = []
        for mode in board.MODES:
            arm = board.shape(dict(status="success", values=["7"], steps=10, memory_holes=1,
                                   builtins={}, bytecode_len=8))
            if mode == "metered":
                arm.update(gas_counter=90, gas_consumed=10)
            arms = {k: deepcopy(arm) for k in ("upstream", "fork", "hairy", "hairy_strict", "o1")}
            row = dict(program="o1/demo", mode=mode, arms=arms, source_sha256=h, sierra_sha256=h)
            if mode == "unmetered":
                arms["cairo0"] = arm | {"memory_holes": 0}
                arms["standalone"] = arm | {"memory_holes": 0}
                row.update(cairo0_best="best", cairo0_variants={"best": 10, "other": 11},
                           memory_profile={"stock_holes": 1, "standalone_holes": 0})
            self.rows.append(row)
        self.doc = dict(rows=self.rows, summary=board.summarise(self.rows))
        board.release_gate(self.doc, self.programs)

    def reject(self):
        with self.assertRaises(board.Failed):
            board.release_gate(self.doc, self.programs)

    def test_exact_workload_set(self):
        entry = self.rows.pop()
        self.reject()
        self.rows.extend([entry, entry])
        self.reject()
        self.rows.pop()
        self.rows[0] = dict(program="o1/demo", mode="unmetered", skipped="error[E0006]")
        self.reject()

    def test_digest_and_summary(self):
        self.doc["summary"]["metered"]["programs"] += 1
        self.reject()
        self.doc["summary"] = board.summarise(self.rows)
        for digest in ("source_sha256", "sierra_sha256"):
            saved = self.rows[1].pop(digest)
            self.reject()
            self.rows[1][digest] = saved

    def test_complete_arms_and_matching_observations(self):
        arms = self.rows[1]["arms"]
        for k in tuple(arms):
            saved = arms.pop(k)
            self.reject()
            arms[k] = saved | {"status": "error"}
            self.reject()
            arms[k] = saved
        for key, value in (("gas_consumed", 9), ("gas_counter", 91), ("steps", 11), ("steps", 0),
                           ("memory_holes", 2), ("bytecode_len", 9), ("builtins", {"range_check_builtin": 1}),
                           ("status", "panic"), ("values", ["8"])):
            arms["hairy_strict"] = arms["upstream"] | {key: value}
            self.reject()

    def test_cairo0_variants(self):
        row = self.rows[0]
        row["cairo0_best"] = "other"
        self.reject()
        row["cairo0_best"] = "best"
        row["cairo0_variants"]["other"] = 9
        self.reject()
        del row["cairo0_variants"]["other"]
        self.reject()

    def test_standalone(self):
        row = self.rows[0]
        row["arms"]["standalone"]["memory_holes"] = 1
        self.reject()
        row["memory_profile"]["standalone_holes"] = 1
        self.doc["summary"] = board.summarise(self.rows)
        self.reject()
        del row["arms"]["standalone"]
        self.reject()

    def test_checker_verdict(self):
        def result(code=0, path="proof", stage="casm-o2", error=""):
            return CompletedProcess([], code, f"{path}: accepted: {stage}, 1 loop", error)
        self.assertTrue(board.verdict(result(), "proof", "casm-o2").startswith("accepted:"))
        for proc in (result(path="old-proof"), result(stage="o1-loop"), result(code=1),
                     result(error="proof: rejected: stale"), result(code=1, error="other")):
            with self.assertRaises(SystemExit):
                board.verdict(proc, "proof", "casm-o2")
        rejection = CompletedProcess([], 1, "", "proof: rejected: no loop")
        self.assertEqual(board.verdict(rejection, "proof", "casm-o2"), "rejected: no loop")


if __name__ == "__main__":
    unittest.main()
