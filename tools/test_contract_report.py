"""Refusals of tools/check_contracts.py that need no VM: forged segment tables,
forged memory, verdicts of one execution, and reports the release gate must
not use as evidence.

Usage: python3 -I tools/test_contract_report.py
"""

from copy import deepcopy
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_contracts as cc  # noqa: E402

AIR_PASS = dict.fromkeys(["cheatcodes", "final_stack", "secure_runner", "builtin_recompute", "segment_table",
                          "qualify", "artifact_binding", "cost_table"], "pass")


def store():
    """Program, execution, Bitwise (the last OR never written), RangeCheck96."""
    return {
        "builtins": [["bitwise", 2], ["range_check96", 3]],
        "cells": [[0, 0, "5"], [0, 1, "6"], [1, 0, [2, 5]],
                  *([2, i, v] for i, v in enumerate(["12", "10", "8", "6", "14", "1", "1", "1", "0"])),
                  [3, 0, "7"]],
    }


class Tables(unittest.TestCase):
    def test_layout_uses_whole_instances(self):
        table, memory = cc.derive(store())
        self.assertEqual(table, {"Bitwise": {"base": 4, "rows": 2}, "RangeCheck96": {"base": 14, "rows": 1}})
        # The pointer to bitwise + 5, the unwritten cell, and the next segment after it.
        self.assertEqual(memory, ["0", "5", "6", "9", "12", "10", "8", "6", "14", "1", "1", "1", "0", "0", "7"])
        repeated = store()
        repeated["cells"].append([3, 0, "8"])
        with self.assertRaises(cc.Failed):
            cc.derive(repeated)

    def test_forged_tables_are_refused(self):
        table, _ = cc.derive(store())
        self.assertIsNone(cc.table_defect(deepcopy(table), table))
        forged = cc.forged_tables(table)
        self.assertEqual(set(forged), {"omitted-kind", "dropped-row", "added-row", "shifted-base", "swapped-kinds"})
        forged.update({
            "empty": {}, "extra-kind": dict(table, Pedersen={"base": 1, "rows": 1}), "not-a-table": None,
            "extra-field": dict(table, Bitwise=dict(table["Bitwise"], note=0)),
            "missing-field": dict(table, Bitwise={"base": 4}),
        })
        for name, bad in forged.items():
            with self.subTest(name=name):
                self.assertIsNotNone(cc.table_defect(bad, table))

    def test_forged_memory_is_refused(self):
        _, memory = cc.derive(store())
        self.assertIsNone(cc.memory_defect(list(memory), memory))
        self.assertIsNone(cc.memory_defect(memory + ["0"], memory), "a reserved, unwritten tail")
        for bad in (memory[:-1], memory + ["1"], ["1"] + memory[1:], memory[:6] + ["9"] + memory[7:], []):
            with self.subTest(bad=bad):
                self.assertIsNotNone(cc.memory_defect(bad, memory))

    def test_lean_answers_must_be_about_this_run(self):
        table, _ = cc.derive(store())
        builtins = {"bitwise": {}, "range_check96": {}}
        good = {"bitwise": {"valid": True, "rows": 2, "extent": 9},
                "range_check96": {"valid": True, "rows": 1, "extent": 1}}
        self.assertEqual(cc.lean_verdicts(good, table, builtins)["status"], "pass")
        for bad in ({"error": "write"}, {}, {"poseidon": good["bitwise"]}, {"bitwise": good["bitwise"]},
                    dict(good, bitwise=dict(good["bitwise"], valid=False)),
                    dict(good, bitwise=dict(good["bitwise"], rows=1))):
            with self.subTest(bad=bad):
                self.assertEqual(cc.lean_verdicts(bad, table, builtins)["status"], "fail")


class Reports(unittest.TestCase):
    def setUp(self):
        self.policy = cc.trust_policy.load()
        uses = {"air.bitwise": 1, "starknet_os.program_tail": 1}
        backend = {"sierra_sha256": "1" * 64, "casm_sha256": "2" * 64}
        self.coverage = {"checker_sha256": "c" * 64, "profiles": {cc.VERSION: {
            "manifest_sha256": "d" * 64, "cases": [{"case": "mix", "operations": {
                route: {"assumed_contracts": uses, "backend": backend} for route in ("reference", "native")}}]}}}
        self.record = {
            "case": "mix", "route": "reference", "uses": sorted([*uses, cc.MODEL]), **backend,
            "profile": "production", "result": ["success", []], "result_ok": True, "checks": dict(AIR_PASS),
            "skips": {}, "segments": {"Bitwise": {"base": 1, "rows": 1}},
            "engines": {cc.LEAN_DIFF: {"status": "pass"}, cc.LEAN_RUN: {"skip": "hints"},
                        cc.OCAML: {"skip": "engine-unavailable"}}}
        self.records = [self.record, dict(deepcopy(self.record), route="native")]

    def verdict(self, ident, edit=lambda r: None):
        record = deepcopy(self.record)
        edit(record)
        return cc.verdict(record, ident, cc.ID_CHECKS[ident])

    def test_verdicts(self):
        for ident in ("air.bitwise", cc.MODEL, "starknet_os.program_tail"):
            self.assertEqual(self.verdict(ident), ("pass", ""))
        # A run that never reaches the builtin, or lacks the pinned model, is not a pass.
        self.assertEqual(self.verdict("air.add_mod"), ("skip", "not-exercised"))
        self.assertEqual(self.verdict(cc.MODEL, lambda r: r["segments"].clear()), ("skip", "not-exercised"))
        for ident in ("air.bitwise", cc.MODEL):
            self.assertEqual(self.verdict(ident, lambda r: r["engines"].update(
                {cc.LEAN_DIFF: {"skip": "engine-unavailable"}})), ("skip", "engine-unavailable"))
        failures = [
            lambda r: r.update(result_ok=False), lambda r: r.update(error="step limit"),
            lambda r: r["checks"].update(cheatcodes="fail"), lambda r: r["checks"].pop("cheatcodes"),
            lambda r: r["engines"].update({cc.LEAN_DIFF: {"status": "fail"}}),
            lambda r: r["engines"].update({cc.OCAML: {"status": "fail"}}),
            *(lambda r, c=c: r["checks"].update({c: "fail"}) for c in cc.ID_CHECKS[cc.MODEL])]
        for number, edit in enumerate(failures):
            with self.subTest(number=number):
                self.assertEqual(self.verdict(cc.MODEL, edit)[0], "fail")

        def unchecked(record):
            del record["checks"]["qualify"]
            record["skips"]["qualify"] = "image-limit"
        self.assertEqual(self.verdict(cc.MODEL, unchecked), ("skip", "image-limit"))
        self.assertEqual(self.verdict(cc.MODEL, lambda r: r["checks"].pop("qualify"))[0], "fail")

    def report(self, records=None):
        records = self.records if records is None else records
        contracts, engines, rows = cc.aggregate(records, self.policy)
        report = {
            "format": cc.FORMAT, "version": cc.VERSION, "scope": cc.SCOPE, "claim": cc.CLAIM, "subset": None,
            "corpus_manifest_sha256": "d" * 64, "engines": engines, "contracts": contracts, "rows": rows,
            "tools": {"checker_sha256": "c" * 64, "checks_source_sha256": cc.digest(cc.CHECKS_SOURCE),
                      "driver_sha256": cc.digest(Path(cc.__file__))},
            "controls": dict.fromkeys(cc.REQUIRED_CONTROLS | cc.LEAN_CONTROLS, True),
            "executions": records}
        # As written to and read from disk: keys come back sorted.
        return json.loads(json.dumps(report, sort_keys=True))

    def test_a_matching_report_is_usable(self):
        self.assertEqual(cc.review(self.report(), self.coverage, self.policy), [])

    def test_unusable_reports(self):
        edits = {
            "subset": lambda p: p.update(subset=["mix"]),
            "scope": lambda p: p.update(scope="all-runs"),
            "claim": lambda p: p.update(claim="Proved for all runs."),
            "manifest": lambda p: p.update(corpus_manifest_sha256="0" * 64),
            "checker": lambda p: p["tools"].update(checker_sha256="0" * 64),
            "checks": lambda p: p["tools"].update(checks_source_sha256="0" * 64),
            "driver": lambda p: p["tools"].update(driver_sha256="0" * 64),
            "summary": lambda p: p["contracts"]["air.bitwise"].update(passed=9, programs=9),
            "hidden failure": lambda p: p["executions"][0]["checks"].update(qualify="fail"),
            "engine": lambda p: p["engines"][cc.LEAN_DIFF].update(failed=1),
            "refused control": lambda p: p["controls"].update({"table-refuses-omitted-kind": False}),
            "missing control": lambda p: p["controls"].pop("table-refuses-dropped-row"),
            "missing model control": lambda p: p["controls"].pop("cairo-vm-lean-refuses-wrong-Pedersen"),
            "no executions": lambda p: p.pop("executions"),
        }
        for name, edit in edits.items():
            with self.subTest(name=name):
                report = deepcopy(self.report())
                edit(report)
                self.assertTrue(cc.review(report, self.coverage, self.policy))
        # Consistent summaries of the wrong executions.
        other = deepcopy(self.records)
        other[0]["casm_sha256"] = "9" * 64
        fewer = deepcopy(self.records)
        fewer[0]["uses"] = ["starknet_os.program_tail"]
        for name, records in {"missing route": self.records[:1], "repeated": self.records + self.records[:1],
                              "other artifact": other, "hidden use": fewer}.items():
            with self.subTest(name=name):
                self.assertTrue(cc.review(self.report(records), self.coverage, self.policy))

    def test_vacuous_contracts_are_not_qualifiable(self):
        contracts = self.report()["contracts"]
        for ident in ("starknet_os.syscall_io", "host.cheatcode"):
            self.assertIs(contracts[ident]["qualifiable"], False)
        self.assertEqual({e["scope"] for e in contracts.values()}, {"tested-runs"})


if __name__ == "__main__":
    unittest.main()
