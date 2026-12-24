"""Refusals of tools/check_contracts.py that need no VM: forged segment tables,
forged memory, verdicts of one execution, and reports the release gate must
not use as evidence.

Usage: python3 -I tools/test_contract_report.py
"""

from copy import deepcopy
import json
from pathlib import Path
import re
import sys
import tempfile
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
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.o2_run = Path(folder.name) / "o2-run"
        self.o2_run.write_bytes(b"runner")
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
                      "driver_sha256": cc.digest(Path(cc.__file__)), "o2_run_sha256": cc.digest(self.o2_run)},
            "controls": dict.fromkeys(cc.REQUIRED_CONTROLS | cc.LEAN_CONTROLS, True),
            "executions": records}
        # As written to and read from disk: keys come back sorted.
        return json.loads(json.dumps(report, sort_keys=True))

    def test_a_matching_report_is_usable(self):
        self.assertEqual(cc.review(self.report(), self.coverage, self.policy, self.o2_run), [])

    def test_the_runner_binary_is_part_of_the_evidence(self):
        report = self.report()
        for binary in (None, self.o2_run.with_name("absent")):
            self.assertEqual(cc.review(report, self.coverage, self.policy, binary),
                             ["no o2-run binary to compare with (--o2-run)"])
        self.o2_run.write_bytes(b"rebuilt runner")
        self.assertEqual(cc.review(report, self.coverage, self.policy, self.o2_run), ["checked with another o2-run"])
        recipe = (cc.ROOT / "Makefile").read_text(encoding="utf-8").split("\nproduction-preflight:", 1)[1]
        self.assertIn("--o2-run $(RUNNERS)/release/o2-run", recipe.split("\n\n", 1)[0])

    def test_unusable_reports(self):
        edits = {
            "subset": lambda p: p.update(subset=["mix"]),
            "scope": lambda p: p.update(scope="all-runs"),
            "claim": lambda p: p.update(claim="Proved for all runs."),
            "manifest": lambda p: p.update(corpus_manifest_sha256="0" * 64),
            "checker": lambda p: p["tools"].update(checker_sha256="0" * 64),
            "checks": lambda p: p["tools"].update(checks_source_sha256="0" * 64),
            "driver": lambda p: p["tools"].update(driver_sha256="0" * 64),
            "runner": lambda p: p["tools"].update(o2_run_sha256="0" * 64),
            "missing runner": lambda p: p["tools"].pop("o2_run_sha256"),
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
                self.assertTrue(cc.review(report, self.coverage, self.policy, self.o2_run))
        # Consistent summaries of the wrong executions.
        other = deepcopy(self.records)
        other[0]["casm_sha256"] = "9" * 64
        fewer = deepcopy(self.records)
        fewer[0]["uses"] = ["starknet_os.program_tail"]
        for name, records in {"missing route": self.records[:1], "repeated": self.records + self.records[:1],
                              "other artifact": other, "hidden use": fewer}.items():
            with self.subTest(name=name):
                self.assertTrue(cc.review(self.report(records), self.coverage, self.policy, self.o2_run))

    def test_ids_without_a_run_check_are_listed_and_never_pass(self):
        self.assertFalse(cc.UNCHECKED & set(cc.ID_CHECKS))
        records = deepcopy(self.records)
        for record in records:
            record["uses"] = sorted([*record["uses"], *cc.UNCHECKED])
        contracts = self.report(records)["contracts"]
        for ident in cc.UNCHECKED:
            entry = contracts[ident]
            self.assertEqual((entry["programs"], entry["passed"], entry["skipped"], entry["unexplained_skips"]),
                             (2, 0, 2, 0))
            self.assertFalse(cc.trust_policy.runtime_ok(ident, {"contracts": contracts}))
            # Even a route change with valid evidence cannot qualify it.
            forged = deepcopy(self.policy)
            path = "tools/check_contracts.py"
            next(c for c in forged["contracts"] if c["id"] == ident).update(production=True, route="runtime-checked", evidence=[
                dict(repo="hairy-cairo", rev="worktree", file=path, sha256=cc.digest(cc.ROOT / path), check="x")])
            self.assertNotIn(ident, cc.trust_policy.qualified(
                cc.trust_policy.validate(forged), {"contracts": contracts}))
        # A declared id in neither list is an error, not a silent omission.
        unlisted = deepcopy(self.policy)
        unlisted["contracts"].append(dict(unlisted["contracts"][-1], id="runtime.new"))
        with self.assertRaises(ValueError):
            cc.aggregate(self.records, unlisted)
        self.assertTrue(cc.review(self.report(), self.coverage, unlisted, self.o2_run))

    def test_the_documented_evidence_levels_match_the_driver(self):
        text = (cc.ROOT / "docs/spec/02-trust-base.md").read_text(encoding="utf-8")
        section = text.split("#### Evidence level of each id", 1)[1].split("**Cross-branch mirrors.**", 1)[0]
        rows = [[cell.strip() for cell in line.strip("|").split(" | ")]
                for line in section.splitlines() if line.startswith("| `")]
        table = {row[0].strip("| `"): row for row in rows}
        declared = {c["id"]: c for c in self.policy["contracts"]}
        self.assertEqual(len(table), len(rows))
        self.assertEqual(set(table), set(declared) | set(self.policy["models"]))
        for ident, row in table.items():
            with self.subTest(ident=ident):
                self.assertEqual(len(row), 5)
                self.assertEqual(row[2] == "none", ident in cc.UNCHECKED)
                if ident in cc.AIR:
                    self.assertTrue(row[2].startswith("as the model premise"))
                elif ident not in cc.UNCHECKED:
                    for check in cc.ID_CHECKS[ident]:
                        self.assertIn(f"`{check}`", row[2])
                if ident in declared and declared[ident]["route"] not in cc.trust_policy.QUALIFYING:
                    self.assertRegex(row[4], "^(no|never)")
                self.assertEqual(row[4].startswith("never"), ident in cc.trust_policy.NOT_MODELLED)

    def test_no_document_defers_to_an_unmerged_branch(self):
        """The contracts live here now, and only empty dictionary segments may share a start."""
        for name in ("spec/HairyCairoSpec/Trust", "spec/HairyCairoSpec/Gas", "checker/HairyCairoChecker/Trust",
                     "docs/spec/02-trust-base.md"):
            path = cc.ROOT / name
            for file in sorted(path.rglob("*.lean")) if path.is_dir() else [path]:
                text = " ".join(file.read_text(encoding="utf-8").split())
                with self.subTest(file=file.name):
                    self.assertEqual(re.findall(r"(?i)gas branch|codex/|counters and distinct starts", text), [])

    def test_dictionary_ids_have_run_checks_but_do_not_qualify(self):
        records = deepcopy(self.records)
        for record in records:
            record["uses"] = sorted([*record["uses"], "runtime.segment_arena", "runtime.dict_squash"])
            record["checks"].update(dictionary_arena="pass", dictionary_squash="pass", segments_disjoint="pass")
        records[1]["checks"]["dictionary_squash"] = "fail"
        records[1]["checks"]["dictionary_arena"] = "not-applicable"
        contracts = self.report(records)["contracts"]
        arena, squash = contracts["runtime.segment_arena"], contracts["runtime.dict_squash"]
        self.assertEqual((arena["passed"], arena["skipped"], arena["skips"]), (1, 1, ["mix/native: not-exercised"]))
        self.assertEqual((squash["passed"], squash["failed"]), (1, 1))
        self.assertFalse(arena["qualifiable"] or squash["qualifiable"])

    def test_the_empty_dictionary_control(self):
        checks = ("artifact_binding", "dictionary_arena", "dictionary_squash", "segments_disjoint")
        good = {"status": "success", "values": ["5"], "checks": [{"id": c, "status": "pass"} for c in checks],
                "dictionaries": {"allocations": 4, "squashes": 4, "empty": 3, "shared_starts": 3}}
        self.assertTrue(cc.empties_accepted(good))
        # Without repeated starts the program no longer tests the layout.
        for bad in (None, dict(good, dictionaries=dict(good["dictionaries"], shared_starts=0)),
                    dict(good, values=["4"]), dict(good, checks=good["checks"][:-1]),
                    dict(good, checks=[*good["checks"], {"id": "dictionary_arena", "status": "fail"}])):
            with self.subTest(bad=bad):
                self.assertFalse(cc.empties_accepted(bad))
        self.assertIn("empty-dictionaries-accepted", cc.REQUIRED_CONTROLS)

    def test_vacuous_contracts_are_not_qualifiable(self):
        contracts = self.report()["contracts"]
        for ident in ("starknet_os.syscall_io", "host.cheatcode"):
            self.assertIs(contracts[ident]["qualifiable"], False)
        self.assertEqual({e["scope"] for e in contracts.values()}, {"tested-runs"})


if __name__ == "__main__":
    unittest.main()
