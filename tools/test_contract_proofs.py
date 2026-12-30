"""Check the consistency of the recorded opt-in proofs, without granting any live claim.

test_metered_class.py runs the separate cold-build check on each original pair.
"""
from copy import deepcopy
from pathlib import Path
import os
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import lean_execution as machine  # noqa: E402
import metered_instance as instance  # noqa: E402
import metered_scenarios as scenarios  # noqa: E402
from _common import REPO, sha256_file  # noqa: E402
from check_class_binding import Rejected, canonical, decode, digest  # noqa: E402
from check_contract_vm import COUNTER, MINIMAL, VM_PIN  # noqa: E402
from contract_coverage import RECORD, REQUIRED, coverage, proof_inputs  # noqa: E402


class PrivateBuild(unittest.TestCase):
    def test_vm_graph_refuses_cycles_missing_dependencies_and_zero_workers(self):
        for graph, jobs in [({"a": ["b"], "b": ["a"]}, 2), ({"a": ["missing"]}, 3), ({"a": []}, 0)]:
            with self.subTest(graph=graph, jobs=jobs), self.assertRaises(ValueError):
                machine.build_graph(graph, lambda _: self.fail("invalid graph reached Lean"), jobs)

    def test_vm_closure_checks_source_drift_and_stops_on_timeout(self):
        with tempfile.TemporaryDirectory() as folder, patch.dict(os.environ, HC_CHECK_JOBS="1"):
            root = Path(folder)
            obj = root / "upstream/formal-proofs/Stwo/.lake/build/lib/lean/Verification/Semantics/Cpu.olean"
            obj.parent.mkdir(parents=True)
            obj.touch()
            (root / "lake-manifest.json").write_text('{"packages":[]}')
            (root / "lakefile.lean").touch()
            (root / "lean-toolchain").write_text("test")
            (root / "CairoVM").mkdir()
            roots = ("CairoVM.Consumer", "CairoVM.Other")
            base = root / "CairoVM/Base.lean"
            base.touch()
            (root / "CairoVM/Consumer.lean").write_text("import CairoVM.Base\n")
            (root / "CairoVM/Other.lean").touch()
            pin = machine.sources(root, roots)[1]
            with patch.object(machine.subprocess, "check_output", return_value=machine.VERIFICATION), \
                    patch.object(machine.subprocess, "run") as run:
                run.side_effect = subprocess.TimeoutExpired("lean", 900)
                with self.assertRaises(subprocess.TimeoutExpired):
                    machine.prepare(root, root / "out", roots, pin)
                self.assertEqual(run.call_count, 1)
                self.assertEqual(run.call_args.kwargs["timeout"], 900)
                self.assertEqual(run.call_args.args[0][-1], Path("CairoVM/Base.lean"))

                def compile_one(argv, **_):
                    if argv[-1].name == "Consumer.lean":
                        base.write_text("-- changed while compiling")
                    return subprocess.CompletedProcess(argv, 0, stdout="")

                run.side_effect = compile_one
                with self.assertRaisesRegex(ValueError, "sources changed during build"):
                    machine.prepare(root, root / "out", roots, pin)

    def test_serial_timeout_does_not_drain_the_unstarted_branches(self):
        files = {f"MeteredBranch{i}": b"" for i in range(10)}
        files["MeteredResult"] = b"import MeteredBranch0\n"
        timeout = subprocess.TimeoutExpired(["lean"], 900)
        with patch.dict(os.environ, HC_CHECK_JOBS="1"), \
                patch.object(instance, "compile_module", side_effect=timeout) as compile_one:
            with self.assertRaises(subprocess.TimeoutExpired):
                instance.compile_closure(None, {}, None, files)
        self.assertEqual(compile_one.call_count, 1)
        self.assertEqual(compile_one.call_args.args[3], "MeteredBranch0")

    def test_ready_queue_retains_every_branch(self):
        files = {f"MeteredBranch{i}": b"" for i in range(13)}
        files["MeteredResult"] = b"".join(f"import {k}\n".encode() for k in files)
        for workers in ("1", "2", "3", "8"):
            with self.subTest(workers=workers), patch.dict(os.environ, HC_CHECK_JOBS=workers), \
                    patch.object(instance, "compile_module") as compile_one:
                instance.compile_closure(None, {}, None, files)
                names = [call.args[3] for call in compile_one.call_args_list]
                self.assertCountEqual(names, files.keys())
                self.assertEqual(names[-1], "MeteredResult")

    def test_closure_orders_dependencies_and_fails_closed(self):
        files = {"MeteredConsumer": b"import MeteredLeft\nimport MeteredRight\n",
                 "MeteredLeft": b"import MeteredBase\n", "MeteredRight": b"import MeteredBase\n",
                 "MeteredBase": b""}
        done = []

        def record(lean, env, work, name, source):
            self.assertIs(source, files[name])
            self.assertTrue(set(instance.imports(source)) <= set(done))
            done.append(name)

        with patch.object(instance, "compile_module", side_effect=record):
            with self.assertRaises(Rejected):
                instance.compile_closure(None, {}, None, {"MeteredLeft": files["MeteredLeft"]})
            self.assertEqual(done, [])
            instance.compile_closure(None, {}, None, files)
        self.assertEqual((done[0], done[-1]), ("MeteredBase", "MeteredConsumer"))
        self.assertCountEqual(done, files.keys())
        with patch.object(instance, "compile_module", side_effect=Rejected("broken source")) as broken:
            with self.assertRaisesRegex(Rejected, "broken source"):
                instance.compile_closure(None, {}, None, files)
        self.assertEqual(broken.call_count, 1)


class CounterInputs(unittest.TestCase):
    def test_typed_calls_only(self):
        action = dict(entry="increase_counter", budget=str(2**64-1), caller="0",
                      step_limit=0, calldata=[str(2**128-1)])
        job = dict(address=str(2**251-1), counter="0", other="0", calls=[action])
        self.assertEqual(scenarios.scenarios(canonical([job])), [job])
        for extra in (dict(budget=str(2**64)), dict(caller="00"), dict(entry="run"),
                      dict(calldata=[]), dict(calldata=[str(2**128)]), dict(step_limit=True),
                      dict(step_limit=-1), dict(witness={}), dict(calldata=[1])):
            with self.subTest(extra=extra), self.assertRaises(Rejected):
                scenarios.scenarios(canonical([{**job, "calls": [{**action, **extra}]}]))
        for jobs in ([], [job]*9, [dict(job, address=str(2**251))], [dict(job, other="-1")],
                     [dict(job, counter=str(2**128))], [dict(job, calls=[])],
                     [dict(job, calls=[action]*17)]*2, [dict(job, result="success")]):
            with self.assertRaises(Rejected):
                scenarios.scenarios(canonical(jobs))
        for raw in (b'[{"calls":[],"calls":[]}]', b" "*65537):
            with self.assertRaises(Rejected):
                scenarios.scenarios(raw)


class ScopedProofs(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.inventory = decode(RECORD.read_bytes())
        records = REPO / "conformance"
        cls.base = decode((records / "contract-checks.json").read_bytes())
        cls.stages = {name: decode((records / f"contract-{tag}.json").read_bytes())
                      for name, tag in ((MINIMAL, "minimal"), (COUNTER, "getter"))}

    def combined(self):
        """Use each opt-in record on its exact class, never on other entries."""
        evidence = deepcopy(self.base["checks"])
        for name, record in self.stages.items():
            facts = evidence[name]
            facts["class_receipt"] = deepcopy(record["receipt"])
            facts["class_checks"]["contract-class"]["status"] = record["statuses"]["contract-class"]
        return evidence

    def test_provenance(self):
        self.assertEqual(self.base["inventory_sha256"], sha256_file(RECORD))
        for name, record in self.stages.items():
            receipt = record["receipt"]
            self.assertEqual(record["name"], name)
            self.assertEqual(receipt["vm_source_sha256"], VM_PIN)
            self.assertEqual(record["compiled_sha256"], self.inventory["classes"][name]["identity"]["compiled_sha256"])
            self.assertEqual(receipt["sha256"], proof_inputs(self.base["checks"][name]["sha256"]))
            self.assertEqual(record["statuses"]["contract-entry"], "accepted")
            self.assertEqual(record["statuses"]["contract-class"], "accepted")
            self.assertEqual(set(record["claims"]), {"sierra-to-casm", "contract-entry", "contract-class"} |
                             ({"typed-family"} if name == MINIMAL else set()))
            self.assertEqual(receipt["together"], "")
            for kind in REQUIRED[:2]:
                expected = "accepted" if (kind == "sierra-casm-outcomes" and name == MINIMAL) else "refused"
                self.assertEqual(record["statuses"][kind], expected)
                self.assertEqual(self.base["checks"][name]["class_checks"][kind]["status"], expected)
            covered = [r for r in receipt["entries"] if not r["reason"]]
            self.assertEqual(len(covered), 1 if name == MINIMAL else 4)
            [proved] = [r for r in covered if r["offset"] == 0]
            self.assertEqual(proved["kind"] + ":" + proved["selector"], record["selected"])
            theorems = receipt["proof"]["theorems"]
            for axioms in theorems.values():
                self.assertLessEqual(set(axioms), instance.AXIOMS)
            for entry in covered:
                self.assertIn(entry["theorem"], theorems)
            self.assertIn(receipt["history"]["theorem"], theorems)
            self.assertIn(receipt["theorem"], theorems)
            sources = receipt["proof"]["source_sha256"]
            files = {k.removesuffix(".lean"): v for k, v in sources.items() if k != "CheckedClass.lean"}
            pin = instance.COUNTER_PIN if name == COUNTER else instance.MINIMAL_PIN
            self.assertEqual(digest(canonical(files)), pin)
            for module, expected in files.items():
                path = instance.TOOLS / f"{module}.lean"
                self.assertEqual(sha256_file(path), expected)

    def test_separate_counts(self):
        self.assertEqual(coverage(self.inventory, self.base["checks"])["scoped_vm_entry_theorems"], 0)
        totals = coverage(self.inventory, self.combined())
        self.assertEqual(totals, {"classes": 17, "entries": 116, "scoped_vm_entry_theorems": 5,
                                  "contract-class": 2, "sierra-casm-typed": 0, "sierra-casm-outcomes": 1,
                                  "all_three_classes": 0, "entries_in_those_classes": 0,
                                  "source_classes": 0, "deployed_classes": 0, "named_properties": 0})

    def test_no_stale_or_duplicate_entry_credit(self):
        for change in ("inputs", "dispatch", "stale", "extra", "method", "repeat", "theorem"):
            facts = self.combined()
            receipt = facts[MINIMAL]["class_receipt"]
            entry = receipt["entries"][0]
            if change == "inputs":
                receipt["sha256"] = proof_inputs(facts[COUNTER]["sha256"])
            elif change == "dispatch":
                del facts[MINIMAL]["sha256"]["class-entries.json"]
            elif change == "stale":
                facts[MINIMAL]["sha256"]["class-entries.json"] = "0" * 64
            elif change == "extra":
                receipt["sha256"]["class-entries.json"] = facts[MINIMAL]["sha256"]["class-entries.json"]
            elif change == "method":
                entry["offset"] += 1
            elif change == "repeat":
                receipt["entries"].append(entry)
            else:
                entry["theorem"] = "unproved"
            with self.assertRaises(Rejected):
                coverage(self.inventory, facts)


if __name__ == "__main__":
    unittest.main()
