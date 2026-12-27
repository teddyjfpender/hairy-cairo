"""Ensure a green regression floor cannot substitute for checked evidence."""
from hashlib import sha256
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from unittest import TestCase, main

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_readiness as report  # noqa: E402


class Readiness(TestCase):
    def test_lir_receipt_binds_intermediate_profile_and_statement_count(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)

            def artifact(name, data):
                encoded = json.dumps(data).encode()
                (root / name).write_bytes(encoded)
                return sha256(encoded).hexdigest()

            version = "2.22.0"
            target = {"upstream": "cairo-lang-" + version, "metered": True}
            sierra = {"funcs": [{}], "statements": [{"Return": []}]}
            digest = artifact("native.json", sierra)
            lir_hash = artifact("lir.json", {**target, "format": "hc-lir/placed/v1",
                                             "functions": [{"blocks": [{}]}]})
            binding = {"sierra_sha256": digest, "lir_sha256": lir_hash}
            witness = artifact("lir-cert.json", {
                **target, **binding, "format": "hc-cert/lir-sierra/v1", "functions": [{}],
            })
            receipt = {"format": "hc-check/lir-sierra/v1", **binding, **target,
                       "certificate_sha256": witness, "functions": 1, "blocks": 1, "statements": 1,
                       "fragment": "linear-blocks-v1",
                       "theorem": "HairyCairoChecker.LirSierra.backward",
                       "composition": "HairyCairoChecker.LirSierra.check_sound_typed"}

            def check(common=digest):
                return report.native_evidence.checked_lir(root, version, "metered", sierra, common)

            path = "lir-receipt.json"
            encoded = artifact(path, receipt)
            self.assertEqual(check(), {"receipt": receipt, "receipt_sha256": encoded})
            with self.assertRaisesRegex(ValueError, "Lowered receipt"):
                check("substituted")
            for k, v in [("sierra_sha256", "stale"), ("lir_sha256", "stale"), ("certificate_sha256", "stale"),
                         ("theorem", ""), ("composition", ""), ("upstream", "cairo-lang-2.21.0"),
                         ("functions", 2), ("blocks", True), ("statements", 1.0), ("metered", 1), ("extra", 0)]:
                artifact(path, {**receipt, k: v})
                with self.subTest(key=k), self.assertRaisesRegex(ValueError, "Lowered receipt"):
                    check()
            (root / path).write_text('{"metered": true,' + json.dumps(receipt)[1:])
            with self.assertRaisesRegex(ValueError, "duplicate"):
                check()
            artifact(path, receipt)
            with (root / "native.json").open("ab") as output:
                output.write(b" ")
            with self.assertRaisesRegex(ValueError, "witness"):
                check()

    def test_transition_requires_same_inputs_and_all_probes(self):
        native = {"native_sha256": "a", "reference_sha256": "b",
                  "samples": [{"inputs": [], "status": "success", "values": ["42"]}]}
        answer = ["success", ["42"], 0]
        probes = [{"budget": i, "native": answer if i else ["panic", ["2"], 0],
                   "reference": answer} for i in range(3)]
        row = {"native_sierra_sha256": "a", "sierra_sha256": "b", "native": 1,
               "reference": 0, "budgets": [0, 1, 2], "changed_status_or_values": [0],
               "changed_gas": [], "observations": probes}
        report.check_transition("toy", row, native)
        for key, value in [("native_sierra_sha256", "b"), ("sierra_sha256", "a"),
                           ("budgets", [1, 2]), ("native", True), ("reference", -1),
                           ("changed_gas", [3]), ("changed_status_or_values", [0, 0]),
                           ("changed_status_or_values", []), ("changed_status_or_values", [False]),
                           ("observations", None), ("observations", probes[:-1]),
                           ("observations", probes[::-1])]:
            with self.subTest(key=key), self.assertRaises(ValueError):
                report.check_transition("toy", {**row, key: value}, native)
        for observation in (answer, ["entry-refusal", ["42"], None], ["panic", ["2"], 1],
                            ["panic", ["2"], False], ["panic", [2], 0], ["unknown", [], 0]):
            altered = [{**probes[0], "native": observation}, *probes[1:]]
            with self.subTest(observation=observation), self.assertRaises(ValueError):
                report.check_transition("toy", {**row, "observations": altered}, native)

    def test_proof_input_and_publication_are_bound(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            source = root / "corpus" / "toy" / "program.sierra.json"
            source.parent.mkdir(parents=True)
            source.write_text(json.dumps({"statements": [{"Return": []}],
                                          "libfunc_declarations": [], "funcs": []}))
            digest = sha256(source.read_bytes()).hexdigest()
            (root / "registry-floor.json").write_text(json.dumps(
                {"toy": {"sha256": digest, "unproved": []}}))
            data = report.proof_gaps.report(root)
            receipt = {"scope": "complete", "mode": "metered", "kernel": True,
                       "format": "hc-check/sierra-casm/v1", "proof_scopes": {"allocation": 1},
                       "sierra_sha256": digest}
            data["receipts"] = {"toy": receipt}
            with self.assertRaisesRegex(ValueError, "regression floor"):
                report.checked_proofs(data, root / "corpus")
            data["basis"] = "checked-certificates"
            report.checked_proofs(data, root / "corpus")
            for key, value in [("scope", "partial"), ("mode", "unmetered"), ("kernel", 1),
                               ("sierra_sha256", "stale"), ("proof_scopes", {"bad": -1})]:
                bad = {**data, "receipts": {"toy": {**receipt, key: value}}}
                with self.subTest(key=key), self.assertRaises(ValueError):
                    report.checked_proofs(bad, root / "corpus")
            for patch in [{"receipts": {}}, {"complete": 0}, {"by_operation": {"drop": 1}}]:
                with self.subTest(patch=patch), self.assertRaises(ValueError):
                    report.checked_proofs({**data, **patch}, root / "corpus")

    def test_optimizer_must_replay_both_frontends(self):
        with self.assertRaisesRegex(ValueError, "replay inventory"):
            report.optimized_cases({}, {})

    def test_optimizer_replays_the_same_programs(self):
        def program(number, name="t", target="Fallthrough"):
            return {"type_declarations": [{"id": {"id": number, "debug_name": name}, "long_id": {}}],
                    "libfunc_declarations": [], "statements": [{"Invocation": {"branches": [{"target": target}]}}],
                    "funcs": [{"id": {"id": number + 1}, "signature": {"param_types": [{"id": number}]}}]}

        same = report.renumbered(program(7))
        self.assertEqual(same, report.renumbered(program(500)))
        self.assertNotEqual(same, report.renumbered(program(7, name="u")))
        self.assertNotEqual(same, report.renumbered(program(7, target={"Statement": 3})))
        names = [("o1/", n) for n in report.LOOPS] + [("corpus/", n) for n in report.QUICK]
        programs = {place + n: {"unmetered": {"native_sha256": "a", "reference_sha256": "b", "scope": "complete",
                                              "reference_renumbered_sha256": same}} for place, n in names}
        row = {"format": "hc-offchain/v1", "gas": False, "sierra_sha256": "a", "renumbered_sha256": same,
               "lowering": {"base": "complete"}}
        rows = {f"{side}/{n}": dict(row) for side in ("native", "upstream") for _, n in names}
        self.assertEqual(report.optimized_cases(rows, programs), [])
        for side, key in (("native", "sierra_sha256"), ("upstream", "renumbered_sha256")):
            bad = {**rows, f"{side}/blake_blocks": {**row, key: "other"}}
            with self.subTest(side=side), self.assertRaisesRegex(ValueError, "different Sierra"):
                report.optimized_cases(bad, programs)


if __name__ == "__main__":
    main()
