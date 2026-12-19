"""Check the final coverage decision independently of compiler availability."""
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_release_coverage as gate  # noqa: E402


class Qualification(unittest.TestCase):
    def setUp(self):
        self.checker = Path(__file__)
        self.report = dict(format="hc-automatic-coverage/v1", mode="metered", production=False,
                           checker_sha256=gate.auto.digest(self.checker), profiles={})
        case = "boolean_ops"
        libfunc = {"id": {"id": 7}, "long_id": {"generic_id": "bool_xor_impl", "generic_args": []}}
        stmts = [{"Invocation": {"libfunc_id": {"id": 7}}}] * 27 + [{"Return": []}]
        self.program = json.dumps({"funcs": [1, 2], "libfunc_declarations": [libfunc], "statements": stmts}).encode()
        common = dict.fromkeys(["source", "sierra", "casm", "meta", "costs", "certificate"], "f" * 64)
        common["sierra"] = sha256(self.program).hexdigest()
        hashes = dict(common, observation="f" * 64)
        native = dict(common, lir="b" * 64, lir_certificate="c" * 64)
        self.rules = {"bool_xor_impl": "hc-math/bool/v1"}
        for version, (manifest, _) in gate.auto.MANIFESTS.items():
            report = dict(format="hc-test/source-boolean/v1", upstream="cairo-lang-" + version,
                          production=False, replays=5, refused=123, sha256=hashes.copy(),
                          native=dict(sha256=native.copy(), replays=5, refused=123, detached_lir_refused=2))
            receipts = dict(reference=gate.auto.expected_metered(version, case, hashes, False),
                            native=gate.auto.expected_metered(version, case, native, True))
            operations = {
                route: dict(format="hc-check/operation-coverage/v2", scope="standalone-specializations",
                            upstream="cairo-lang-" + version, production=False, statements=28,
                            every_invocation=True, obligations=[], backend=deepcopy(receipt["backend"]),
                            rows=[[7, "bool_xor_impl", "hc-math/bool/v1"] for _ in range(27)] + [None])
                for route, receipt in receipts.items()}
            row = dict(case=case, functions=2, statements=28, status="typed", signature_refusals=[],
                       source_proof=report, source_receipts=receipts, operations=operations,
                       native_sierra=self.program.decode())
            self.report["profiles"][version] = dict(manifest_sha256=manifest, cases=[row])
        ids = ["bool_xor_impl"] + [f"op_{i}" for i in range(1, 288)]
        self.catalog = dict(upstream=gate.math.VERSION, ids=ids)
        self.math = dict(upstream=gate.math.VERSION, disjoint_groups=dict(bridge_and_local_witness=ids.copy()))

    def gaps(self):
        with patch.object(gate.auto, "pinned", return_value=["boolean_ops"]), \
             patch.object(gate.auto, "check_floor"), \
             patch.object(gate.auto, "check_scope_sites"), \
             patch.object(gate.auto, "check_operation_scope"), \
             patch.object(gate.auto, "digest", side_effect=lambda f:
                          sha256(self.program).hexdigest() if f.name == "program.sierra.json" else "f" * 64), \
             patch.object(Path, "read_bytes", return_value=self.program):
            return gate.gaps(self.report, self.catalog, self.math, self.checker, self.rules)

    def test_strict_replay_and_paired_source_bindings(self):
        version = gate.readiness.UPSTREAM_VERSION
        row = self.report["profiles"][version]["cases"][0]
        receipt = row["source_receipts"]["native"]
        backend = receipt["backend"]
        case = "corpus/boolean_ops"
        original = dict(status="pass", scope="complete", source_sha256=receipt["source_sha256"],
                        native_sha256=backend["sierra_sha256"], reference_sha256=backend["sierra_sha256"],
                        certificate_sha256=backend["certificate_sha256"],
                        evidence=dict(lowering=deepcopy(backend), lir=dict(receipt=dict(
                            lir_sha256=receipt["lir_sha256"], certificate_sha256=receipt["lir_certificate_sha256"]))))
        report = dict(cairo=version, programs={case: {}}, criteria={"gas": True, "complete": True},
                      issues={key: [] for group in gate.readiness.POLICIES.values() for key in group})

        def check(replay):
            report["programs"][case]["metered"] = replay
            with patch.object(gate.readiness, "reconcile", return_value=report) as rebuild:
                result = gate.replay_gaps(self.report, Path("work"))
                rebuild.assert_called_once_with(Path("work"))
                return result

        self.assertEqual(check(original), [])
        for issue in ("transition_position", "transition_outcome", "transition_counter", "spend_or_probe",
                      "native_partial", "optimized_partial", "pinned_partial"):
            with self.subTest(issue=issue):
                report["issues"][issue] = [case]
                self.assertEqual(check(original), [f"{version}/{case}: unresolved {issue}"])
                report["issues"][issue] = []
        for field in ("source_sha256", "reference_sha256", "native_sha256", "certificate_sha256", "scope", "status"):
            self.assertTrue(check(dict(original, **{field: "changed"})), field)
        for field in ("lir_sha256", "certificate_sha256"):
            replay = deepcopy(original)
            replay["evidence"]["lir"]["receipt"][field] = "changed"
            self.assertTrue(check(replay), field)
        for field in backend:
            replay = deepcopy(original)
            replay["evidence"]["lowering"][field] = 1 if field == "kernel" else "changed"
            self.assertTrue(check(replay), field)
        with patch.object(gate.readiness, "reconcile", side_effect=ValueError("stale evidence")):
            with self.assertRaisesRegex(ValueError, "stale evidence"):
                gate.replay_gaps(self.report, Path("work"))

    def test_a_raw_producer_alone_cannot_qualify(self):
        site = [1, "u128_to_u32_guarantees", "hc-math/word-witness/v1"]
        for route in ("native", "reference"):
            report = {"rows": [None]*10 + [site], "every_invocation": True}
            self.assertEqual(gate.word_gaps("2.22.0", "bounded_guarantees", route, report, True), [])
            for name, paired in [("bounded_guarantees", False), ("blake_guarantees", False),
                                 ("blake_guarantees", True)]:
                self.assertEqual(len(gate.word_gaps("2.22.0", name, route, report, paired)), 1)
            report["rows"][2] = site
            self.assertEqual(len(gate.word_gaps("2.22.0", "bounded_guarantees", route, report, True)), 2)

    def test_only_paired_indexed_obligations_can_be_discharged(self):
        report = {"rows": [None]*15, "obligations": deepcopy(gate.auto.SOURCE_OBLIGATIONS["bounded_guarantees"])}
        for route in ["reference", "native"]:
            def problems(paired, name="bounded_guarantees"):
                return gate.premise_gaps("2.22.0", name, route, report, paired)
            self.assertEqual(problems(True), [])
            self.assertEqual(len(problems(False)), 2)
            self.assertEqual(len(problems(True, "unknown")), 2)
            report["obligations"][-1][0] -= 1
            self.assertEqual(len(problems(True)), 2)
            report["obligations"][-1][0] += 1
            for operation in ("array_new", "array_append"):
                report["rows"][0] = [0, operation, "hc-math/array/v1"]
                self.assertEqual(problems(True), [
                    f"2.22.0/bounded_guarantees/{route}: unproved array ownership at statements 0"])
            report["rows"][0] = None

    def test_no_implicit_source_policy_or_old_receipt(self):
        self.report["checker_sha256"] = "f" * 64
        cases = self.report["profiles"]["2.22.0"]["cases"]
        original = cases[0]
        for route in ("reference", "native"):
            for edit in ("stale", "unexpected", "missing"):
                cases[0] = deepcopy(original)
                proof = cases[0]["operations"][route]
                if edit == "stale":
                    proof["format"] = "hc-check/operation-coverage/v1"
                elif edit == "unexpected":
                    proof["obligations"] = [[0, "external_system"]]
                else:
                    del proof["obligations"]
                issues = self.gaps()
                self.assertIn("invalid operation", issues[-1])
                if edit != "stale":
                    self.assertIn("missing paired source proof", issues[0])

    def test_each_specialization_is_required(self):
        self.report["checker_sha256"] = "f" * 64
        cases = self.report["profiles"]["2.22.0"]["cases"]
        original = cases[0]
        for route in ("reference", "native"):
            for edit in ("unsupported", "missing", "short", "as_return", "as_invocation", "id", "name", "rule",
                         "stale", "production", "profile", "partial", "detached", "summary", "scope"):
                with self.subTest(route=route, edit=edit):
                    cases[0] = row = deepcopy(original)
                    proof = row["operations"][route]
                    sites = proof["rows"]
                    if edit == "unsupported":
                        sites[12][2] = None
                        proof["every_invocation"] = False
                    elif edit == "missing":
                        del row["operations"][route]
                    elif edit == "short":
                        sites.pop()
                    elif edit == "as_return":
                        sites[3] = None
                    elif edit == "as_invocation":
                        sites[-1] = sites[0]
                    elif edit == "id":
                        sites[0][0] = 8
                    elif edit == "name":
                        sites[1][1] = "bool_and_impl"
                    elif edit == "rule":
                        sites[4][2] = "hc-math/uint/v1"
                    elif edit == "stale":
                        proof["backend"]["sierra_sha256"] = "e" * 64
                    elif edit == "production":
                        proof["production"] = 0
                    elif edit == "profile":
                        proof["upstream"] = "cairo-lang-2.19.6"
                    elif edit == "partial":
                        proof["backend"]["scope"] = "partial"
                    elif edit == "detached":
                        proof["backend"]["costs_sha256"] = "d" * 64
                    elif edit == "summary":
                        sites[2][2] = None
                    elif edit == "scope":
                        proof["scope"] = "whole-program"
                    issues = self.gaps()
                    self.assertEqual(len(issues), 2 if edit == "missing" else 1)
                    if edit == "missing":
                        self.assertIn("missing paired source proof", issues[0])
                    self.assertIn("uncovered invocations" if edit == "unsupported" else "invalid operation", issues[-1])
        cases[0] = dict(original, native_sierra=self.program.decode() + " ")
        self.assertIn("invalid operation", self.gaps()[0])

    def test_rows_override_summary(self):
        self.report["checker_sha256"] = "f" * 64
        self.assertEqual(self.gaps(), [])
        for version, profile in self.report["profiles"].items():
            profile["summary"] = {"typed": 100}
            row = profile["cases"][0]
            for edit in (dict(status="conditional"), dict(signature_refusals=["Array"]), dict(source_proof={})):
                with self.subTest(version=version, edit=edit):
                    profile["cases"][0] = {**deepcopy(row), **edit}
                    self.assertTrue(self.gaps())
            profile["cases"][0] = row
        self.math["disjoint_groups"]["bridge_and_local_witness"].pop()
        self.assertEqual(self.gaps(), ["op_287: missing bridge"])

    def test_matching_source_hashes_are_insufficient(self):
        self.report["checker_sha256"] = "f" * 64
        cases = self.report["profiles"]["2.19.6"]["cases"]
        original = cases[0]
        for path, changed in [
                ("case", "unregistered"),
                ("source_receipts", {}),
                ("source_proof.native", {"sha256": {"source": "f" * 64}}),
                ("source_proof.native.replays", 4),
                ("source_proof.native.detached_lir_refused", 0),
                ("source_proof.sha256.observation", "e" * 64),
                ("source_proof.production", True),
                ("source_receipts.reference.route", "lir-sierra"),
                ("source_receipts.native.production", 0),
                ("source_receipts.native.composition", "unverified"),
                ("source_receipts.native.universal_scope", "unconditional"),
                ("source_receipts.native.backend.proof_scopes", {"external_system": 1}),
                ("source_receipts.reference.backend.kernel", False),
                ("source_receipts.reference.backend.scope", "partial")]:
            with self.subTest(path=path):
                cases[0] = row = deepcopy(original)
                *parents, key = path.split(".")
                for sub in parents:
                    row = row[sub]
                row[key] = changed
                issues = self.gaps()
                self.assertIn("missing paired source proof", issues[0])
                self.assertEqual(len(issues), 2 if path == "case" else 1)
        for route in ["reference", "native"]:
            digests = original["source_proof"]
            if route == "native":
                digests = digests["native"]
            for key in digests["sha256"]:
                with self.subTest(route=route, key=key):
                    cases[0] = deepcopy(original)
                    proof = cases[0]["source_proof"]
                    if route == "native":
                        proof = proof["native"]
                    proof["sha256"][key] = "a" * 64
                    self.assertEqual(len(self.gaps()), 1)
        cases[0] = original
        self.assertEqual(self.gaps(), [])

    def test_stale_or_missing(self):
        with self.assertRaisesRegex(ValueError, "checker"):
            self.gaps()
        self.report["checker_sha256"] = "f" * 64
        del self.report["profiles"]["2.19.6"]
        with self.assertRaisesRegex(ValueError, "profile"):
            self.gaps()


if __name__ == "__main__":
    unittest.main()
