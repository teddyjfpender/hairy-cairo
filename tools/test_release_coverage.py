"""Check the final coverage decision independently of compiler availability."""
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_release_coverage as gate  # noqa: E402


class Qualification(unittest.TestCase):
    def setUp(self):
        self.checker = Path(__file__)
        self.report = dict(format="hc-automatic-coverage/v2", mode="metered", production=False,
                           checker_sha256=gate.auto.digest(self.checker), profiles={})
        case = "boolean_ops"
        libfunc = {"id": {"id": 7}, "long_id": {"generic_id": "bool_xor_impl", "generic_args": []}}
        call = {"id": {"id": 11}, "long_id": {"generic_id": "function_call",
                "generic_args": [{"UserFunc": {"id": 101}}]}}
        child = dict(id={"id": 101}, params=[1, 2], signature={"ret_types": [7]}, entry_point=0)
        parent = dict(id={"id": 702}, params=[], signature={"ret_types": [7]}, entry_point=13)
        stmts = [{"Invocation": {"libfunc_id": {"id": 7}}}] * 27 + [{"Return": []}]
        for site in (20, 24):
            stmts[site] = {"Invocation": dict(libfunc_id={"id": 11}, args=[3, 5],
                                               branches=[dict(target="Fallthrough", results=[7])])}
        self.program = json.dumps({"funcs": [child, parent], "libfunc_declarations": [libfunc, call],
                                   "statements": stmts}).encode()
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
                            every_invocation=False, obligations=[], discharges=[], discharge_theorems={},
                            contract_discharges=[], contract_theorems={}, assumed_contracts={},
                            assurance="in-model",
                            backend=deepcopy(receipt["backend"]),
                            rows=[[11, "function_call", None] if i in (20, 24) else
                                  [7, "bool_xor_impl", "hc-math/bool/v1"] for i in range(27)] + [None])
                for route, receipt in receipts.items()}
            row = dict(case=case, functions=2, statements=28, status="typed", signature_refusals=[],
                       source_proof=report, source_receipts=receipts, operations=operations,
                       native_sierra=self.program.decode(),
                       native_lir=dict(lir_sha256=native["lir"], certificate_sha256=native["lir_certificate"]),
                       semantics={"reference": {}, "native": {}})
            self.report["profiles"][version] = dict(manifest_sha256=manifest, cases=[row], summary=dict(
                semantics={}, entry_runs={}, funded={}, charged_executions={}, network_executions={}))
        ids = ["bool_xor_impl"] + [f"op_{i}" for i in range(1, 288)]
        self.catalog = dict(upstream=gate.math.VERSION, ids=ids)
        self.math = dict(upstream=gate.math.VERSION, disjoint_groups=dict(bridge_and_local_witness=ids.copy()))

    def gaps(self):
        def default(*inputs):
            off, on = gate.gaps(*inputs)
            self.assertEqual(off, on, "with the default policy both views coincide")
            return off
        return self.under_fixture(default)

    def gaps_for(self, policies):
        return self.under_fixture(lambda *inputs: gate.policy_gaps(*inputs, policies))

    def under_fixture(self, decide):
        with patch.object(gate.auto, "pinned", return_value=["boolean_ops"]), \
             patch.object(gate.auto.semantic, "verify", return_value={}), \
             patch.object(gate.auto.entry_coverage, "review", return_value={}), \
             patch.object(gate.auto.funded_coverage, "review", return_value={}), \
             patch.object(gate.auto.charged_runs, "review", return_value={}), \
             patch.object(gate.auto.charged_network, "review", return_value={}), \
             patch.object(gate.auto, "check_floor"), \
             patch.object(gate.auto, "check_scope_sites"), \
             patch.object(gate.auto, "check_discharge_sites"), \
             patch.object(gate.auto, "check_contract_sites"), \
             patch.object(gate.auto, "check_operation_scope"), \
             patch.object(gate.auto.cursors, "verify"), \
             patch.object(gate.auto, "digest", side_effect=lambda f:
                          sha256(self.program).hexdigest() if f.name == "program.sierra.json" else "f" * 64), \
             patch.object(Path, "read_bytes", return_value=self.program):
            return decide(self.report, self.catalog, self.math, self.checker, self.rules)

    def test_funded_totals_are_checked_separately(self):
        self.report["checker_sha256"] = "f"*64
        summary = self.report["profiles"]["2.22.0"]["summary"]
        for key in ("funded", "charged_executions", "network_executions"):
            summary[key]["unexpected"] = True
            with self.assertRaisesRegex(ValueError, key+" summary differs"):
                self.gaps()
            summary[key].clear()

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
        # Even an unregistered source has to replay the exact native
        # program and both complete receipts. No assumption of equal IDs.
        with patch.object(gate.auto, "SOURCE_PROOFS", {}), \
             patch.object(gate.auto, "digest", return_value=receipt["source_sha256"]):
            self.assertEqual(check(original), [])
            for key in ("lowering", "lir"):
                stale = deepcopy(original)
                stale["evidence"][key]["unreviewed" if key == "lowering" else "receipt"] = {}
                self.assertTrue(check(stale))
            for key in ("source_sha256", "reference_sha256", "native_sha256", "certificate_sha256"):
                self.assertTrue(check(dict(original, **{key: "other"})))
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

    def test_funded_read_is_program_and_site_specific(self):
        for route in ("reference", "native"):
            for name, site, paired in (("gas_balance", 1, True), ("gas_balance", 0, True),
                                       ("gas_balance", 1, False), ("gas_with_builtins", 1, True)):
                report = dict(rows=[None]*6, obligations=[[site, "gas_metadata"]])
                gaps = gate.premise_gaps("2.22.0", name, route, report, paired)
                self.assertEqual(gaps == [], paired and name == "gas_balance" and site == 1)

    def test_conversion_range_cells_require_all_three_exact_sites(self):
        sites = [[i, "range_check"] for i in (1, 13, 25)]
        for route in ("reference", "native"):
            for program, paired, uses in [("conversions", True, sites), ("conversions", False, sites),
                    ("sn_addresses", True, sites), ("conversions", True, sites[::-1]),
                    ("conversions", True, [sites[0], [12, "range_check"], sites[2]])]:
                report = dict(rows=[None]*81, obligations=uses)
                gaps = gate.premise_gaps("2.22.0", program, route, report, paired)
                with self.subTest(route=route, program=program, uses=uses, paired=paired):
                    self.assertEqual(gaps == [], program == "conversions" and paired and uses == sites)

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

    def test_discharges_close_whole_lines_only(self):
        deferred = "proved.deferred_paired"
        uses = [[2, "deferred"], [5, "deferred"], [5, "range_check"], [7, "external_debug"]]
        for route in ("reference", "native"):
            def problems(discharges):
                report = dict(rows=[None]*9, obligations=deepcopy(uses), discharges=discharges)
                return gate.premise_gaps("2.22.0", "amm_swap", route, report, False)
            prefix = f"2.22.0/amm_swap/{route}: unproved "
            everything = [prefix + "deferred at statements 2,5", prefix + "range_check at statements 5",
                          prefix + "external_debug at statements 7"]
            self.assertEqual(problems([]), everything)
            # A partial discharge keeps the complete line with every statement.
            self.assertEqual(problems([[2, "deferred", deferred]]), everything)
            self.assertEqual(problems([[2, "deferred", deferred], [5, "deferred", deferred]]), everything[1:])
            self.assertEqual(problems([[2, "deferred", deferred], [5, "deferred", deferred],
                                       [7, "external_debug", "proved.diagnostic"]]), everything[1:2])

    def test_discharges_must_cite_reviewed_theorems(self):
        uses = [[2, "deferred"], [7, "external_debug"]]
        theorem = gate.auto.DISCHARGES["proved.deferred_paired"][1]
        good = ([[2, "deferred", "proved.deferred_paired"]], {"proved.deferred_paired": theorem})
        gate.auto.inspect_discharges(uses, *good)
        gate.auto.inspect_discharges(uses, [], {})
        for discharges, theorems in [
                (good[0], {"proved.deferred_paired": theorem + "_forged"}),
                (good[0], {}),
                ([], good[1]),
                ([[2, "deferred", "proved.unknown"]], {"proved.unknown": theorem}),
                ([[2, "deferred", "air.pedersen"]], {"air.pedersen": theorem}),
                ([[7, "external_debug", "proved.deferred_paired"]], good[1]),
                ([[3, "deferred", "proved.deferred_paired"]], good[1]),
                ([[2, "range_check", "proved.deferred_paired"]], good[1]),
                (good[0] * 2, good[1]),
                ([[2, "deferred"]], good[1]),
                ([["2", "deferred", "proved.deferred_paired"]], good[1]),
                ({}, good[1])]:
            with self.subTest(discharges=discharges, theorems=theorems):
                with self.assertRaises(ValueError):
                    gate.auto.inspect_discharges(uses, discharges, theorems)
        diagnostic = gate.auto.DISCHARGES["proved.diagnostic"][1]
        gate.auto.inspect_discharges(uses, [[2, "deferred", "proved.deferred_paired"],
                                            [7, "external_debug", "proved.diagnostic"]],
                                     {"proved.deferred_paired": theorem, "proved.diagnostic": diagnostic})
        with self.assertRaises(ValueError):
            gate.auto.inspect_discharges(uses, [[7, "external_debug", "proved.diagnostic"],
                                                [2, "deferred", "proved.deferred_paired"]],
                                         {"proved.deferred_paired": theorem, "proved.diagnostic": diagnostic})

    def test_report_discharges_are_validated_in_the_gate(self):
        self.report["checker_sha256"] = "f" * 64
        cases = self.report["profiles"]["2.22.0"]["cases"]
        original = cases[0]
        for route in ("reference", "native"):
            for edit in ("missing", "forged", "unreported"):
                with self.subTest(route=route, edit=edit):
                    cases[0] = deepcopy(original)
                    proof = cases[0]["operations"][route]
                    if edit == "missing":
                        del proof["discharges"]
                    elif edit == "forged":
                        proof["discharges"] = [[0, "external_debug", "proved.diagnostic"]]
                        proof["discharge_theorems"] = {"proved.diagnostic": "forged"}
                    else:
                        proof["discharges"] = [[0, "external_debug", "proved.diagnostic"]]
                        proof["discharge_theorems"] = {
                            "proved.diagnostic": gate.auto.DISCHARGES["proved.diagnostic"][1]}
                    self.assertIn("invalid operation", self.gaps()[-1])
        cases[0] = original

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
                        proof["every_invocation"] = True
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
            profile["summary"]["typed"] = 100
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
                self.assertEqual(len(issues), 3)
                self.assertTrue(all("2 uncovered invocations" in x for x in issues[1:]))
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
                    issues = self.gaps()
                    self.assertEqual(len(issues), 3)
                    self.assertTrue(all("2 uncovered invocations" in x for x in issues[1:]))
        cases[0] = original
        self.assertEqual(self.gaps(), [])

    def test_direct_calls_require_the_exact_callee_and_both_routes(self):
        self.report["checker_sha256"] = "f" * 64
        cases = self.report["profiles"]["2.22.0"]["cases"]
        original = cases[0]
        for route in ["native", "reference"]:
            for field, value in [("format", "hc-check/source-metered/v1"), ("every_invocation", 1),
                                 ("theorem", "HairyCairoChecker.Source.Metered.sound"),
                                 ("direct_calls", []), ("direct_calls", [[20, 0], [24, 13]]),
                                 ("direct_calls", [[24, 0], [20, 0]]), ("direct_calls", [[20, 0], [20, 0]]),
                                 ("direct_calls", [[20, False], [24, 0]])]:
                with self.subTest(route=route, field=field, value=value):
                    cases[0] = deepcopy(original)
                    cases[0]["source_receipts"][route][field] = value
                    issues = self.gaps()
                    self.assertIn("missing paired source proof", issues[0])
                    self.assertEqual(sum("2 uncovered invocations" in x for x in issues), 2)
        for edit in ("target", "declaration", "continuation", "args", "results", "new_call", "call_family"):
            with self.subTest(edit=edit), self.assertRaises(ValueError):
                p = json.loads(self.program)
                d = p["libfunc_declarations"][1]["long_id"]
                call = p["statements"][20]["Invocation"]
                if edit == "target":
                    p["funcs"][0]["entry_point"] = 1
                elif edit == "declaration":
                    d["generic_args"][0]["UserFunc"]["id"] = 404
                elif edit == "continuation":
                    call["branches"][0]["target"] = 21
                elif edit == "args":
                    call["args"].pop()
                elif edit == "results":
                    call["branches"][0]["results"].append(5)
                elif edit == "new_call":
                    p["statements"][18] = p["statements"][20]
                elif edit == "call_family":
                    d["generic_id"] = "coupon_call"
                gate.auto.check_calls("boolean_ops", p, original["source_receipts"]["native"])

    def test_stale_or_missing(self):
        with self.assertRaisesRegex(ValueError, "checker"):
            self.gaps()
        self.report["checker_sha256"] = "f" * 64
        del self.report["profiles"]["2.19.6"]
        with self.assertRaisesRegex(ValueError, "profile"):
            self.gaps()


    def test_contract_rows_count_only_under_an_explicit_policy(self):
        uses = [[2, "external_air"], [5, "external_air"], [8, "external_circuit"], [9, "range_check"]]
        rows = [[2, "external_air", ["air.pedersen"]], [5, "external_air", ["air.bitwise"]],
                [8, "external_circuit", ["air.add_mod", "air.mul_mod"]]]
        for route in ("reference", "native"):
            def problems(contracts, assumed=frozenset()):
                report = dict(rows=[None]*10, obligations=deepcopy(uses), discharges=[],
                              contract_discharges=contracts)
                return gate.premise_gaps("2.22.0", "hash_mix", route, report, False, assumed)
            prefix = f"2.22.0/hash_mix/{route}: unproved "
            everything = [prefix + "external_air at statements 2,5", prefix + "external_circuit at statements 8",
                          prefix + "range_check at statements 9"]
            # Policy off: contract rows never count.
            self.assertEqual(problems(rows), everything)
            self.assertEqual(problems(rows, frozenset()), everything)
            # A partial policy keeps the whole line.
            self.assertEqual(problems(rows, frozenset({"air.pedersen"})), everything)
            self.assertEqual(problems(rows, frozenset({"air.pedersen", "air.bitwise"})), everything[1:])
            # A row closes only when every id it depends on is assumed.
            self.assertEqual(problems(rows, frozenset({"air.pedersen", "air.bitwise", "air.add_mod"})),
                             everything[1:])
            self.assertEqual(problems(rows, frozenset(gate.auto.trust_policy())), everything[2:])
            # Without a row for every statement the line stays.
            self.assertEqual(problems(rows[:1], frozenset(gate.auto.trust_policy())), everything)

    def test_contract_rows_must_be_declared_and_cited(self):
        uses = [[2, "external_air"], [8, "external_circuit"], [9, "external_rc96"]]
        theorem = gate.auto.CONTRACT_THEOREM

        def report(rows, theorems=None, counts=None, assurance=None):
            seen = {}
            for _, _, ids in rows:
                for ident in ids:
                    seen[ident] = seen.get(ident, 0) + 1
            return dict(contract_discharges=rows,
                        contract_theorems={i: theorem for i in seen} if theorems is None else theorems,
                        assumed_contracts=seen if counts is None else counts,
                        assurance=("conditional-on-contracts" if rows else "in-model")
                        if assurance is None else assurance)
        good = [[2, "external_air", ["air.pedersen"]], [8, "external_circuit", ["air.add_mod", "air.mul_mod"]],
                [9, "external_rc96", ["air.range_check96"]]]
        gate.auto.inspect_contracts(uses, report(good))
        gate.auto.inspect_contracts(uses, report([]))
        for bad in [
                report(good, theorems={"air.pedersen": theorem + "_forged", "air.add_mod": theorem,
                                       "air.mul_mod": theorem, "air.range_check96": theorem}),
                report(good, theorems={}),
                report(good, counts={"air.pedersen": 2}),
                report(good, assurance="in-model"),
                report([], assurance="conditional-on-contracts"),
                report([[2, "external_air", ["air.unknown"]]]),
                report([[2, "external_air", ["proved.diagnostic"]]]),
                report([[2, "external_air", ["air.range_check96"]]]),
                report([[8, "external_circuit", ["air.pedersen"]]]),
                report([[3, "external_air", ["air.pedersen"]]]),
                report([[2, "external_rc96", ["air.range_check96"]]]),
                report([[2, "external_air", []]]),
                report([[2, "external_air", ["air.pedersen", "air.pedersen"]]]),
                report(good[:1] * 2),
                report(list(reversed(good))),
                report([[2, "external_air", "air.pedersen"]]),
                report([["2", "external_air", ["air.pedersen"]]])]:
            with self.subTest(report=bad):
                with self.assertRaises((ValueError, TypeError)):
                    gate.auto.inspect_contracts(uses, bad)

    def test_host_contract_rows_cite_their_own_theorem(self):
        uses = [[1, "runtime_return"], [4, "external_system"], [6, "external_random"],
                [7, "external_cheatcode"]]
        host = "HairyCairoChecker.V1.Host.host_discharged"
        tail = "HairyCairoChecker.V1.Host.program_tail_discharged"
        cited = {"starknet_os.program_tail": tail, "starknet_os.syscall_io": host,
                 "runtime.ec_init_alloc": host, "host.cheatcode": host}

        def report(rows, theorems=None):
            ids = [ident for _, _, xs in rows for ident in xs]
            return dict(contract_discharges=rows,
                        contract_theorems={i: cited[i] for i in ids} if theorems is None else theorems,
                        assumed_contracts={i: ids.count(i) for i in ids},
                        assurance="conditional-on-contracts" if rows else "in-model")
        good = [[1, "runtime_return", ["starknet_os.program_tail"]],
                [4, "external_system", ["starknet_os.syscall_io"]],
                [6, "external_random", ["runtime.ec_init_alloc"]],
                [7, "external_cheatcode", ["host.cheatcode"]]]
        gate.auto.inspect_contracts(uses, report(good))
        for bad in [
                # Each id must cite exactly the theorem the policy declares for it.
                report(good, theorems=dict(cited, **{"starknet_os.program_tail": host})),
                report(good, theorems=dict(cited, **{"starknet_os.syscall_io": tail})),
                report(good, theorems=dict(cited, **{"host.cheatcode": gate.auto.CONTRACT_THEOREM})),
                # An id may close only its own scope.
                report([[1, "runtime_return", ["starknet_os.syscall_io"]]]),
                report([[4, "external_system", ["starknet_os.program_tail"]]]),
                report([[6, "external_random", ["host.cheatcode"]]]),
                # The gas branch's syscall_gas is not declared here.
                report([[4, "external_system", ["starknet_os.syscall_gas"]]],
                       theorems={"starknet_os.syscall_gas": host})]:
            with self.subTest(report=bad):
                with self.assertRaises((ValueError, TypeError, KeyError)):
                    gate.auto.inspect_contracts(uses, bad)
        # A policy entry citing a theorem outside the reviewed set is refused
        # even when the report agrees with it.
        unreviewed = "HairyCairoChecker.V1.Host.guard_lift"
        policy = dict(gate.auto.trust_policy())
        policy["host.cheatcode"] = ({"external_cheatcode"}, unreviewed)
        with patch.object(gate.auto, "trust_policy", return_value=policy):
            with self.assertRaises(ValueError):
                gate.auto.inspect_contracts(uses, report(good, theorems=dict(cited, **{"host.cheatcode": unreviewed})))
        for route in ("reference", "native"):
            report_ = dict(rows=[None] * 8, obligations=deepcopy(uses), discharges=[],
                           contract_discharges=good)
            off = gate.premise_gaps("2.22.0", "sn_cheatcode", route, report_, False)
            self.assertEqual(len(off), 4, "host rows never count with the policy off")
            self.assertEqual(gate.premise_gaps("2.22.0", "sn_cheatcode", route, report_, False,
                                               frozenset(cited) - {"host.cheatcode"}), off[3:])
            self.assertEqual(gate.premise_gaps("2.22.0", "sn_cheatcode", route, report_, False,
                                               frozenset(cited)), [])

    def test_runtime_contract_rows_cite_their_own_theorem(self):
        uses = [[1, "external_arena"], [2, "external_arena"], [3, "external_dictionary"],
                [4, "external_squash"], [5, "runtime_table"], [6, "external_boxed_guarantee"],
                [6, "deferred"]]
        host = "HairyCairoChecker.V1.Host.host_discharged"
        returned = "HairyCairoChecker.V1.Host.returned_discharged"
        cited = {"runtime.segment_arena": host,
                 "runtime.dict_squash": host, "runtime.builtin_costs": host,
                 "host.returned_block": returned}

        def report(rows, theorems=None):
            ids = [ident for _, _, xs in rows for ident in xs]
            return dict(contract_discharges=rows,
                        contract_theorems={i: cited.get(i, host) for i in ids} if theorems is None else theorems,
                        assumed_contracts={i: ids.count(i) for i in ids},
                        assurance="conditional-on-contracts" if rows else "in-model")
        good = [[1, "external_arena", ["runtime.segment_arena"]],
                [2, "external_arena", ["runtime.segment_arena"]],
                [4, "external_squash", ["runtime.dict_squash"]],
                [5, "runtime_table", ["runtime.builtin_costs"]],
                [6, "external_boxed_guarantee", ["host.returned_block"]],
                [6, "deferred", ["host.returned_block"]]]
        gate.auto.inspect_contracts(uses, report(good))
        self.assertNotIn("runtime.dict_access", gate.auto.trust_policy(),
                         "no per-access dictionary contract is declared")
        for bad in [
                report(good, theorems=dict(cited, **{"host.returned_block": host})),
                report(good, theorems=dict(cited, **{"runtime.dict_squash": returned})),
                # The retired per-access contract is undeclared and closes nothing.
                report([[3, "external_dictionary", ["runtime.dict_access"]]]),
                report([[1, "external_arena", ["runtime.dict_access"]]]),
                report([[3, "external_dictionary", ["runtime.segment_arena"]]]),
                report([[4, "external_squash", ["runtime.segment_arena"]]]),
                report([[5, "runtime_table", ["starknet_os.program_tail"]]],
                       theorems={"starknet_os.program_tail": "HairyCairoChecker.V1.Host.program_tail_discharged"}),
                report([[3, "external_dictionary", ["host.returned_block"]]]),
                report([[6, "deferred", ["runtime.builtin_costs"]]])]:
            with self.subTest(report=bad):
                with self.assertRaises((ValueError, TypeError, KeyError)):
                    gate.auto.inspect_contracts(uses, bad)
        dictionary = lambda route: f"2.22.0/dict_entry/{route}: unproved external_dictionary at statements 3"
        for route in ("reference", "native"):
            report_ = dict(rows=[None] * 8, obligations=deepcopy(uses), discharges=[],
                           contract_discharges=good)
            off = gate.premise_gaps("2.22.0", "dict_entry", route, report_, False)
            self.assertEqual(len(off), 6, "runtime rows never count with the policy off")
            # The dictionary line has no row and stays open under every policy.
            self.assertEqual(gate.premise_gaps("2.22.0", "dict_entry", route, report_, False,
                                               frozenset(cited)), [dictionary(route)])
            # One allocation without a row keeps the whole arena line.
            partial = dict(report_, contract_discharges=[r for r in good if r[0] != 2])
            self.assertEqual(gate.premise_gaps("2.22.0", "dict_entry", route, partial, False,
                                               frozenset(cited)),
                             [f"2.22.0/dict_entry/{route}: unproved external_arena at statements 1,2",
                              dictionary(route)])

    def test_word_settlement_closes_only_under_the_returned_block(self):
        site = [1, "u128_to_u32_guarantees", "hc-math/word-witness/v1"]
        both = [[3, "external_boxed_guarantee", ["host.returned_block"]],
                [3, "deferred", ["host.returned_block"]]]
        for route in ("reference", "native"):
            report = {"rows": [None]*3 + [site, None, site], "contract_discharges": both}
            line = f"2.22.0/blake_guarantees/{route}: unresolved word settlement at statement "
            everything = [line + "3", line + "5"]
            # Policy off, or a policy without the id: nothing changes.
            self.assertEqual(gate.word_gaps("2.22.0", "blake_guarantees", route, report, False), everything)
            self.assertEqual(gate.word_gaps("2.22.0", "blake_guarantees", route, report, False,
                                            frozenset({"runtime.dict_squash"})), everything)
            # Under the id only the producer with both rows closes.
            on = frozenset({"host.returned_block"})
            self.assertEqual(gate.word_gaps("2.22.0", "blake_guarantees", route, report, False, on),
                             [line + "5"])
            # A single row, or a row with another id, is not enough.
            for rows in (both[:1], both[1:], [[3, "external_boxed_guarantee", ["host.returned_block"]],
                                              [3, "deferred", ["host.returned_block", "air.pedersen"]]]):
                with self.subTest(rows=rows):
                    self.assertEqual(gate.word_gaps("2.22.0", "blake_guarantees", route,
                                                    dict(report, contract_discharges=rows), False, on),
                                     everything)

    def test_operation_views_keep_the_policy_out_of_the_off_view(self):
        site = [1, "u128_to_u32_guarantees", "hc-math/word-witness/v1"]
        rows = [[3, "external_boxed_guarantee", ["host.returned_block"]],
                [3, "deferred", ["host.returned_block"]]]
        report = {"rows": [None]*3 + [site], "obligations": [[3, "external_boxed_guarantee"], [3, "deferred"]],
                  "discharges": [], "contract_discharges": rows, "backend": {"casm_sha256": "x"}}
        row = {"case": "blake_guarantees", "operations": {"reference": report, "native": report},
               "native_sierra": "{}"}
        with patch.object(gate.auto, "inspect_operations", return_value=({}, {})), \
                patch.object(gate.auto, "digest", return_value="x"):
            off, on = gate.operation_gaps("2.22.0", Path("base"), row, b"{}", {}, False,
                                          frozenset({"host.returned_block"}))
        self.assertEqual(len(off), 6, "the policy-off view never uses a contract row")
        self.assertEqual(on, [])

    def test_assume_policy_is_explicit_and_declared(self):
        declared = set(gate.auto.trust_policy())
        self.assertEqual(gate.assumed_contracts([], False), frozenset())
        # --assume-all means every production contract; a test host never counts.
        self.assertEqual(gate.assumed_contracts([], True), frozenset(declared - {"host.cheatcode"}))
        self.assertEqual(gate.assumed_contracts(["air.pedersen,air.bitwise", "air.ec_op"], False),
                         frozenset({"air.pedersen", "air.bitwise", "air.ec_op"}))
        for unknown in (["air.unknown"], ["air.pedersen,starknet_os.syscall_gas"], ["proved.diagnostic"],
                        ["host.cheatcode"], ["air.pedersen,host.cheatcode"]):
            with self.subTest(unknown=unknown):
                with self.assertRaises(SystemExit):
                    gate.assumed_contracts(unknown, False)
        policy = json.loads((Path(__file__).resolve().parent / "trust-policy.json").read_text())
        self.assertEqual(policy["enabled"], [], "the trust policy must not enable any contract")

    def test_report_contract_rows_are_validated_in_the_gate(self):
        self.report["checker_sha256"] = "f" * 64
        cases = self.report["profiles"]["2.22.0"]["cases"]
        original = cases[0]
        for route in ("reference", "native"):
            for edit in ("missing", "unreported", "assurance"):
                with self.subTest(route=route, edit=edit):
                    cases[0] = deepcopy(original)
                    proof = cases[0]["operations"][route]
                    if edit == "missing":
                        del proof["contract_discharges"]
                    elif edit == "unreported":
                        proof["contract_discharges"] = [[0, "external_air", ["air.pedersen"]]]
                        proof["contract_theorems"] = {"air.pedersen": gate.auto.CONTRACT_THEOREM}
                        proof["assumed_contracts"] = {"air.pedersen": 1}
                        proof["assurance"] = "conditional-on-contracts"
                    else:
                        proof["assurance"] = "conditional-on-contracts"
                    self.assertIn("invalid operation", self.gaps()[-1])
        cases[0] = original

class ContractViews(unittest.TestCase):
    """Issue #44: the qualified view, its evidence pins and the test host."""

    def setUp(self):
        self.tp = gate.auto.trust_policy_v2
        self.policy = self.tp.load()
        self.root = Path(__file__).resolve().parents[1]
        # A real file in this tree with a theorem it declares, used as evidence.
        self.file = "checker/HairyCairoChecker/Trust/Host.lean"
        self.pin = dict(repo="hairy-cairo", rev="worktree", file=self.file,
                        sha256=sha256((self.root / self.file).read_bytes()).hexdigest(),
                        theorem="HairyCairoChecker.V1.Host.ec_init_discharged")

    def edited(self, ident, **fields):
        policy = deepcopy(self.policy)
        for c in policy["contracts"]:
            if c["id"] == ident:
                c.update(fields)
        return self.tp.validate(policy)

    def test_default_views(self):
        views = self.tp.views(self.policy)
        declared = set(gate.auto.trust_policy())
        self.assertEqual(list(views), list(self.tp.VIEWS))
        self.assertEqual(views["off"], frozenset())
        self.assertEqual(views["qualified"], frozenset(), "nothing is qualified on this branch yet")
        self.assertEqual(views["production"], frozenset(declared - {"host.cheatcode"}))
        self.assertEqual(views["test-host"], frozenset(declared))
        self.assertEqual(self.policy["enabled"], [])

    def test_cheatcode_never_counts_for_production(self):
        cheat = next(c for c in self.policy["contracts"] if c["id"] == "host.cheatcode")
        self.assertEqual((cheat["production"], cheat["route"]), (False, "test-only"))
        # Even with valid evidence it stays out of the qualified and production views.
        policy = self.edited("host.cheatcode", evidence=[self.pin])
        views = self.tp.views(policy)
        self.assertNotIn("host.cheatcode", views["qualified"])
        self.assertNotIn("host.cheatcode", views["production"])
        self.assertIn("host.cheatcode", views["test-host"])
        # It cannot be relabelled as production while test-only, nor qualified as production.
        for fields in (dict(production=True), dict(route="air-derived"), dict(route="none")):
            with self.subTest(fields=fields):
                bad = deepcopy(self.policy)
                next(c for c in bad["contracts"] if c["id"] == "host.cheatcode").update(fields)
                with self.assertRaises(ValueError):
                    self.tp.validate(bad)
        # Defence in depth: even an unvalidated policy that marks the test host
        # air-derived with valid evidence never qualifies it while production is false.
        forged = deepcopy(self.policy)
        next(c for c in forged["contracts"] if c["id"] == "host.cheatcode").update(
            route="air-derived", evidence=[self.pin])
        self.assertNotIn("host.cheatcode", self.tp.qualified(forged))
        with self.assertRaises(SystemExit):
            gate.assumed_contracts(["host.cheatcode"], False)
        # The production view keeps the cheatcode line open.
        uses = [[6, "external_random"], [7, "external_cheatcode"]]
        rows = [[6, "external_random", ["runtime.ec_init_alloc"]], [7, "external_cheatcode", ["host.cheatcode"]]]
        report = dict(rows=[None] * 8, obligations=uses, discharges=[], contract_discharges=rows)
        views = self.tp.views(self.policy)
        prod = gate.premise_gaps("2.22.0", "sn_cheatcode", "native", report, False, views["production"])
        self.assertEqual(prod, ["2.22.0/sn_cheatcode/native: unproved external_cheatcode at statements 7"])
        self.assertEqual(gate.premise_gaps("2.22.0", "sn_cheatcode", "native", report, False,
                                           views["test-host"]), [])

    def test_contracts_without_a_host_model_never_qualify(self):
        good = dict(programs=3, passed=3, failed=0, unexplained_skips=0)
        self.assertEqual(self.tp.NOT_MODELLED, {"starknet_os.syscall_io", "host.cheatcode"})
        for ident in self.tp.NOT_MODELLED:
            for route in sorted(self.tp.QUALIFYING):
                with self.subTest(ident=ident, route=route):
                    forged = deepcopy(self.policy)
                    next(c for c in forged["contracts"] if c["id"] == ident).update(
                        route=route, production=True, evidence=[self.pin])
                    with self.assertRaises(ValueError):
                        self.tp.validate(forged)
                    # Defence in depth, without validation.
                    self.assertNotIn(ident, self.tp.qualified(forged, {"contracts": {ident: good}}))

    def test_a_runtime_report_counts_only_for_its_version(self):
        air = frozenset(c["id"] for c in self.policy["contracts"] if c["id"].startswith("air."))
        good = dict(programs=3, passed=3, failed=0, unexplained_skips=0)
        report = {"version": "2.22.0", "contracts": dict.fromkeys([*air, "model.builtin_segments"], good)}
        policy = self.model_policy(evidence=[self.pin])
        self.assertEqual(gate.qualified_policy(policy, report), {"2.19.6": frozenset(), "2.22.0": air})
        self.assertEqual(gate.qualified_policy(policy, None), {"2.19.6": frozenset(), "2.22.0": frozenset()})
        # An independent proof route is not tied to the version that ran.
        derived = self.edited("air.bitwise", route="air-derived", evidence=[self.pin])
        self.assertEqual(gate.qualified_policy(derived, None)["2.19.6"], frozenset({"air.bitwise"}))
        self.assertEqual(gate.versioned(frozenset({"a"}), "2.19.6"), {"a"})
        self.assertEqual(gate.versioned({"2.22.0": frozenset({"a"})}, "2.19.6"), frozenset())

    def test_policy_gaps_apply_the_version(self):
        """The gate itself, not only the helper, separates the versions."""
        seen = []

        def record(version, base, row, raw, rules, paired, policies):
            seen.append((version, policies))
            return [[] for _ in policies]
        fixture = Qualification("test_rows_override_summary")
        fixture.setUp()
        self.addCleanup(fixture.doCleanups)
        fixture.report["checker_sha256"] = "f" * 64
        only = {"2.22.0": frozenset({"air.bitwise"})}
        with patch.object(gate, "policy_operation_gaps", side_effect=record):
            fixture.gaps_for([frozenset(), only])
        self.assertEqual({v: p[1] for v, p in seen}, {"2.19.6": frozenset(), "2.22.0": frozenset({"air.bitwise"})})

    def test_qualified_title_states_its_scope(self):
        self.assertIn("tested runs, not proved for all", gate.VIEW_TITLES["qualified"])

    def test_valid_pin_qualifies(self):
        """Positive control: a production id with a valid pin and a qualifying route."""
        policy = self.edited("air.bitwise", route="air-derived", evidence=[self.pin])
        self.assertEqual(self.tp.qualified(policy), frozenset({"air.bitwise"}))

    def test_broken_pin_does_not_count(self):
        broken = [
            dict(self.pin, sha256="0" * 64),
            dict(self.pin, file="checker/HairyCairoChecker/Trust/Missing.lean"),
            dict(self.pin, file="../outside.lean"),
            dict(self.pin, theorem="HairyCairoChecker.V1.Host.not_a_theorem"),
        ]
        for pin in broken:
            with self.subTest(pin=pin):
                policy = self.edited("air.bitwise", route="air-derived", evidence=[self.pin, pin])
                self.assertEqual(self.tp.qualified(policy), frozenset())
        # An external repo without a local checkout is unverifiable, so unqualified.
        policy = deepcopy(self.policy)
        policy["repos"]["cairo-vm-lean"] = {"url": "https://example.invalid/cairo-vm-lean"}
        next(c for c in policy["contracts"] if c["id"] == "air.bitwise").update(
            route="air-derived", evidence=[dict(self.pin, repo="cairo-vm-lean", rev="3872c12d")])
        self.assertEqual(self.tp.qualified(self.tp.validate(policy)), frozenset())
        # No evidence, or route none, never qualifies.
        self.assertEqual(self.tp.qualified(self.edited("air.bitwise", route="air-derived", evidence=[])),
                         frozenset())
        self.assertEqual(self.tp.qualified(self.edited("air.bitwise", route="none", evidence=[self.pin])),
                         frozenset())

    def model_policy(self, **fields):
        policy = deepcopy(self.policy)
        policy["models"]["model.builtin_segments"].update(fields)
        return self.tp.validate(policy)

    def test_proved_reduction_needs_a_qualified_model(self):
        air = frozenset(c["id"] for c in self.policy["contracts"] if c["id"].startswith("air."))
        model = self.policy["models"]["model.builtin_segments"]
        self.assertEqual(set(model["implies"]), set(air))
        self.assertEqual({c["route"] for c in self.policy["contracts"] if c["id"] in air}, {"proved-reduction"})
        good = dict(programs=3, passed=3, failed=0, unexplained_skips=0)
        clean = dict.fromkeys(air, good)
        report = {"contracts": {"model.builtin_segments": good, **clean}}
        # The real policy: the external model pins need a checkout and there is no report.
        self.assertEqual(self.tp.qualified(self.policy), frozenset())
        # Positive control: verifiable model pins and a clean report qualify all seven, and only them.
        policy = self.model_policy(evidence=[self.pin])
        self.assertEqual(self.tp.qualified(policy, report), air)
        self.assertEqual(self.tp.qualified_models(policy, report), frozenset({"model.builtin_segments"}))
        # No report, a failing row, a skip, or a broken model pin: nothing.
        self.assertEqual(self.tp.qualified(policy), frozenset())
        for row in (dict(good, passed=2, failed=1), dict(good, unexplained_skips=1)):
            with self.subTest(row=row):
                self.assertEqual(self.tp.qualified(policy, {"contracts": {**clean, "model.builtin_segments": row}}),
                                 frozenset())
        # An id also needs its own clean row: runs that reach its builtin.
        for row in (None, dict(good, passed=2)):
            with self.subTest(own=row):
                edited = {k: v for k, v in dict(report["contracts"], **{"air.add_mod": row}).items() if v}
                self.assertEqual(self.tp.qualified(policy, {"contracts": edited}), air - {"air.add_mod"})
        broken = self.model_policy(evidence=[self.pin, dict(self.pin, sha256="0" * 64)])
        self.assertEqual(self.tp.qualified(broken, report), frozenset())
        # A clean report under a contract id does not qualify the model.
        self.assertEqual(self.tp.qualified(policy, {"contracts": {"air.bitwise": good}}), frozenset())
        # A broken pin on the reduction itself leaves that id out.
        bad = deepcopy(policy)
        next(c for c in bad["contracts"] if c["id"] == "air.bitwise")["evidence"] = [dict(self.pin, sha256="0" * 64)]
        self.assertEqual(self.tp.qualified(bad, report), air - {"air.bitwise"})

    def test_model_schema_refusals(self):
        def bad(edit):
            policy = deepcopy(self.policy)
            edit(policy)
            with self.assertRaises((ValueError, KeyError, TypeError)):
                self.tp.validate(policy)
        model = lambda p: p["models"]["model.builtin_segments"]  # noqa: E731
        bad(lambda p: model(p).update(implies=model(p)["implies"][1:]))
        bad(lambda p: model(p).update(implies=model(p)["implies"] + ["host.cheatcode"]))
        bad(lambda p: model(p).update(implies=["air.unknown"]))
        bad(lambda p: model(p).update(route="test-only"))
        bad(lambda p: model(p).pop("checker"))
        bad(lambda p: p["models"].update({"air.bitwise": deepcopy(model(p))}))
        bad(lambda p: next(c for c in p["contracts"] if c["id"] == "air.bitwise").update(reduces_to=[]))
        # A proved reduction must name its premise even outside any model.
        bad(lambda p: next(c for c in p["contracts"] if c["id"] == "starknet_os.program_tail").update(
            route="proved-reduction", evidence=[self.pin]))

        def collide(p):
            p["models"]["air.bitwise"] = dict(deepcopy(model(p)), implies=["air.pedersen"])
            next(c for c in p["contracts"] if c["id"] == "air.pedersen")["reduces_to"].append("air.bitwise")
        bad(collide)

    def test_runtime_checked_needs_a_clean_bound_report(self):
        policy = self.edited("air.bitwise", route="runtime-checked", evidence=[self.pin])
        self.assertEqual(self.tp.qualified(policy), frozenset(), "a missing report qualifies nothing")
        good = dict(programs=3, passed=3, failed=0, unexplained_skips=0)
        for row, expect in [(good, {"air.bitwise"}), (dict(good, passed=2, failed=1), set()),
                            (dict(good, unexplained_skips=1), set()), (dict(good, programs=0, passed=0), set())]:
            with self.subTest(row=row):
                self.assertEqual(self.tp.qualified(policy, {"contracts": {"air.bitwise": row}}), frozenset(expect))
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "contract-qualification.json"
            path.write_text(json.dumps(dict(format=self.tp.QUALIFICATION_FORMAT, coverage_sha256="a" * 64,
                                            contracts={"air.bitwise": dict(good, passed=2, failed=1)})))
            report, failures = self.tp.load_qualification(path, "a" * 64)
            self.assertIsNotNone(report)
            self.assertEqual(len(failures), 1, "a runtime failure blocks every view")
            # Bound to another coverage file: ignored, so qualified equals off.
            self.assertEqual(self.tp.load_qualification(path, "b" * 64), (None, []))
            self.assertEqual(self.tp.load_qualification(Path(tmp) / "absent.json", "a" * 64), (None, []))

    def test_schema_refusals(self):
        def bad(edit):
            policy = deepcopy(self.policy)
            edit(policy)
            with self.assertRaises((ValueError, KeyError, TypeError)):
                self.tp.validate(policy)
        bad(lambda p: p.update(format="hc-trust-policy/v1"))
        bad(lambda p: p.update(enabled=["air.pedersen"]))
        bad(lambda p: p.pop("repos"))
        first = lambda p: p["contracts"][0]  # noqa: E731
        bad(lambda p: first(p).update(route="proved"))
        bad(lambda p: first(p).update(route="audited"))
        bad(lambda p: first(p).update(audit=dict(status="performed", os_rev=None)))
        bad(lambda p: first(p).update(audit=dict(status="not-performed", os_rev="4e8183bc")))
        bad(lambda p: first(p).update(reduces_to=["model.unknown"]))
        bad(lambda p: first(p).update(reduces_to=[first(p)["id"]]))
        bad(lambda p: first(p).update(evidence=[dict(self.pin, sha256="xyz")]))
        bad(lambda p: first(p).update(evidence=[dict(self.pin, check="also")]))
        bad(lambda p: first(p).update(evidence=[{k: v for k, v in self.pin.items() if k != "theorem"}]))
        bad(lambda p: first(p).update(evidence=[dict(self.pin, repo="unknown-repo")]))
        bad(lambda p: first(p).pop("route"))
        bad(lambda p: first(p).update(production="yes"))

    def test_off_view_is_unchanged_by_the_other_views(self):
        uses = [[2, "external_air"], [4, "external_system"], [7, "external_cheatcode"], [9, "range_check"]]
        rows = [[2, "external_air", ["air.pedersen"]], [4, "external_system", ["starknet_os.syscall_io"]],
                [7, "external_cheatcode", ["host.cheatcode"]]]
        report = dict(rows=[None] * 10, obligations=uses, discharges=[], contract_discharges=rows)
        views = self.tp.views(self.policy)
        off = gate.premise_gaps("2.22.0", "mix", "reference", report, False)
        self.assertEqual(off, gate.premise_gaps("2.22.0", "mix", "reference", report, False, views["off"]))
        self.assertEqual(off, gate.premise_gaps("2.22.0", "mix", "reference", report, False, views["qualified"]))
        self.assertEqual(len(off), 4)
        self.assertEqual(len(gate.premise_gaps("2.22.0", "mix", "reference", report, False,
                                               views["production"])), 2)
        self.assertEqual(len(gate.premise_gaps("2.22.0", "mix", "reference", report, False,
                                               views["test-host"])), 1)

    def test_scope_table_counts_each_view(self):
        named = {"off": ["2.22.0/a/native: unproved external_air at statements 1", "op_1: missing bridge"],
                 "qualified": ["op_1: missing bridge"]}
        table = gate.scope_table(named)
        self.assertIn("2.22.0 | external_air | 1 | 0", table)
        self.assertIn("unversioned | missing bridge | 1 | 1", table)
        self.assertEqual(table[-1], "total | | 2 | 1")


if __name__ == "__main__":
    unittest.main()
