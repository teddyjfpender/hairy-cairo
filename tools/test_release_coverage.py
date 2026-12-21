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
                                   "statements": stmts, "type_declarations": []}).encode()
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
                            every_invocation=False, obligations=[], backend=deepcopy(receipt["backend"]),
                            rows=[[11, "function_call", None] if i in (20, 24) else
                                  [7, "bool_xor_impl", "hc-math/bool/v1"] for i in range(27)] + [None])
                for route, receipt in receipts.items()}
            row = dict(case=case, functions=2, statements=28, status="typed", signature_refusals=[],
                       source_proof=report, source_receipts=receipts, operations=operations,
                       native_sierra=self.program.decode(),
                       native_lir=dict(lir_sha256=native["lir"], certificate_sha256=native["lir_certificate"]),
                       semantics={route: self.typing("unique-raw") for route in receipts})
            self.report["profiles"][version] = dict(manifest_sha256=manifest, cases=[row], summary=dict(
                semantics={}, entry_runs={}, funded={}, charged_executions={}, network_executions={}))
        ids = ["bool_xor_impl"] + [f"op_{i}" for i in range(1, 288)]
        self.catalog = dict(upstream=gate.math.VERSION, ids=ids)
        self.math = dict(upstream=gate.math.VERSION, disjoint_groups=dict(bridge_and_local_witness=ids.copy()))

    @staticmethod
    def typing(mode):
        label, source = gate.auto.semantic.EXACTNESS[mode]
        return dict(returns=mode, scope="all-functions", exactness=label, exactness_theorem=source,
                    theorem="HairyCairoChecker.V1.Semantic.Accepted.sound")

    def gaps(self):
        with patch.object(gate.auto, "pinned", return_value=["boolean_ops"]), \
             patch.object(gate.auto.semantic, "verify", return_value={}), \
             patch.object(gate.auto.entry_coverage, "review", return_value={}), \
             patch.object(gate.auto.funded_coverage, "review", return_value={}), \
             patch.object(gate.auto.charged_runs, "review", return_value={}), \
             patch.object(gate.auto.charged_network, "review", return_value={}), \
             patch.object(gate.auto, "check_floor"), \
             patch.object(gate.auto, "check_scope_sites"), \
             patch.object(gate.auto, "check_operation_scope"), \
             patch.object(gate.auto.cursors, "verify"), \
             patch.object(gate.auto, "digest", side_effect=lambda f:
                          sha256(self.program).hexdigest() if f.name == "program.sierra.json" else "f" * 64), \
             patch.object(Path, "read_bytes", return_value=self.program):
            return gate.gaps(self.report, self.catalog, self.math, self.checker, self.rules)

    def gaps_with(self, policies, weaker):
        original = gate.gaps
        with patch.object(gate, "gaps", lambda *a: original(*a, policies, weaker)):
            return self.gaps()

    def incomplete(self, policies=frozenset(), modes=("exact-family", "exact-family")):
        """Split the typing rows, with the fixture's floor read as the given policies."""
        weaker = []
        assigned = dict(zip(("reference", "native"), modes, strict=True))
        with patch.object(gate.auto.semantic, "policy", lambda case, route, typed, outcomes: assigned[route]):
            issues = self.gaps_with(policies, weaker)
        return [i for i in issues if "incomplete typing" in i], weaker

    def family_rows(self):
        self.report["checker_sha256"] = "f" * 64
        rows = [p["cases"][0] for p in self.report["profiles"].values()]
        for row in rows:
            row.update(status="conditional", signature_refusals=[],
                       semantics={route: self.typing("exact-family") for route in gate.ROUTES})
        return rows

    def test_weaker_typing_policy_is_opt_in_and_reads_the_exactness_field(self):
        rows, on = self.family_rows(), frozenset({"typed-family"})
        self.assertEqual(self.incomplete(), ([f"{v}/boolean_ops: incomplete typing"
                                              for v in self.report["profiles"]], []))
        issues, weaker = self.incomplete(on)
        self.assertEqual((issues, len(weaker)), ([], len(rows)))
        self.assertTrue(all("exactness=exact-up-to-allocation on reference,native" in w for w in weaker))
        # The receipt alone is insufficient: the program must carry the family policy.
        for modes in ((None, None), ("exact-family", None), ("unique-raw", "unique-raw")):
            issues, weaker = self.incomplete(on, modes)
            self.assertEqual((len(issues), weaker), (len(rows), []))
        # A refusal on either route keeps the row open, and so does another status or scope.
        for route in gate.ROUTES:
            for change in (dict(refusal="OBL-SEMANTIC: x / y"),
                           dict(self.typing("exact-family"), scope="one-function"),
                           dict(self.typing("exact-family"), theorem="unchecked")):
                for row in rows:
                    row["semantics"][route] = change
                issues, weaker = self.incomplete(on)
                self.assertEqual((len(issues), weaker), (len(rows), []))
            for row in rows:
                row["semantics"][route] = self.typing("exact-family")
        # So does a refused signature that the family receipt cannot explain.
        for row in rows:
            row["signature_refusals"] = [dict(entry=0, gas_only=False, domains=["GasBuiltin"])]
        issues, weaker = self.incomplete(on)
        self.assertEqual((len(issues), weaker), (len(rows), []))
        for row in rows:
            row["signature_refusals"] = []
        for status in ("typed", "partial", "unsupported"):
            for row in rows:
                row["status"] = status
            self.assertEqual(len(self.incomplete(on)[0]), len(rows))
        with self.assertRaisesRegex(ValueError, "unknown weaker typing policy"):
            self.incomplete(frozenset({"relational"}))

    def test_an_exact_family_receipt_cannot_be_reported_as_deterministic(self):
        rows = self.family_rows()
        strong, strong_theorem = gate.auto.semantic.EXACTNESS["unique-raw"]
        forgeries = [("exactness", strong), ("exactness_theorem", strong_theorem), ("returns", "unique-raw"),
                     ("exactness", None), ("exactness", "exact"), ("exactness", ["deterministic"]), ("exactness", True),
                     ("returns", "relational"), ("returns", None), ("exactness_theorem", None)]
        for policies in (frozenset(), frozenset({"typed-family"})):
            for route in gate.ROUTES:
                for key, value in forgeries:
                    with self.subTest(route=route, key=key, value=value), self.assertRaises(ValueError):
                        rows[0]["semantics"][route] = dict(self.typing("exact-family"), **{key: value})
                        self.incomplete(policies)
                for key in ("exactness", "exactness_theorem", "returns"):
                    with self.subTest(route=route, missing=key), self.assertRaises(ValueError):
                        rows[0]["semantics"][route] = self.typing("exact-family")
                        del rows[0]["semantics"][route][key]
                        self.incomplete(policies)
                rows[0]["semantics"][route] = self.typing("exact-family")
        # Relabelling every field consistently still conflicts with the program's policy
        # (semantic.verify also rejects it before the gate reads any field).
        for row in rows:
            row["semantics"]["reference"] = self.typing("unique-raw")
        self.assertEqual(len(self.incomplete(frozenset({"typed-family"}))[0]), len(rows))

    def test_a_typed_reference_does_not_promote_its_native_route(self):
        """u512_divmod: deterministic reference, native exact only up to allocation."""
        rows, modes = self.family_rows(), ("unique-raw", "exact-family")
        for row in rows:
            row.update(status="typed")
            row["semantics"]["reference"] = self.typing("unique-raw")
        issues, weaker = self.incomplete(modes=modes)
        self.assertEqual((len(issues), weaker), (len(rows), []))
        self.assertTrue(all(i.endswith("incomplete typing (only exact-up-to-allocation on native)") for i in issues))
        issues, weaker = self.incomplete(frozenset({"typed-family"}), modes)
        self.assertEqual((issues, len(weaker)), ([], len(rows)))
        for row in rows:
            row["semantics"]["native"] = self.typing("unique-raw")
        self.assertEqual(self.incomplete(modes=("unique-raw", "unique-raw")), ([], []))

    def test_only_the_payload_result_may_lack_a_deterministic_domain(self):
        def declaration(n, generic, *members):
            return dict(id={"id": n}, long_id=dict(generic_id=generic, generic_args=[
                {"UserType": {"id": [n]}}, *({"Type": {"id": m}} for m in members)]))

        def function(entry, *results):
            return dict(entry_point=entry, signature=dict(param_types=[], ret_types=[{"id": r} for r in results]))
        program = dict(type_declarations=[
            declaration(1, "Struct"), declaration(2, "Array"), declaration(3, "Struct", 1, 2),
            declaration(4, "felt252"), declaration(5, "Struct", 4, 4), declaration(6, "GasBuiltin")],
            funcs=[function(0, 4), function(8, 3), function(12, 3), function(16, 5), function(20, 6, 3)])

        def refusal(entry, *domains, gas_only=False):
            return dict(entry=entry, gas_only=gas_only, domains=list(domains))
        good = refusal(8, "Struct")
        self.assertTrue(gate.family_signatures(program, []))
        self.assertTrue(gate.family_signatures(program, [good, refusal(12, "Struct")]))
        for bad in ([good, good], [refusal(9, "Struct")], [refusal(0, "Struct")], [refusal(16, "Struct")],
                    [refusal(20, "Struct")], [refusal(20, "GasBuiltin", "Struct")], [refusal(8, "Array")],
                    [refusal(8)], [refusal(8, "Struct", gas_only=True)], [dict(good, extra=1)], ["Array"],
                    [[8, "Struct"]], [refusal(False, "Struct")]):
            with self.subTest(bad=bad):
                self.assertFalse(gate.family_signatures(program, bad))

    def test_weaker_contracts_are_never_trusted_assumptions(self):
        """Accepting every trusted contract at once must not reach a weaker typing contract."""
        trust = gate.auto.ROOT / "tools/trust-policy.json"
        declared = json.loads(trust.read_text())["contracts"] if trust.exists() else []
        names = {x for c in declared for x in (c["id"], c["family"], *c.get("aliases", ()))}
        self.assertFalse(names & (set(gate.WEAKER) | set(gate.WEAKER.values())))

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


if __name__ == "__main__":
    unittest.main()
