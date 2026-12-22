"""Negative controls for the two pinned automatic semantic typing floors."""

import json
from copy import deepcopy
from pathlib import Path
import sys
import tempfile
from unittest import TestCase, main
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_automatic_coverage as coverage  # noqa: E402


class TestAutomaticCoverage(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.version = "2.19.6"
        cls.cases = coverage.pinned(cls.version, coverage.LEGACY)
        cls.baseline = {}
        for name in cls.cases:
            program = json.loads((coverage.LEGACY / name / "program.sierra.json").read_bytes())
            cls.baseline[name] = dict(case=name, functions=len(program["funcs"]),
                                      statements=len(program["statements"]),
                                      status="typed" if name in coverage.TYPED_FLOOR else "conditional")

    def check(self, **edits):
        rows = [dict(row, **edits.get(name, {})) for name, row in self.baseline.items()]
        coverage.check_floor(self.version, self.cases, rows)

    def test_preserve_cases_even_when_totals_rise(self):
        self.check()
        self.check(loop_sum=dict(status="typed"))
        for name in coverage.TYPED_FLOOR:
            with self.subTest(case=name), self.assertRaisesRegex(ValueError, "typing proof"):
                self.check(**{name: dict(status="conditional"), "loop_sum": dict(status="typed"),
                              "serde_roundtrip": dict(status="typed")})

    def test_no_conditional_downgrade(self):
        for status in ("partial", "unsupported", "unknown"):
            with self.subTest(status=status), self.assertRaisesRegex(ValueError, "backend proof"):
                self.check(loop_sum=dict(status=status))

    def test_word_settlement_requires_each_consumed_value_in_order(self):
        path = coverage.LEGACY / "bounded_guarantees" / "program.sierra.json"
        program = json.loads(path.read_bytes())
        rows = [None] * len(program["statements"])
        for i in range(10, 15):
            ident = program["statements"][i]["Invocation"]["libfunc_id"]["id"]
            rows[i] = [ident, "u128_to_u32_guarantees", "hc-math/word-witness/v1"] if i == 10 else [
                ident, "bounded_int_guarantee_verify", "hc-math/bounded/v1"]
        report = dict(rows=rows, backend=dict(proof_scopes=dict(deferred=1, range_check=4)))
        coverage.check_word_settlement(program, report)
        for i in range(10, 15):
            for part in ("omitted", "substituted", "branch", "wiring", "output"):
                with self.subTest(i=i, part=part), self.assertRaisesRegex(ValueError, "word settlement"):
                    p, q = deepcopy(program), deepcopy(report)
                    step = p["statements"][i]["Invocation"]
                    if part == "omitted":
                        q["rows"][i] = None
                    if part == "substituted":
                        q["rows"][i][2] = "hc-math/bounded/v0"
                    if part == "branch":
                        step["branches"][0]["target"] = {"Statement": i + 1}
                    if part == "wiring":
                        step["args"][-1]["id"] += 1
                    if part == "output":
                        step["branches"][0]["results"][0]["id"] += 1
                    coverage.check_word_settlement(p, q)
        for i in range(11, 15):
            wrong = deepcopy(program)
            wrong["statements"][i]["Invocation"]["args"][0]["id"] += 1
            with self.assertRaisesRegex(ValueError, "word settlement flow"):
                coverage.check_word_settlement(wrong, report)
        wrong = deepcopy(program)
        for d in wrong["libfunc_declarations"]:
            if d["long_id"]["generic_id"] == "bounded_int_guarantee_verify":
                d["long_id"]["generic_args"][1]["Value"][1][0] -= 1
        with self.assertRaisesRegex(ValueError, "word settlement declaration"):
            coverage.check_word_settlement(wrong, report)
        for scopes in [{}, dict(deferred=1, range_check=3), dict(range_check=4)]:
            with self.assertRaisesRegex(ValueError, "word settlement scope"):
                coverage.check_word_settlement(program, dict(report, backend=dict(proof_scopes=scopes)))

    def test_complete_constant_pair(self):
        rows = [[9, "felt252_const", "hc-math/literal/v1"], [8, "bytes31_const", "hc-math/literal/v1"],
                [7, "struct_construct", "hc-math/struct/v1"], [6, "store_temp", "hc-math/store/v1"], None]
        coverage.check_constant_operations(dict(rows=rows, every_invocation=True))
        for i in range(4):
            changed = rows.copy()
            changed[i] = rows[i][:2] + [None]
            with self.assertRaisesRegex(ValueError, "operation coverage"):
                coverage.check_constant_operations(dict(rows=changed, every_invocation=True))
        with self.assertRaisesRegex(ValueError, "operation coverage"):
            coverage.check_constant_operations(dict(rows=rows, every_invocation=False))

    def test_obligations_require_exact_order_and_multiplicity(self):
        sites = [[7, "withdraw_gas_all", None], None, [12, "array_new", None]]
        good = [[0, "runtime_return"], [0, "gas_metadata"], [0, "range_check"], [2, "allocation"]]
        counts = {label: 1 for _, label in good}
        coverage.inspect_obligations(sites, good, counts)
        for changed in (None, {}, [None], [[True, "allocation"]], [[0.0, "allocation"]],
                        [[1, "allocation"]], [[-1, "allocation"]], [[3, "allocation"]], [[0, "unknown"]],
                        [[0, []]], [[0, "range_check", 1]], good[::-1], good[:2] + good[1:],
                        good[:1] + [[0, "deferred"]] + good[1:], good[1:], good[:-1]):
            with self.subTest(changed=changed), self.assertRaises(ValueError):
                coverage.inspect_obligations(sites, changed, counts)
        for n in (True, 1.0, 0, 2, -1):
            with self.subTest(count=n), self.assertRaises(ValueError):
                coverage.inspect_obligations(sites, good, dict(counts, range_check=n))

    def test_scope_sites_are_bound_to_each_program(self):
        assignments = [("left", "a"*64, [[1, "range_check"]]), ("right", "b"*64, [[4, "range_check"]])]
        rows = [dict(case=name, operations={"reference": {
            "backend": {"sierra_sha256": digest}, "obligations": uses}}) for name, digest, uses in assignments]
        encoded = json.dumps([self.version, assignments], separators=(",", ":")).encode()
        pin = coverage.sha256(encoded).hexdigest()
        with patch.object(coverage, "REFERENCE_OBLIGATIONS", {self.version: pin, "2.22.0": pin}):
            coverage.check_scope_sites(self.version, rows[::-1])
            with self.assertRaisesRegex(ValueError, "indexed proof obligations"):
                coverage.check_scope_sites("2.22.0", rows)
            for edit in ("site", "case", "digest", "swap"):
                mutated = deepcopy(rows)
                a, b = [r["operations"]["reference"] for r in mutated]
                if edit == "site":
                    a["obligations"][0][0] += 1
                elif edit == "case":
                    mutated[1]["case"] = "other"
                elif edit == "digest":
                    b["backend"]["sierra_sha256"] = "c"*64
                else:
                    a["obligations"], b["obligations"] = b["obligations"], a["obligations"]
                with self.subTest(edit=edit), self.assertRaisesRegex(ValueError, "indexed proof obligations"):
                    coverage.check_scope_sites(self.version, mutated)

    def test_source_policy_is_an_exact_list(self):
        name = "bounded_guarantees"
        uses = [[10, "deferred"], [11, "range_check"], [12, "range_check"],
                [13, "range_check"], [14, "range_check"]]
        for route in coverage.ROUTES:
            coverage.check_source_sites(name, route, {"obligations": uses})
            for i in range(5):
                for delta in (-1, 1):
                    wrong = deepcopy(uses)
                    wrong[i][0] += delta
                    with self.assertRaisesRegex(ValueError, "source proof obligations"):
                        coverage.check_source_sites(name, route, {"obligations": wrong})
            for case, changed in [(name, []), (name, uses[::-1]), ("unknown", []), ("felt_arith", uses)]:
                with self.assertRaisesRegex(ValueError, "source proof obligations"):
                    coverage.check_source_sites(case, route, {"obligations": changed})
        for route in ("lir-sierra", "sierra", None):
            with self.assertRaisesRegex(ValueError, "source proof obligations"):
                coverage.check_source_sites(name, route, {"obligations": uses})

    def test_route_swapped_source_policy_fails(self):
        # A future program can have different reference and native lists.
        # Each route must match its own list, never the other route's.
        name = "bounded_guarantees"
        reference = [[10, "deferred"], [11, "range_check"]]
        native = [[11, "deferred"], [12, "range_check"]]
        policy = dict(coverage.SOURCE_OBLIGATIONS, **{name: {"reference": reference, "native": native}})
        calls = dict(coverage.SOURCE_CALLS, **{name: {"reference": [[20, 10]], "native": [[21, 10]]}})
        with patch.object(coverage, "SOURCE_OBLIGATIONS", policy), patch.object(coverage, "SOURCE_CALLS", calls):
            coverage.check_source_sites(name, "reference", {"obligations": reference})
            coverage.check_source_sites(name, "native", {"obligations": native})
            for route, uses in (("reference", native), ("native", reference)):
                with self.subTest(route=route), self.assertRaisesRegex(ValueError, "source proof obligations"):
                    coverage.check_source_sites(name, route, {"obligations": uses})
            coverage.check_source_scopes(name, "native", {"deferred": 1, "range_check": 1})
            for single in ([], {"reference": reference}, reference):
                with patch.dict(policy, {name: single}), self.assertRaisesRegex(ValueError, "proof scopes"):
                    coverage.check_source_scopes(name, "reference", {"deferred": 1, "range_check": 1})
            coverage.check_source_policy()
            program = {"libfunc_declarations": [], "funcs": [], "statements": []}
            with self.assertRaisesRegex(ValueError, "direct call"):
                coverage.check_calls(name, "native", program, {"direct_calls": [], "every_invocation": True})

    def test_version_mismatched_registration_fails(self):
        name = "boolean_ops"
        rows = [{"case": c, "source_proof": {}} for c in coverage.SOURCE_PROOFS]
        # Cases already registered on a single release (e.g. i128_ops on 2.22.0).
        single = {c for c in coverage.SOURCE_PROOFS if not all(
            coverage.registered(v, c) for v in coverage.MANIFESTS)}
        for version in coverage.MANIFESTS:
            coverage.check_source_rows(version, [r for r in rows if coverage.registered(version, r["case"])])
            if any(not coverage.registered(version, c) for c in single):
                with self.assertRaisesRegex(ValueError, "unexpected source proof"):
                    coverage.check_source_rows(version, rows)
        old = [r for r in rows if r["case"] not in single]
        only = dict(coverage.SOURCE_VERSIONS, **{name: ("2.22.0",)})
        with patch.object(coverage, "SOURCE_VERSIONS", only):
            coverage.check_source_policy()
            coverage.check_source_rows("2.22.0", rows)
            self.assertFalse(coverage.registered("2.19.6", name))
            with self.assertRaisesRegex(ValueError, "unexpected source proof"):
                coverage.check_source_rows("2.19.6", old)
            coverage.check_source_rows("2.19.6", [r for r in old if r["case"] != name])
            with self.assertRaisesRegex(ValueError, "unexpected source proof"):
                coverage.check_source_rows("2.22.0", [r for r in rows if r["case"] != name])
            with self.assertRaisesRegex(ValueError, "unregistered"):
                coverage.expected_metered("2.19.6", name, {}, False)
        for versions in [(), ("2.20.0",), ("2.22.0", "2.22.0"), ["2.22.0"]]:
            with patch.dict(coverage.SOURCE_VERSIONS, {name: versions}), \
                 self.subTest(versions=versions), self.assertRaisesRegex(ValueError, "releases"):
                coverage.check_source_policy()
        for table in ("SOURCE_VERSIONS", "SOURCE_METERING", "SOURCE_SUBSTITUTES"):
            reduced = {k: v for k, v in getattr(coverage, table).items() if k != name}
            with patch.object(coverage, table, reduced), self.subTest(table=table), \
                 self.assertRaisesRegex(ValueError, "policies changed"):
                coverage.check_source_policy()

    def test_derived_receipt_names_the_generic_model(self):
        name = "fixture"
        tables = {"SOURCE_PROOFS": (coverage.DERIVED, 1, 1), "SOURCE_VERSIONS": ("2.22.0",),
                  "SOURCE_METERING": "empty-gas-ledger", "TYPED_FLOOR": coverage.same_on_routes((3, 41)),
                  "SOURCE_CALLS": coverage.same_on_routes([[14, 0]]),
                  "SOURCE_OBLIGATIONS": coverage.same_on_routes([])}
        models = {name: "derived-core/v1"}
        hashes = dict.fromkeys(("source", "sierra", "casm", "certificate", "meta", "costs"), "a" * 64)
        with patch.dict(coverage.SOURCE_PROOFS, {name: tables["SOURCE_PROOFS"]}), \
                patch.dict(coverage.SOURCE_VERSIONS, {name: tables["SOURCE_VERSIONS"]}), \
                patch.dict(coverage.SOURCE_METERING, {name: tables["SOURCE_METERING"]}), \
                patch.dict(coverage.TYPED_FLOOR, {name: tables["TYPED_FLOOR"]}), \
                patch.dict(coverage.SOURCE_CALLS, {name: tables["SOURCE_CALLS"]}), \
                patch.dict(coverage.SOURCE_OBLIGATIONS, {name: tables["SOURCE_OBLIGATIONS"]}), \
                patch.dict(coverage.SOURCE_MODELS, models):
            receipt = coverage.expected_metered("2.22.0", name, hashes, False)
            self.assertEqual((receipt["program"], receipt["source_model"]), ("derived", "derived-core/v1"))
            self.assertEqual(receipt["backend"]["proof_scopes"], {})
            with self.assertRaisesRegex(ValueError, "unregistered"):
                coverage.expected_metered("2.19.6", name, hashes, False)
        # Closed programs keep their own label and carry no source model.
        closed = coverage.expected_metered("2.22.0", "felt_arith", hashes, False)
        self.assertEqual(closed["program"], "felt_arith")
        self.assertNotIn("source_model", closed)
        self.assertEqual([c for c in coverage.SOURCE_PROOFS if coverage.derived(c)], ["i128_ops", "sint_ops"])
        for case in ("i128_ops", "sint_ops"):
            integer = coverage.expected_metered("2.22.0", case, hashes, False)
            self.assertEqual((integer["program"], integer["source_model"]), ("derived", "derived-int/v1"))
            with self.assertRaisesRegex(ValueError, "unregistered"):
                coverage.expected_metered("2.19.6", case, hashes, False)

    def test_signed_scopes_are_route_specific(self):
        sites = {route: coverage.route_policy(coverage.SOURCE_OBLIGATIONS, "sint_ops", route)
                 for route in coverage.ROUTES}
        self.assertNotEqual(sites["reference"], sites["native"])
        for route, other in zip(coverage.ROUTES, reversed(coverage.ROUTES)):
            coverage.check_source_sites("sint_ops", route, {"obligations": sites[route]})
            coverage.check_source_scopes("sint_ops", route, {"range_check": 16})
            for wrong in [sites[other], sites[route][:-1], sites[route][::-1], [*sites[route], [500, "range_check"]]]:
                with self.assertRaisesRegex(ValueError, "source proof obligations"):
                    coverage.check_source_sites("sint_ops", route, {"obligations": wrong})

    def test_every_certified_alignment_is_refused(self):
        name = "i128_ops"
        coverage.check_source_policy()
        for broken in [{}, {name: "derived-int/v2"}, dict(coverage.SOURCE_MODELS, felt_arith="derived-core/v1")]:
            with patch.object(coverage, "SOURCE_MODELS", broken), \
                 self.assertRaisesRegex(ValueError, "models or alignments"):
                coverage.check_source_policy()
        hashes = {key: "a" * 64 for key in ("source", "observation", "sierra", "casm", "certificate", "meta", "costs")}
        native = {**{k: v for k, v in hashes.items() if k != "observation"}, "lir": "b" * 64,
                  "lir_certificate": "c" * 64}
        rows = coverage.SOURCE_ALIGNMENTS[name]
        report = dict(format="hc-test/source-int-core/v1", upstream="cairo-lang-2.22.0", production=False,
                      replays=21, refused=162, sha256=hashes, coordinated_alignments=rows["reference"])
        report["native"] = dict(sha256=native, replays=21, refused=162, detached_lir_refused=2,
                                coordinated_alignments=rows["native"])
        coverage.verify_source_report("2.22.0", name, report, hashes, None, native)
        short = dict(report, coordinated_alignments=rows["reference"][1:])
        missing = {k: v for k, v in report.items() if k != "coordinated_alignments"}
        for wrong in (short, missing):
            with self.assertRaisesRegex(ValueError, "proof binding"):
                coverage.verify_source_report("2.22.0", name, wrong, hashes, None, native)
        # Every row is changed once, together with its cost row, and restored.
        listed = rows["reference"]
        work = Path(self.enterContext(tempfile.TemporaryDirectory()))
        files = {"costs": work / "k.json", "certificate": work / "t.json"}
        aligned = [{"align": int(i in listed[::2])} for i in range(max(listed) + 1)]
        files["certificate"].write_text(json.dumps({"statements": aligned}))
        costs = [{"statement": i, "ap_change": aligned[i]["align"]} for i in listed]
        files["costs"].write_text(json.dumps({"ap_changes": costs}))
        seen = []

        def refused(changed):
            sites = json.loads(changed["certificate"].read_text())["statements"]
            prices = json.loads(changed["costs"].read_text())["ap_changes"]
            seen.append(([i for i, s in enumerate(sites) if s != aligned[i]],
                         [r["statement"] for r, old in zip(prices, costs) if r != old]))

        coverage.refuse_alignments("2.22.0", name, False, files, work, refused)
        self.assertEqual(seen, [([i], [i]) for i in listed])
        files["costs"].write_text(json.dumps({"ap_changes": costs[1:]}))
        with self.assertRaisesRegex(ValueError, "aligned statements changed"):
            coverage.refuse_alignments("2.22.0", name, False, files, work, refused)

    def test_address_cast_and_projection_scopes(self):
        sites = [[0, "range_check"], [11, "range_check"]]
        for route in coverage.ROUTES:
            coverage.check_source_sites("sn_addresses", route, {"obligations": sites})
            coverage.check_source_scopes("sn_addresses", route, {"range_check": 2})
            for wrong in [sites[::-1], [[2, "range_check"], [13, "range_check"]],
                          [[0, "range_check"], [0, "range_check"]]]:
                with self.assertRaisesRegex(ValueError, "source proof obligations"):
                    coverage.check_source_sites("sn_addresses", route, {"obligations": wrong})

    def test_three_conversions_in_order(self):
        sites = [[i, "range_check"] for i in (1, 13, 25)]
        for route in coverage.ROUTES:
            coverage.check_source_sites("conversions", route, {"obligations": sites})
            coverage.check_source_scopes("conversions", route, {"range_check": 3})
            for wrong in [sites[::-1], sites[:2], [sites[0], sites[0], sites[2]],
                          [[True, "range_check"], *sites[1:]], [*sites[:2], [24, "range_check"]]]:
                with self.subTest(wrong=wrong), self.assertRaisesRegex(ValueError, "source proof obligations"):
                    coverage.check_source_sites("conversions", route, {"obligations": wrong})

    def test_specializations_cannot_trade_coverage(self):
        # The generic ID and all summary counts stay the same.
        first = [81, "bounded_int_guarantee_verify", "hc-math/bounded/v1"]
        second = [97, "bounded_int_guarantee_verify", None]
        rows = [dict(case="fixture", operations={"reference": {"rows": [first, second, None]}})]
        encoded = json.dumps([["fixture", [first, second, None]]], separators=(",", ":")).encode()
        with patch.dict(coverage.REFERENCE_OPERATIONS, {self.version: coverage.sha256(encoded).hexdigest()}):
            coverage.check_operation_scope(self.version, rows)
            first[2], second[2] = second[2], first[2]
            with self.assertRaisesRegex(ValueError, "concrete operation coverage changed"):
                coverage.check_operation_scope(self.version, rows)

    def test_native_assignments_bind_sierra_and_each_site_independently(self):
        yes = [25, "store_temp", "hc-math/store/v1"]
        no = [31, "store_temp", None]
        refs = [[8, "store_temp", None], [9, "store_temp", "hc-math/store/v1"], None]
        row = dict(case="fixture", native_sierra='{"name":"T"}',
                   operations={"reference": {"rows": refs}, "native": {"rows": [yes, no, None]}})
        ref = json.dumps([["fixture", refs]], separators=(",", ":")).encode()
        digest = coverage.sha256(row["native_sierra"].encode()).hexdigest()
        data = [self.version, [["fixture", digest, [yes, no, None]]]]
        native = json.dumps(data, separators=(",", ":")).encode()
        with patch.object(coverage, "SOURCE_PROOFS", {"fixture": object()}), \
             patch.dict(coverage.REFERENCE_OPERATIONS, {self.version: coverage.sha256(ref).hexdigest()}), \
             patch.dict(coverage.NATIVE_OPERATIONS, {self.version: coverage.sha256(native).hexdigest()}):
            def check(item, paired=True):
                coverage.check_operation_scope(self.version, [item], paired=paired)
            check(row)
            other = deepcopy(row)
            first, second, _ = other["operations"]["native"]["rows"]
            first[2], second[2] = second[2], first[2]
            for item in [other, dict(row, native_sierra='{"name":"U"}')]:
                with self.assertRaisesRegex(ValueError, "native operation coverage changed"):
                    check(item)
            single = dict(case="fixture", operations={"reference": {"rows": refs}})
            check(single, paired=False)
            for item, paired in [(row, False), (single, True), (dict(single, native_sierra="{}"), False),
                                 (dict(row, native_sierra=None), True)]:
                with self.assertRaisesRegex(ValueError, "native operation scope"):
                    check(item, paired)

    def test_bitwise_evidence_cannot_claim_totality_or_change_heap_obligations(self):
        backend = dict(kernel=True, scope="complete", sierra_sha256="a" * 64)
        hashes = dict.fromkeys(["sierra", "casm", "certificate", "meta", "costs", "observation"], "a" * 64)
        claims = dict(upstream="cairo-lang-" + self.version, functions=4, statements=103,
                      scope="conditional-bitwise-caller", records=3, total_entries=3,
                      sierra="safe-exact-record-relation", casm="conditional-on-Automatic.Run",
                      panic_contents="not-modeled", production=False,
                      theorem="HairyCairoChecker.V1.AutomaticByte.check_sound",
                      provision="HairyCairoChecker.V1.AutomaticByte.provision",
                      memory="HairyCairoChecker.V1.AutomaticByte.check_cells",
                      requires="exact-bitwise-records-for-xor-on-success",
                      arithmetic="HairyCairoChecker.V1.AutomaticByte.check_xor")
        evidence = dict(claims, case="u8_math", hashes=hashes)
        receipt = dict(claims, format="hc-check/sierra-casm-byte-bitwise/v1", backend=backend)
        row = dict(case="u8_math", status="conditional", functions=4, statements=103,
                   operations={"reference": {"backend": backend}})

        def check(entry=row, proof=evidence, installed=receipt):
            coverage.byte_evidence(self.version, entry, proof, installed, hashes)

        check()
        for key, value in dict(status="typed", outcome_receipt=receipt, outcome_proof=evidence,
                               statements=102, functions=5, case="u32_math").items():
            with self.assertRaises(ValueError):
                check(dict(row, **{key: value}))
        for key in claims:
            with self.assertRaises(ValueError):
                check(proof=dict(evidence, **{key: None}))
            with self.assertRaises(ValueError):
                check(installed=dict(receipt, **{key: None}))
        for key in hashes:
            with self.assertRaises(ValueError):
                check(proof=dict(evidence, hashes=dict(hashes, **{key: "0" * 64})))
        for key, value in dict(records=2, total_entries=4, production=0, scope="all-functions-outcomes",
                               format="hc-check/sierra-casm-outcomes/v1", backend=dict(backend, kernel=1)).items():
            with self.assertRaises(ValueError):
                check(installed=dict(receipt, **{key: value}))

    def test_outcome_evidence_stays_separate_and_byte_bound(self):
        name = "panic_path"
        floor = {name: (5, 46, 2)}
        claims = dict(upstream="cairo-lang-2.19.6", functions=5, statements=46, scope="all-functions-outcomes",
                      sierra="total-exact-return-family", casm="conditional-on-Automatic.Run", production=False,
                      panic_contents="not-modeled", theorem="HairyCairoChecker.V1.AutomaticOutcome.check_sound")
        keys = ("sierra", "casm", "certificate", "meta", "costs", "observation")
        machine = dict(profile=self.version, runs=9, steps=89, allocations=7, entries=5, sha256="b"*64,
                       theorem="HairyCairoChecker.V1.AutomaticOutcome.Realized.total")
        payload = dict(entry=40, execution="HairyCairoChecker.Source.CompiledPayload.execute",
                       returns="HairyCairoChecker.Source.CompiledPayload.all_returns",
                       ownership="requires-prior-ownership")
        evidence = dict(claims, case=name, checked_error_arms=2, hashes=dict.fromkeys(keys, "b" * 64), machine=machine,
                        first_entry_theorem=None, terminal_payload=payload)
        backend = {"kernel": True, "scope": "complete"}
        receipt = dict(claims, format="hc-check/sierra-casm-outcomes/v1", backend=backend)
        row = dict(case=name, functions=5, statements=46, status="conditional", outcome_receipt=receipt,
                   operations={"reference": {"backend": backend}})

        def check(entry=row, proofs=(evidence,)):
            with patch.object(coverage, "OUTCOME_FLOOR", floor), patch.object(coverage, "digest", return_value="b"*64), \
                    patch.object(coverage, "OUTCOME_RUNS", {name: (9, 89, 7, "b"*64)}):
                coverage.verify_outcomes(self.version, Path("base"), Path("work"), [deepcopy(entry)],
                                         [json.dumps(proof) for proof in proofs])

        check()
        for edits in [dict(checked_error_arms=1), dict(machine={}), dict(first_entry_theorem="other"),
                      *[dict(terminal_payload={**payload, key: None}) for key in payload],
                      *[dict(machine={**machine, key: None}) for key in machine], dict(statements=45), dict(functions=4),
                      dict(panic_contents="proven"), dict(production=0), dict(sierra="unique"),
                      *[dict(hashes={**evidence["hashes"], k: "f" * 64}) for k in keys]]:
            with self.subTest(edits=edits), self.assertRaises(ValueError):
                check(proofs=[dict(evidence, **edits)])
        for edits in [dict(status="typed"), dict(outcome_receipt={}),
                      dict(outcome_receipt=dict(receipt, backend=dict(backend, kernel=False))),
                      dict(outcome_receipt=dict(receipt, format="hc-check/sierra-casm-typed/v1"))]:
            with self.subTest(edits=edits), self.assertRaises(ValueError):
                check(dict(row, **edits))
        for bad in ([], [evidence, evidence]):
            with self.assertRaises(ValueError):
                check(proofs=bad)

    def test_field_proof_binds_all_inputs_and_limits(self):
        names = ("source", "observation", "sierra", "casm", "certificate", "meta", "costs")
        hashes = {k: f"{n:064x}" for n, k in enumerate(names)}
        report = dict(format="hc-test/source-field/v1", upstream="cairo-lang-2.19.6",
                      production=False, replays=10, refused=202, sha256=hashes)
        coverage.verify_source_report(self.version, "felt_arith", report, hashes)
        changed = [dict(sha256={**hashes, k: "f" * 64}) for k in names]
        changed.extend([dict(production=True), dict(production=0), dict(upstream="cairo-lang-2.22.0"),
                        dict(replays=9), dict(refused=201), dict(extra="unbound")])
        for edit in changed:
            with self.subTest(edit=edit), self.assertRaisesRegex(ValueError, "field proof"):
                coverage.verify_source_report(self.version, "felt_arith", {**report, **edit}, hashes)
        vm = {**report, "vm_sha256": "a" * 64, "vm_refused": 873}
        coverage.verify_source_report(self.version, "felt_arith", vm, hashes, "a" * 64)
        for bad in (report, {**vm, "vm_sha256": "b" * 64}, {**vm, "vm_refused": 872}):
            with self.assertRaisesRegex(ValueError, "field proof"):
                coverage.verify_source_report(self.version, "felt_arith", bad, hashes, "a" * 64)
        native = {k: v for k, v in hashes.items() if k != "observation"}
        native.update(lir="b" * 64, lir_certificate="c" * 64)
        paired = dict(vm, native=dict(sha256=native, vm_sha256="a" * 64, vm_refused=873,
                                      replays=10, refused=202, detached_lir_refused=2))
        coverage.verify_source_report(self.version, "felt_arith", paired, hashes, "a" * 64, native)
        with self.assertRaisesRegex(ValueError, "field proof"):
            coverage.verify_source_report(self.version, "felt_arith", vm, hashes, "a" * 64, native)
        for key in native:
            changed = {**native, key: "d" * 64}
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, "field"):
                coverage.verify_source_report(self.version, "felt_arith", paired, hashes, "a" * 64, changed)

    def test_gas_group_bindings(self):
        case = "gas_balance"
        program = json.loads((coverage.LEGACY / case / "program.sierra.json").read_bytes())
        scopes = {"gas_metadata": 1}
        rules = ["gas-read", "gas-read", "struct", "store", "store"]
        rows = [[s["id"]["id"], s["long_id"]["generic_id"], f"hc-math/{rule}/v1"]
                for s, rule in zip(program["libfunc_declarations"], rules, strict=True)] + [None]
        report = dict(rows=rows, every_invocation=True, backend=dict(proof_scopes=scopes))
        for route in coverage.ROUTES:
            coverage.check_gas_observations(program, report, route)
        for bad in [{}, {"gas_metadata": True}, {"gas_metadata": 2}, {"gas_metadata": 1, "deferred": 1}]:
            with self.subTest(scopes=bad), self.assertRaisesRegex(ValueError, "proof scopes"):
                coverage.check_gas_observations(program, dict(report, backend=dict(proof_scopes=bad)), "native")
        for i in range(5):
            for key in ("args", "results", "rule"):
                code, probe = deepcopy(program), deepcopy(report)
                inv = code["statements"][i]["Invocation"]
                if key == "rule":
                    probe["rows"][i][2] = None
                else:
                    items = inv[key] if key == "args" else inv["branches"][0][key]
                    items[0]["id"] += 1
                with self.subTest(i=i, field=key), self.assertRaisesRegex(ValueError, "gas observation"):
                    coverage.check_gas_observations(code, probe, "reference")
        program["statements"][-1]["Return"].reverse()
        with self.assertRaisesRegex(ValueError, "gas result order"):
            coverage.check_gas_observations(program, report, "reference")

    def test_closed_and_open_scalar_calls(self):
        for case in ("ap_revocation", "int_consts", "conversions", "sn_addresses"):
            program = json.loads((coverage.LEGACY / case / "program.sierra.json").read_bytes())
            calls = coverage.SOURCE_CALLS[case]["reference"]
            proof = dict(every_invocation=True, direct_calls=calls)
            for route in coverage.ROUTES:
                self.assertEqual(coverage.check_calls(case, route, program, proof), calls)
            with self.assertRaisesRegex(ValueError, "targets"):
                coverage.check_calls(case, "lir-sierra", program, proof)
            for i, (site, _) in enumerate(calls):
                changed = deepcopy(program)
                inv = changed["statements"][site]["Invocation"]
                inv["args"].append({"id": 1})
                with self.subTest(case=case, site=site), self.assertRaisesRegex(ValueError, "arity"):
                    coverage.check_calls(case, "reference", changed, proof)
                other = deepcopy(proof)
                other["direct_calls"][i][1] += 1
                with self.subTest(case=case, site=site), self.assertRaisesRegex(ValueError, "targets"):
                    coverage.check_calls(case, "native", program, other)
            if case == "int_consts":
                swapped = deepcopy(program)
                first = swapped["statements"][54]["Invocation"]
                second = swapped["statements"][55]["Invocation"]
                first["libfunc_id"], second["libfunc_id"] = second["libfunc_id"], first["libfunc_id"]
                with self.assertRaisesRegex(ValueError, "targets"):
                    coverage.check_calls(case, "reference", swapped, proof)

    def test_exact_source_scopes(self):
        case = "bounded_guarantees"
        scopes = {"deferred": 1, "range_check": 4}
        for route in coverage.ROUTES:
            coverage.check_source_scopes(case, route, scopes)
        for bad in [{}, {"range_check": 4}, dict(scopes, range_check=3), dict(scopes, deferred=True),
                    dict(scopes, external_system=1)]:
            with self.subTest(scopes=bad), self.assertRaisesRegex(ValueError, "proof scopes"):
                coverage.check_source_scopes(case, "native", bad)
        for other in ["boolean_ops", "bounded_nonzero", "felt_arith", "legacy_constants",
                      "ap_revocation", "int_consts", "gas_balance", "conversions", "sn_addresses", "unknown"]:
            with self.subTest(case=other), self.assertRaisesRegex(ValueError, "proof scopes"):
                coverage.check_source_scopes(other, "reference", scopes)

    def test_address_alternates_are_mandatory_on_each_route(self):
        case = "sn_addresses"
        hashes = {key: f"{n:064x}" for n, key in enumerate(
            ("source", "observation", "sierra", "casm", "certificate", "meta", "costs"))}
        native = {k: v for k, v in hashes.items() if k != "observation"}
        native.update(lir="b"*64, lir_certificate="c"*64)
        for paired in [False, True]:
            report = dict(format="hc-test/source-addresses/v1", upstream="cairo-lang-2.19.6",
                          production=False, replays=32, refused=674, sha256=hashes)
            extra = dict(report, format="hc-test/address-witnesses/v1", replays=9, refused=9)
            if paired:
                report["native"] = dict(sha256=native, replays=32, refused=674, detached_lir_refused=2)
                extra["native"] = dict(report["native"], replays=9, refused=9)

            def check(proof):
                coverage.verify_source_report(self.version, case, proof, hashes, None, native if paired else None)

            check(dict(report, alternate_witnesses=extra))
            with self.assertRaisesRegex(ValueError, "proof binding"):
                check(report)
            for wrong in [dict(extra, sha256=native), dict(extra, refused=8), dict(extra, replays=8),
                          dict(extra, production=True), dict(extra, native=report)]:
                with self.subTest(paired=paired), self.assertRaisesRegex(ValueError, "proof binding"):
                    check(dict(report, alternate_witnesses=wrong))

    def test_complete_replays(self):
        hashes = {key: f"{n:064x}" for n, key in enumerate(
            ("source", "observation", "sierra", "casm", "certificate", "meta", "costs"))}
        native = {k: v for k, v in hashes.items() if k != "observation"}
        native.update(lir="b" * 64, lir_certificate="c" * 64)
        for case, name, replays, refused in (("boolean_ops", "boolean", 5, 123),
                                             ("bounded_nonzero", "bounded", 43, 286),
                                             ("legacy_constants", "constants", 1, 20),
                                             ("ap_revocation", "revocation", 10, 147),
                                             ("int_consts", "integers", 13, 322),
                                             ("gas_balance", "gas-balance", 9, 200),
                                             ("conversions", "conversions", 14, 453),
                                             ("bounded_guarantees", "guarantees", 20, 460)):
            report = dict(format=f"hc-test/source-{name}/v1", upstream="cairo-lang-2.19.6",
                          production=False, replays=replays, refused=refused, sha256=hashes)
            coverage.verify_source_report(self.version, case, report, hashes)
            peer = dict(sha256=native, replays=replays, refused=refused, detached_lir_refused=2)
            paired = dict(report, native=peer)

            def verify(value, vm=None):
                coverage.verify_source_report(self.version, case, value, hashes, vm, native)

            verify(paired)
            bad = [report, dict(paired, format="hc-test/source-field/v1"), dict(paired, production=True),
                   dict(paired, replays=replays - 1), dict(paired, refused=refused - 1),
                   dict(paired, native=dict(peer, replays=replays - 1)),
                   dict(paired, native=dict(peer, detached_lir_refused=1))]
            for key in hashes:
                bad.append(dict(paired, sha256={**hashes, key: "f" * 64}))
            for key in native:
                bad.append(dict(paired, native=dict(peer, sha256={**native, key: "f" * 64})))
            for i, value in enumerate(bad):
                with self.subTest(case=case, change=i), self.assertRaisesRegex(ValueError, "proof"):
                    verify(value)
            if case in ("bounded_guarantees", "ap_revocation", "int_consts", "gas_balance", "conversions"):
                with self.assertRaisesRegex(ValueError, "external VM"):
                    verify(paired, "a" * 64)
                continue
            n = {"boolean_ops": 474, "bounded_nonzero": 1717, "legacy_constants": 26}[case]
            external = {"vm_sha256": "a" * 64, "vm_refused": n}
            both = dict(paired, **external, native=dict(peer, **external))
            verify(both, "a" * 64)
            for bad in [paired, dict(both, vm_refused=n - 1), dict(both, vm_sha256="f" * 64),
                        dict(both, native=peer), dict(both, native=dict(both["native"], vm_refused=n - 1)),
                        dict(both, native=dict(both["native"], vm_sha256="f" * 64))]:
                with self.subTest(case=case), self.assertRaisesRegex(ValueError, "proof"):
                    verify(bad, "a" * 64)
            with self.assertRaisesRegex(ValueError, "proof"):
                verify(both)

    def test_fixed_denominator(self):
        rows = list(self.baseline.values())
        with self.assertRaisesRegex(ValueError, "coverage case"):
            coverage.check_floor(self.version, self.cases, rows[:-1])
        with self.assertRaisesRegex(ValueError, "coverage case"):
            self.check(loop_sum=dict(case="int_consts"))
        with self.assertRaisesRegex(ValueError, "typing proof"):
            self.check(ap_revocation=dict(functions=1), boolean_ops=dict(functions=3))
        for field in ("functions", "statements"):
            with self.assertRaisesRegex(ValueError, "denominator"):
                self.check(loop_sum={field: self.baseline["loop_sum"][field] + 1})
        with self.assertRaisesRegex(ValueError, "invalid program size"):
            self.check(loop_sum=dict(functions=True))


if __name__ == "__main__":
    main()
