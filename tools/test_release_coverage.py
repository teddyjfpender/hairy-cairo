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


def ownership(writes=(), fresh=(), verified=True, contract=False, sites=(), appends=(), append=False,
              makers=(), arena=False, dictionary=(), entries=(), calls=False, callers=()):
    """A pinned ownership receipt with its four contract fields."""
    return dict(deepcopy(gate.auto.OWNERSHIP), verified=verified, writes=list(writes),
                contract=dict(deepcopy(gate.auto.OWNERSHIP_CONTRACT), verified=contract,
                              sites=list(sites), makers=list(makers), fresh=list(fresh)),
                append=dict(deepcopy(gate.auto.OWNERSHIP_APPEND), verified=append, fresh=list(appends)),
                calls=dict(deepcopy(gate.auto.OWNERSHIP_CALLS), verified=calls, entries=list(callers),
                           fresh=list(appends)),
                arena=dict(deepcopy(gate.auto.OWNERSHIP_ARENA), verified=arena, entries=list(entries),
                           sites=list(dictionary)))


ALLOC = frozenset({gate.auto.ALLOCATOR})
BOTH = ALLOC | {gate.auto.PROVENANCE}
ENTRY = frozenset({gate.auto.ENTRY})
ARENA = frozenset({gate.auto.ARENA})


class Qualification(unittest.TestCase):
    def setUp(self):
        self.checker = Path(__file__)
        self.report = dict(format="hc-automatic-coverage/v2", mode="metered", production=False,
                           checker_sha256=gate.auto.digest(self.checker), profiles={})
        case = "boolean_ops"
        libfunc = {"id": {"id": 7}, "long_id": {"generic_id": "bool_xor_impl", "generic_args": []}}
        call = {"id": {"id": 11}, "long_id": {"generic_id": "function_call",
                "generic_args": [{"UserFunc": {"id": 101}}]}}
        child = dict(id={"id": 101}, params=[1, 2],
                     signature={"param_types": [{"id": 7}, {"id": 7}], "ret_types": [{"id": 7}]}, entry_point=0)
        parent = dict(id={"id": 702}, params=[], signature={"param_types": [], "ret_types": [{"id": 7}]}, entry_point=13)
        stmts = [{"Invocation": {"libfunc_id": {"id": 7}}}] * 27 + [{"Return": []}]
        for site in (20, 24):
            stmts[site] = {"Invocation": dict(libfunc_id={"id": 11}, args=[3, 5],
                                               branches=[dict(target="Fallthrough", results=[7])])}
        self.program = json.dumps({"type_declarations": [{"id": {"id": 7}, "long_id": {"generic_id": "Enum", "generic_args": []}}],
                                   "funcs": [child, parent], "libfunc_declarations": [libfunc, call],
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
                            every_invocation=False, obligations=[], backend=deepcopy(receipt["backend"]),
                            ownership=ownership(callers=[[101, [], []], [702, [], []]]),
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

    def gaps(self, assumed=frozenset()):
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
            return gate.gaps(self.report, self.catalog, self.math, self.checker, self.rules, assumed)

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

    def test_ownership_receipt_discharges_nothing(self):
        """Without the opt-in policy a verified receipt leaves every row."""
        receipt = ownership([0, 1, 2], [0, 2], contract=True, sites=[5, 9], appends=[1], append=True)
        rows = [[0, "array_new", None], [1, "array_append", None], [2, "into_box", None]]
        gate.auto.inspect_ownership(rows, receipt)
        report = dict(rows=rows, obligations=[[0, "allocation"], [2, "allocation"]], ownership=receipt)
        expected = ["2.22.0/array_ops/reference: unproved allocation at statements 0,2",
                    "2.22.0/array_ops/reference: unproved array ownership at statements 0,1"]
        for paired in (True, False):
            self.assertEqual(gate.premise_gaps("2.22.0", "array_ops", "reference", report, paired), expected)
            self.assertEqual(gate.premise_gaps("2.22.0", "array_ops", "reference", report, paired,
                                               frozenset(), [5, 9]), expected)
        for key, value in (("open", []), ("open", ["write freshness", "allocation"]), ("writes", [0, 1]),
                           ("premises", []), ("format", "hc-check/ownership/v4"), ("extra", True)):
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, "ownership receipt"):
                gate.auto.inspect_ownership(rows, dict(receipt, **{key: value}))

    def test_allocator_contract_is_opt_in(self):
        """Under alloc.segments alone the allocation line closes; array ownership does not."""
        rows = [[0, "array_new", None], [1, "array_append", None], [2, "into_box", None]]
        receipt = ownership([0, 1, 2], [0, 2], contract=True, sites=[9, 5], appends=[1], append=True)
        report = dict(rows=rows, obligations=[[0, "allocation"], [2, "allocation"]], ownership=receipt)
        ownership_line = "2.22.0/array_ops/reference: unproved array ownership at statements 0,1"
        allocation_line = "2.22.0/array_ops/reference: unproved allocation at statements 0,2"

        def on(report, sites=None, makers=None):
            gate.auto.inspect_ownership(report["rows"], report["ownership"])
            return gate.premise_gaps("2.22.0", "array_ops", "reference", report, True, ALLOC, sites, makers)
        self.assertEqual(on(report), [ownership_line])
        self.assertEqual(on(report, [5, 9]), [ownership_line])
        # Policy off, by default and with an unrelated id.
        self.assertEqual(gate.premise_gaps("2.22.0", "array_ops", "reference", report, True),
                         [allocation_line, ownership_line])
        self.assertEqual(gate.premise_gaps("2.22.0", "array_ops", "reference", report, True,
                                           frozenset({"air.pedersen"})), [allocation_line, ownership_line])
        # Extra (or missing) site against the CASM keeps the line.
        self.assertEqual(on(report, [5, 9, 12]), [allocation_line, ownership_line])
        self.assertEqual(on(report, [5]), [allocation_line, ownership_line])
        # Contract not verified, or the receipt not verified, keeps the line.
        for edit in (dict(contract=False), dict(verified=False)):
            with self.subTest(edit=edit):
                forged = dict(report, ownership=ownership([0, 1, 2], [0, 2], **{
                    "contract": True, "sites": [5, 9], "appends": [1], **edit}))
                self.assertEqual(on(forged), [allocation_line, ownership_line])
        # Unverifiable sites.
        forged = dict(report, ownership=ownership([0, 1, 2], [0, 2], contract=False, appends=[1]))
        forged["ownership"]["contract"].update(sites=None, makers=None)
        self.assertEqual(on(forged), [allocation_line, ownership_line])
        # Makers must be exactly those of the CASM too.
        made = dict(report, ownership=ownership([0, 1, 2], [0, 2], contract=True, sites=[5, 9], appends=[1],
                                                makers=[7]))
        self.assertEqual(on(made, [5, 9], [7]), [ownership_line])
        for makers in ([], [7, 8], [8]):
            self.assertEqual(on(made, [5, 9], makers), [allocation_line, ownership_line])
        # A blake2s statement is covered only when the receipt lists it.
        for name in ("blake2s_compress", "blake2s_finalize", "blake2s_compress_guarantees",
                     "blake2s_finalize_guarantees"):
            blake = dict(rows=rows + [[3, name, None]],
                         obligations=[[0, "allocation"], [2, "allocation"], [3, "allocation"]],
                         ownership=ownership([0, 1, 2], [0, 2, 3], contract=True, sites=[5, 9], appends=[1]))
            self.assertEqual(on(blake), [ownership_line])
            blake["ownership"]["contract"]["fresh"] = [0, 2]
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "contract sites differ"):
                on(blake)
        # Partial closure keeps the whole line: a forged smaller fresh list is refused.
        partial = dict(report, ownership=ownership([0, 1, 2], [0], contract=True, sites=[5, 9], appends=[1]))
        with self.assertRaisesRegex(ValueError, "contract sites differ"):
            on(partial)

    def test_append_freshness_needs_both_contracts(self):
        """Array ownership closes only for a verified append check under both ids."""
        rows = [[0, "array_new", None], [1, "array_append", None], [2, "into_box", None]]
        line = "2.22.0/array_ops/reference: unproved array ownership at statements 0,1"
        allocation = "2.22.0/array_ops/reference: unproved allocation at statements 0,2"

        def on(assumed, sites=None, extra=(), **edit):
            receipt = ownership([0, 1, 2], [0, 2] + [3] * len(extra), **{
                "contract": True, "sites": [5, 9], "appends": [1], "append": True, **edit})
            gate.auto.inspect_ownership(rows + list(extra), receipt)
            report = dict(rows=rows + list(extra), obligations=[[0, "allocation"], [2, "allocation"]],
                          ownership=receipt)
            return gate.premise_gaps("2.22.0", "array_ops", "reference", report, True, assumed, sites)
        self.assertEqual(on(BOTH, [5, 9]), [])
        self.assertEqual(on(ALLOC, [5, 9]), [line])
        # Provenance alone closes nothing: the proof also needs alloc.segments.
        self.assertEqual(on(BOTH - ALLOC, [5, 9]), [allocation, line])
        self.assertEqual(on(frozenset(), [5, 9]), [allocation, line])
        # The append check failed: only the allocation line closes.
        self.assertEqual(on(BOTH, [5, 9], append=False), [line])
        # Nothing closes over wrong sites or an unverified receipt.
        self.assertEqual(on(BOTH, [5]), [allocation, line])
        self.assertEqual(on(BOTH, [5, 9], verified=False), [allocation, line])
        # The append check refuses blake2s, so a receipt that claims both closes no array line.
        self.assertEqual(on(BOTH, [5, 9], extra=[[3, "blake2s_compress", None]]), [line])
        # An append without its allocator contract, and wrong statements, are refused.
        with self.assertRaisesRegex(ValueError, "without its contract"):
            on(BOTH, [5, 9], contract=False)
        for appends in ([], [0, 1], [2]):
            with self.subTest(appends=appends), self.assertRaisesRegex(ValueError, "append sites differ"):
                on(BOTH, [5, 9], appends=appends)
        receipt = ownership([0, 1, 2], [0, 2], contract=True, sites=[5, 9], appends=[1], append=True)
        for key, value in (("id", "alloc.segments"), ("premise", "HairyCairoSpec.Trust.Anything"),
                           ("requires", []), ("theorem", "HairyCairoChecker.V1.Append.other"),
                           ("discharges", []), ("verified", 1), ("status", "proved"), ("extra", True)):
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, "ownership receipt append"):
                gate.auto.inspect_ownership(rows, dict(receipt, append=dict(receipt["append"], **{key: value})))
        missing = dict(receipt)
        del missing["append"]
        with self.assertRaisesRegex(ValueError, "invalid ownership receipt"):
            gate.auto.inspect_ownership(rows, missing)
        # The receipt must match the declared policy.
        receipt["append"]["theorem"] = "HairyCairoChecker.V1.Append.other"
        with self.assertRaisesRegex(ValueError, "trust policy"):
            gate.premise_gaps("2.22.0", "array_ops", "reference",
                              dict(rows=rows, obligations=[], ownership=receipt), True, BOTH)

    def test_arrays_across_calls_need_the_entry_contract(self):
        """A verified calls check closes array ownership only under all three memory ids."""
        rows = [[0, "array_new", None], [1, "array_append", None], [2, "into_box", None]]
        line = "2.22.0/array_ops/reference: unproved array ownership at statements 0,1"
        allocation = "2.22.0/array_ops/reference: unproved allocation at statements 0,2"
        callers = [[7, [[-5, -4, 1]], [-3]]]

        def on(assumed, sites=(5, 9), extra=(), **edit):
            receipt = ownership([0, 1, 2], [0, 2] + [3] * len(extra), **{
                "contract": True, "sites": [5, 9], "appends": [1], "calls": True, "callers": callers, **edit})
            gate.auto.inspect_ownership(rows + list(extra), receipt)
            report = dict(rows=rows + list(extra), obligations=[[0, "allocation"], [2, "allocation"]],
                          ownership=receipt)
            return gate.premise_gaps("2.22.0", "array_ops", "reference", report, True, assumed, list(sites))
        self.assertEqual(on(BOTH | ENTRY), [])
        # Off by default, and never without the ids it requires.
        self.assertEqual(on(frozenset()), [allocation, line])
        self.assertEqual(on(ENTRY), [allocation, line])
        self.assertEqual(on(ENTRY | (BOTH - ALLOC)), [allocation, line])
        self.assertEqual(on(ENTRY | ALLOC), [line])
        # The caller's promise is not counted silently: without its id the line stays open.
        self.assertEqual(on(BOTH), [line])
        self.assertEqual(on(BOTH | ENTRY, calls=False), [line])
        self.assertEqual(on(BOTH | ENTRY, sites=[5]), [allocation, line])
        self.assertEqual(on(BOTH | ENTRY, verified=False), [allocation, line])
        self.assertEqual(on(BOTH | ENTRY, extra=[[3, "blake2s_compress", None]]), [line])
        # The entry contract adds nothing to an append check that passes without it.
        self.assertEqual(on(BOTH | ENTRY, append=True, calls=False), [])
        with self.assertRaisesRegex(ValueError, "calls verified without its contract"):
            on(BOTH | ENTRY, contract=False)
        for bad in (None, [[7, [], []], 3], [[7, []]], [["7", [], []]], [[7, [[-5, -3, 1]], []]],
                    [[7, [[-5, -4]], []]], [[7, [[-3, -2, 1]], []]], [[7, [], [0]]],
                    [[7, [[-5, -4, 1], [-5, -4, 1]], []]], [[7, [[-5, -4, 1]], [-4]]]):
            receipt = ownership([0, 1, 2], [0, 2], contract=True, sites=[5, 9], appends=[1], calls=True)
            receipt["calls"]["entries"] = bad
            with self.subTest(entries=bad), self.assertRaisesRegex(ValueError, "ownership receipt calls"):
                gate.auto.inspect_ownership(rows, receipt)
        receipt = ownership([0, 1, 2], [0, 2], contract=True, sites=[5, 9], appends=[1], calls=True)
        for key, value in (("id", "alloc.provenance"), ("premise", "HairyCairoSpec.Trust.Anything"),
                           ("requires", []), ("requires", ["alloc.segments"]), ("assumes", []),
                           ("assumes", gate.auto.ENTRY_ASSUMES[5:]), ("discharges", []), ("verified", 1),
                           ("theorem", "HairyCairoChecker.V1.Memory.memory_sound"), ("extra", True),
                           ("status", gate.auto.CONTRACT_STATUS), ("status", "proved"), ("fresh", [0])):
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, "ownership receipt calls"):
                gate.auto.inspect_ownership(rows, dict(receipt, calls=dict(receipt["calls"], **{key: value})))
        missing = dict(receipt)
        del missing["calls"]
        with self.assertRaisesRegex(ValueError, "invalid ownership receipt"):
            gate.auto.inspect_ownership(rows, missing)
        receipt["calls"]["theorem"] = "HairyCairoChecker.V1.Calls.other"
        with self.assertRaisesRegex(ValueError, "trust policy"):
            gate.premise_gaps("2.22.0", "array_ops", "reference",
                              dict(rows=rows, obligations=[], ownership=receipt), True, BOTH | ENTRY, [5, 9])

    def test_entry_arrays_follow_the_signature(self):
        """Owned arrays are parameters and struct fields, not snapshots, boxes or enums."""
        def decl(ident, generic, *args):
            return {"id": {"id": ident}, "long_id": {"generic_id": generic, "generic_args":
                    [{"Type": {"id": a}} for a in args]}}
        types = [decl(0, "felt252"), decl(1, "Array", 0), decl(2, "Snapshot", 1), decl(3, "Struct", 1, 0, 1),
                 decl(4, "Enum", 1), decl(5, "Box", 1), decl(6, "Struct", 3, 2)]
        program = {"type_declarations": types, "funcs": [
            {"id": {"id": i}, "signature": {"param_types": [{"id": t} for t in params], "ret_types": []}}
            for i, params in enumerate([[], [0], [1], [1, 1], [2], [3], [4, 5], [6, 1]])]}
        self.assertEqual(gate.auto.entry_arrays(program),
                         [[0, 0], [1, 0], [2, 1], [3, 2], [4, 0], [5, 2], [6, 0], [7, 3]])

    def test_allocator_contract_receipt_mutants(self):
        rows = [[0, "array_new", None], [1, "array_append", None], [2, "into_box", None]]
        receipt = ownership([0, 1, 2], [0, 2], contract=True, sites=[5, 9], appends=[1])
        gate.auto.inspect_ownership(rows, receipt)
        mutants = {
            "forged_id": ("id", "alloc.all"),
            "forged_premise": ("premise", "HairyCairoSpec.Trust.Anything"),
            "stale_theorem": ("theorem", "HairyCairoChecker.V1.Fresh.program_box_fresh"),
            "nothing_open": ("open", []),
            "more_discharged": ("discharges", ["write freshness", "array ownership"]),
            "extra_fresh_site": ("fresh", [0, 1, 2]),
            "missing_fresh_site": ("fresh", [2]),
            "verified_type": ("verified", 1),
            "bad_sites": ("sites", [-1]),
            "string_sites": ("sites", "5,9"),
            "bad_makers": ("makers", [-1]),
            "no_makers": ("makers", None),
            "extra_key": ("assumed", True),
            "stronger_status": ("status", "proved"),
        }
        for name, (key, value) in mutants.items():
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "ownership receipt"):
                gate.auto.inspect_ownership(rows, dict(receipt, contract=dict(receipt["contract"], **{key: value})))
        with self.assertRaisesRegex(ValueError, "ownership receipt"):
            gate.auto.inspect_ownership(rows, dict(receipt, contract=dict(receipt["contract"], sites=None)))
        missing = dict(receipt)
        del missing["contract"]
        with self.assertRaisesRegex(ValueError, "invalid ownership receipt"):
            gate.auto.inspect_ownership(rows, missing)

    def test_arena_condition_is_opt_in(self):
        """The dictionary lines close only for a verified arena field under arena.validated."""
        rows = [[0, "felt252_dict_new", None], [1, "felt252_dict_entry_get", None],
                [2, "felt252_dict_entry_finalize", None], [3, "felt252_dict_squash", None], [4, "array_new", None]]
        obligations = [[0, "external_arena"], [1, "external_dictionary"], [2, "external_dictionary"],
                       [3, "external_squash"], [4, "allocation"]]
        lines = [f"2.22.0/dict_felt/reference: unproved {scope} at statements {sites}" for scope, sites in (
            ("allocation", "4"), ("external_arena", "0"), ("external_dictionary", "1,2"), ("external_squash", "3"),
            ("array ownership", "4"))]

        def on(assumed, sites=None, **edit):
            receipt = ownership([4], [4], **{"contract": True, "sites": [5], "makers": [7], "append": True,
                                             "arena": True, "dictionary": [0, 1, 2, 3], "entries": [0], **edit})
            gate.auto.inspect_ownership(rows, receipt)
            return gate.premise_gaps("2.22.0", "dict_felt", "reference",
                                     dict(rows=rows, obligations=obligations, ownership=receipt),
                                     True, assumed, sites, [7])
        dictionary = lines[1:4]
        self.assertEqual(sorted(on(frozenset())), sorted(lines))
        # The arena condition closes the dictionary lines and nothing else.
        self.assertEqual(sorted(on(ARENA, [5])), sorted([lines[0], lines[4]]))
        # The memory contracts do not close them, alone or together.
        self.assertEqual(sorted(on(ALLOC, [5])), sorted(dictionary + [lines[4]]))
        self.assertEqual(sorted(on(BOTH, [5])), sorted(dictionary))
        self.assertEqual(on(BOTH | ARENA, [5]), [])
        # It does not depend on the allocator check, and an unverified field closes nothing.
        self.assertEqual(sorted(on(ARENA, [5, 6], contract=False, append=False)), sorted([lines[0], lines[4]]))
        self.assertEqual(sorted(on(ARENA, [5], arena=False)), sorted(lines))
        for sites in ([], [0, 1, 2], [0, 1, 2, 3, 4], [3, 2, 1, 0]):
            with self.subTest(sites=sites), self.assertRaisesRegex(ValueError, "arena sites differ"):
                on(ARENA, dictionary=sites)
        with self.assertRaisesRegex(ValueError, "without a dictionary or an entry"):
            on(ARENA, entries=[])
        with self.assertRaisesRegex(ValueError, "without a dictionary or an entry"):
            gate.auto.inspect_ownership([[4, "array_new", None]], ownership([0], [0], arena=True, entries=[0]))
        receipt = ownership([4], [4], arena=True, dictionary=[0, 1, 2, 3], entries=[0])
        for key, value in (("id", "alloc.segments"), ("name", "OTHER"), ("premise", "HairyCairoSpec.Trust.Anything"),
                           ("status", gate.auto.CONTRACT_STATUS), ("theorem", "HairyCairoChecker.V1.Dictionaries.other"),
                           ("discharges", []), ("alternative", None), ("verified", 1), ("entries", [-1]),
                           ("entries", None), ("extra", True)):
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, "ownership receipt arena"):
                gate.auto.inspect_ownership(rows, dict(receipt, arena=dict(receipt["arena"], **{key: value})))
        missing = dict(receipt)
        del missing["arena"]
        with self.assertRaisesRegex(ValueError, "invalid ownership receipt"):
            gate.auto.inspect_ownership(rows, missing)
        receipt["arena"]["theorem"] = "HairyCairoChecker.V1.Dictionaries.other"
        with self.assertRaisesRegex(ValueError, "trust policy"):
            gate.premise_gaps("2.22.0", "dict_felt", "reference",
                              dict(rows=rows, obligations=obligations, ownership=receipt), True, ARENA)

    def test_arena_entries_come_from_the_signatures(self):
        def ty(ident, name, *args):
            return dict(id={"id": ident}, long_id=dict(generic_id=name, generic_args=[{"Type": {"id": a}} for a in args]))

        def func(ident, params, rets):
            return dict(id={"id": ident}, signature=dict(param_types=[{"id": i} for i in params],
                                                         ret_types=[{"id": i} for i in rets]))
        program = dict(type_declarations=[ty(0, "felt252"), ty(1, "SegmentArena"), ty(2, "Felt252Dict", 0),
                                          ty(3, "Struct", 0, 2), ty(4, "Enum", 3), ty(5, "Struct", 1),
                                          ty(6, "Struct", 0)],
                       funcs=[func(10, [0, 1], [1, 6]), func(11, [1, 2], [1]), func(12, [1], [1, 3]),
                              func(13, [1, 4], [1]), func(14, [0], [0]), func(15, [1, 1], [1]), func(16, [5], [1]),
                              func(17, [1], [0])])
        self.assertEqual(gate.auto.arena_entries(program), [10])

    def test_trust_policy_declares_without_enabling(self):
        declared = gate.auto.trust_policy()
        self.assertEqual(set(declared), BOTH | ENTRY | ARENA)
        self.assertEqual(declared[gate.auto.ARENA], (
            {"external_arena", "external_dictionary", "external_squash"},
            gate.auto.OWNERSHIP_ARENA["theorem"], gate.auto.OWNERSHIP_ARENA["premise"]))
        scopes, theorem, premise = declared[gate.auto.ALLOCATOR]
        self.assertEqual((scopes, theorem, premise), ({"allocation"}, gate.auto.OWNERSHIP_CONTRACT["theorem"],
                                                      gate.auto.OWNERSHIP_CONTRACT["premise"]))
        self.assertEqual(declared[gate.auto.PROVENANCE], (
            {"array ownership"}, gate.auto.OWNERSHIP_APPEND["theorem"], gate.auto.OWNERSHIP_APPEND["premise"]))
        self.assertEqual(declared[gate.auto.ENTRY], (
            {"array ownership"}, gate.auto.OWNERSHIP_CALLS["theorem"], gate.auto.OWNERSHIP_CALLS["premise"]))
        self.assertEqual(gate.assumed_contracts([], False), frozenset())
        self.assertEqual(gate.assumed_contracts(["alloc.segments"], False), ALLOC)
        self.assertEqual(gate.assumed_contracts(["arena.validated"], False), ARENA)
        self.assertEqual(gate.assumed_contracts(["alloc.entry"], False), ENTRY)
        self.assertEqual(gate.assumed_contracts([], True), BOTH | ENTRY | ARENA)
        with self.assertRaises(SystemExit):
            gate.assumed_contracts(["alloc.everything"], False)
        policy = json.loads(gate.auto.TRUST_POLICY.read_text())
        for edit in (dict(enabled=["alloc.segments"]),
                     dict(modules={k: "0" * 64 for k in policy["modules"]}),
                     dict(modules={**policy["modules"], "spec/HairyCairoSpec/Casm/Access.lean": "0" * 64}),
                     dict(roots=policy["roots"][1:]),
                     dict(contracts=[dict(c, status="proved") for c in policy["contracts"]]),
                     # The extra bounds of the arena condition cannot be left out.
                     dict(contracts=[{k: v for k, v in c.items() if k != "assumes"} for c in policy["contracts"]]),
                     dict(contracts=[dict(c, assumes=c["assumes"][:-1]) if "assumes" in c else c
                                     for c in policy["contracts"]]),
                     # Nor can the caller's part of the entry contract, or the ids it needs.
                     dict(contracts=[dict(c, assumes=c["assumes"][5:]) if c["id"] == gate.auto.ENTRY else c
                                     for c in policy["contracts"]]),
                     dict(contracts=[dict(c, requires=[]) if c["id"] == gate.auto.ENTRY else c
                                     for c in policy["contracts"]]),
                     # Each premise keeps its own status: neither text stands for the other.
                     dict(contracts=[dict(c, status=gate.auto.ARENA_STATUS) for c in policy["contracts"]]),
                     dict(contracts=[dict(c, status=gate.auto.CONTRACT_STATUS) for c in policy["contracts"]])):
            with self.subTest(edit=edit), patch.object(Path, "read_text", return_value=json.dumps({**policy, **edit})), \
                    self.assertRaises(ValueError):
                gate.auto.trust_policy()
        self.assertIn("spec/HairyCairoSpec/Refine/Ownership.lean", policy["modules"])
        # The receipt's contract must match the declared policy.
        rows = [[2, "into_box", None]]
        report = dict(rows=rows, obligations=[[0, "allocation"]],
                      ownership=ownership([0], [0], contract=True, sites=[3]))
        report["ownership"]["contract"]["theorem"] = "HairyCairoChecker.V1.Write.other"
        with self.assertRaisesRegex(ValueError, "trust policy"):
            gate.premise_gaps("2.22.0", "boxes", "reference", report, True, ALLOC)

    def test_gate_reports_both_views(self):
        self.report["checker_sha256"] = "f" * 64
        for profile in self.report["profiles"].values():
            for route in ("reference", "native"):
                proof = profile["cases"][0]["operations"][route]
                proof["ownership"]["contract"]["verified"] = True
                proof["ownership"]["append"]["verified"] = True
        # gaps() patches digest, so load the pinned policy before it does.
        declared = gate.auto.trust_policy()
        for profile in self.report["profiles"].values():
            for row in profile["cases"]:
                row["native_casm"] = "{}"
        digest = sha256(b"{}").hexdigest()
        for profile in self.report["profiles"].values():
            for receipt in (profile["cases"][0]["operations"]["native"],
                            profile["cases"][0]["source_receipts"]["native"]):
                receipt["backend"]["casm_sha256"] = digest
            profile["cases"][0]["source_proof"]["native"]["sha256"]["casm"] = digest
        with patch.object(gate.auto, "alloc_sites", return_value=[]) as sites, \
                patch.object(gate.auto, "maker_sites", return_value=[]), \
                patch.object(gate.auto, "trust_policy", return_value=declared):
            self.assertEqual(self.gaps(), [])
            sites.assert_not_called()
            self.assertEqual(self.gaps(ALLOC), [])
            self.assertEqual(self.gaps(BOTH), [])
            self.assertTrue(sites.called)

    def test_native_allocation_hints_come_from_the_checked_casm(self):
        """The native route recomputes sites and makers from bytes the backend receipt binds."""
        hints = ["Core(Core(AllocSegment { dst: CellRef { register: AP, offset: 0 } }))",
                 "Core(Core(AllocFelt252Dict { segment_arena_ptr: Deref(CellRef { register: FP, offset: -3 }) }))",
                 "Starknet(SystemCall { system: Deref(CellRef { register: FP, offset: -3 }) })",
                 "Starknet(Cheatcode { selector: BigIntAsHex { value: 0 } })", "Core(Core(TestLessThan { }))"]
        casm = json.dumps(dict(instructions=[dict(pc=3 * i, hints=[h]) for i, h in enumerate(hints)]))
        self.assertEqual(gate.auto.alloc_sites(casm.encode()), [0])
        self.assertEqual(gate.auto.maker_sites(casm.encode()), [3, 6, 9])
        rows = [[0, "array_new", None]]
        good = sha256(casm.encode()).hexdigest()

        def on(row, digest=good, sites=(0,), makers=(3, 6, 9)):
            reports = {route: dict(backend=dict(casm_sha256="f" * 64 if route == "reference" else digest), rows=rows,
                                   obligations=[[0, "allocation"]], ownership=ownership(
                                       [0], [0], contract=route == "native", sites=sites, makers=makers))
                       for route in ("reference", "native")}
            with patch.object(gate.auto, "inspect_operations", return_value=(None, {})), \
                    patch.object(gate, "word_gaps", return_value=[]), \
                    patch.object(gate.auto, "digest", return_value="f" * 64), \
                    patch.object(gate.auto, "trust_policy", return_value=declared):
                _, lines = gate.operation_gaps("2.22.0", Path("base"), dict(
                    row, case="boxes", operations=reports, native_sierra="{}"), b"{}", {}, False, ALLOC)
            return [line for line in lines if "/native: unproved allocation" in line]
        declared = gate.auto.trust_policy()
        self.assertEqual(on(dict(native_casm=casm)), [])
        self.assertEqual(len(on(dict(native_casm=casm), sites=(0, 1))), 1)
        self.assertEqual(len(on(dict(native_casm=casm), makers=(3, 6))), 1)
        for row, digest in ((dict(), good), (dict(native_casm=casm + " "), good), (dict(native_casm=casm), "e" * 64)):
            with self.subTest(row=row), self.assertRaisesRegex(ValueError, "native CASM"):
                on(row, digest)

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
                         "stale", "production", "profile", "partial", "detached", "summary", "scope",
                         "no_ownership", "fresh_claimed", "premise_dropped", "theorem", "verified", "writes",
                         "no_contract", "contract_forged", "contract_fresh", "no_append", "append_forged",
                         "no_calls", "calls_forged", "calls_entries"):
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
                    elif edit == "no_ownership":
                        del proof["ownership"]
                    elif edit == "fresh_claimed":
                        proof["ownership"]["open"] = []
                    elif edit == "premise_dropped":
                        proof["ownership"]["premises"] = ["bounded addresses"]
                    elif edit == "theorem":
                        proof["ownership"]["theorem"] = "HairyCairoChecker.V1.Own.sound"
                    elif edit == "verified":
                        proof["ownership"]["verified"] = 1
                    elif edit == "writes":
                        proof["ownership"]["writes"] = [0]
                    elif edit == "no_contract":
                        del proof["ownership"]["contract"]
                    elif edit == "contract_forged":
                        proof["ownership"]["contract"]["id"] = "air.pedersen"
                    elif edit == "contract_fresh":
                        proof["ownership"]["contract"]["fresh"] = [0]
                    elif edit == "no_append":
                        del proof["ownership"]["append"]
                    elif edit == "append_forged":
                        proof["ownership"]["append"]["verified"] = True
                    elif edit == "no_calls":
                        del proof["ownership"]["calls"]
                    elif edit == "calls_forged":
                        proof["ownership"]["calls"]["verified"] = True
                    elif edit == "calls_entries":
                        # An array the signature does not have.
                        proof["ownership"]["calls"]["entries"][0][1] = [[-4, -3, 1]]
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
