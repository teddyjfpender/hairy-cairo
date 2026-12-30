"""Check the final coverage decision independently of compiler availability."""
from contextlib import contextmanager, redirect_stderr, redirect_stdout
from copy import deepcopy
from hashlib import sha256
import io
import json
import os
from pathlib import Path
import re
import shlex
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_release_coverage as gate  # noqa: E402
from _common import OTHER_VERSION  # noqa: E402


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


CALLS = [[20, 0], [24, 0]]


def call_fields(typing, counted=False):
    """Both receipt fields of the fixture's two direct calls. By default neither is proved to return."""
    calls = gate.returned_calls
    return dict(returned_calls=calls.field(CALLS, typing), counted_calls=calls.counted_field(CALLS if counted else [], typing))


class Qualification(unittest.TestCase):
    def setUp(self):
        self.checker = Path(__file__)
        self.report = dict(format="hc-automatic-coverage/v2", mode="metered", production=False,
                           release="2.22.0", checker_sha256=gate.auto.digest(self.checker), profiles={})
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
        self.rules = {"bool_xor_impl": frozenset(["hc-math/bool/v1"])}
        # The release report holds the single 2.22.0 profile. Build one for an
        # unsupported release too, only so tests can show that it is refused.
        self.profiles = {}
        [(release, pin)] = gate.auto.MANIFESTS.items()
        policy = dict(gate.auto.SOURCE_VERSIONS, boolean_ops=(OTHER_VERSION, release))
        for version, manifest in ((OTHER_VERSION, "e" * 64), (release, pin[0])):
            report = dict(format="hc-test/source-boolean/v1", upstream="cairo-lang-" + version,
                          production=False, replays=5, refused=123, sha256=hashes.copy(),
                          native=dict(sha256=native.copy(), replays=5, refused=123, detached_lir_refused=2))
            with patch.dict(gate.auto.MANIFESTS, {version: (manifest, 0)}), \
                 patch.object(gate.auto, "SOURCE_VERSIONS", policy):
                receipts = dict(reference=gate.auto.expected_metered(version, case, hashes, False),
                                native=gate.auto.expected_metered(version, case, native, True))
            operations = {
                route: dict(format="hc-check/operation-coverage/v5", scope="standalone-specializations",
                            upstream="cairo-lang-" + version, production=False, statements=28,
                            every_invocation=False, obligations=[], backend=deepcopy(receipt["backend"]),
                            gas_composition=dict(status="open", reason="OBL-GAS-COMPOSE: test"),
                            range_segment=dict(gate.auto.RANGE_SEGMENT, discharged=False, open_obligations=[],
                                               runtime_return=dict(gate.auto.RANGE_RETURN, required=False)),
                            ownership=ownership(callers=[[101, [], []], [702, [], []]]),
                            discharges=[], discharge_theorems={},
                            contract_discharges=[], contract_theorems={}, assumed_contracts={},
                            assurance="in-model",
                            **call_fields("unique-raw"),
                            rows=[[11, "function_call", None] if i in (20, 24) else
                                  [7, "bool_xor_impl", "hc-math/bool/v1"] for i in range(27)] + [None])
                for route, receipt in receipts.items()}
            row = dict(case=case, functions=2, statements=28, status="typed",
                       signature_refusals=[], native_signature_refusals=[],
                       source_proof=report, source_receipts=receipts, operations=operations,
                       native_sierra=self.program.decode(),
                       native_lir=dict(lir_sha256=native["lir"], certificate_sha256=native["lir_certificate"]),
                       semantics={route: self.typing("unique-raw") for route in receipts})
            self.profiles[version] = dict(manifest_sha256=manifest, cases=[row], summary=dict(
                semantics={}, entry_runs={}, funded={}, charged_executions={}, network_executions={}))
        self.report["profiles"]["2.22.0"] = self.profiles["2.22.0"]
        ids = ["bool_xor_impl"] + [f"op_{i}" for i in range(1, 288)]
        self.catalog = dict(upstream=gate.math.VERSION, ids=ids)
        self.math = dict(upstream=gate.math.VERSION, disjoint_groups=dict(bridge_and_local_witness=ids.copy()))

    @staticmethod
    def typing(mode):
        label, source = gate.auto.semantic.EXACTNESS[mode]
        return dict(returns=mode, scope="all-functions", exactness=label, exactness_theorem=source,
                    theorem="HairyCairoChecker.V1.Semantic.Accepted.sound")

    @contextmanager
    def isolated(self, digest, **read_bytes):
        """Run the gate on the fixture report: only its aggregate artifact reviews are replaced."""
        with patch.object(gate.auto, "pinned", return_value=["boolean_ops"]), \
             patch.object(gate.auto.semantic, "verify", return_value={}), \
             patch.object(gate.auto.entry_coverage, "review", return_value={}), \
             patch.object(gate.auto.funded_coverage, "review", return_value={}), \
             patch.object(gate.auto.charged_runs, "review", return_value={}), \
             patch.object(gate.auto.charged_network, "review", return_value={}), \
             patch.object(gate.auto, "check_floor"), \
             patch.object(gate.auto, "check_scope_sites"), \
             patch.object(gate.auto, "check_range_segments"), \
             patch.object(gate.auto, "check_discharge_sites"), \
             patch.object(gate.auto, "check_contract_sites"), \
             patch.object(gate.auto, "check_counted_calls"), \
             patch.object(gate.auto, "check_operation_scope"), \
             patch.object(gate.auto.cursors, "verify"), \
             patch.object(gate.auto, "digest", side_effect=digest), \
             patch.object(Path, "read_bytes", **read_bytes):
            yield

    def gaps(self, assumed=frozenset(), policies=frozenset(), weaker=None):
        with self.isolated(lambda f: sha256(self.program).hexdigest() if f.name == "program.sierra.json"
                           else "f" * 64, return_value=self.program):
            off, on = gate.gaps_both(self.report, self.catalog, self.math, self.checker, self.rules, assumed,
                                     policies, weaker)
            if not assumed and not policies:
                self.assertEqual(off, on, "with the default policy both views coincide")
            return on

    def command(self, *options):
        """Run the gate's own main with these options: (final message, stderr, written summary)."""
        real_digest, real_read = gate.auto.digest, Path.read_bytes
        catalog = json.loads(gate.math.CATALOG.read_bytes())
        evidence = dict(upstream=gate.math.VERSION,
                        disjoint_groups=dict(bridge_and_local_witness=list(catalog["ids"])))
        inventory = dict(groups=[dict(rules=rule, witnesses=[name]) for name, rules in self.rules.items()
                                 for rule in rules], strength=dict(additional=[]))

        # Source and observation also belong to the synthetic paired receipt.
        # Do not mix the fixture with a developer's local build/targets corpus.
        cases = {row["case"] for row in self.report["profiles"]["2.22.0"]["cases"]}

        def digest(path):
            if path == self.checker:
                return "f" * 64
            if path.parent.parent == gate.auto.CURRENT and path.parent.name in cases:
                if path.name == "program.sierra.json":
                    return sha256(self.program).hexdigest()
                if path.name in ("program.cairo", "program.casm.json", "run.json"):
                    return "f" * 64
            return real_digest(path)

        def read(path):
            return self.program if path.name == "program.sierra.json" else real_read(path)

        with tempfile.TemporaryDirectory() as tmp:
            coverage, summary = Path(tmp) / "metered-coverage.json", Path(tmp) / "summary.json"
            coverage.write_text(json.dumps(self.report))
            argv = ["check_release_coverage.py", str(coverage), str(self.checker), "--summary", str(summary), *options]
            message, out, err = None, io.StringIO(), io.StringIO()
            with self.isolated(digest, autospec=True, side_effect=read), \
                 patch.object(gate.math, "lean_inventory", return_value=inventory), \
                 patch.object(gate.math, "report", return_value=evidence), \
                 patch.object(gate.math, "check_snapshot"), patch.object(gate, "replay_gaps", return_value=[]), \
                 patch.object(sys, "argv", argv), redirect_stdout(out), redirect_stderr(err):
                try:
                    gate.main()
                except SystemExit as stop:
                    message = stop.code
            self.output = out.getvalue()
            return message, err.getvalue(), json.loads(summary.read_text()) if summary.exists() else None

    def gaps_with(self, policies, weaker, assumed=frozenset()):
        return self.gaps(assumed, policies, weaker)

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
        # So does a refused signature on either route that the family receipt cannot explain.
        for key in gate.auto.SIGNATURE_REFUSALS.values():
            for bad in ([dict(entry=0, gas_only=False, domains=["GasBuiltin"], types=[7])], "", None):
                for row in rows:
                    row[key] = bad
                issues, weaker = self.incomplete(on)
                self.assertEqual((len(issues), weaker), (len(rows), []))
            for row in rows:
                row[key] = []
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

    @staticmethod
    def payload_program():
        """Entry 8 returns the panic payload. Every other function returns a near miss or a felt."""
        def user(identity, **extra):
            return {"UserType": dict(id=identity, **extra)}

        def types(*members):
            return [{"Type": {"id": m}} for m in members]

        def declaration(n, generic, *arguments):
            return dict(id={"id": n}, long_id=dict(generic_id=generic, generic_args=list(arguments)))

        def function(entry, *results, params=()):
            return dict(entry_point=entry, signature=dict(param_types=[{"id": t} for t in params],
                                                          ret_types=[{"id": r} for r in results]))
        pair, other = user(gate.TUPLE_ID), gate.PANIC_ID[:-1] + [0]
        near = {
            "a user struct": declaration(20, "Struct", user(other), *types(1, 2)),
            "a struct named Tuple": declaration(21, "Struct", user(other, debug_name="Tuple"), *types(1, 2)),
            "an enum": declaration(22, "Enum", pair, *types(1, 2)),
            "another marker": declaration(23, "Struct", pair, *types(5, 2)),
            "a marker with a member": declaration(24, "Struct", pair, *types(6, 2)),
            "an enum marker": declaration(25, "Struct", pair, *types(7, 2)),
            "a felt marker": declaration(26, "Struct", pair, *types(4, 2)),
            "an array of integers": declaration(27, "Struct", pair, *types(1, 9)),
            "an array of payloads": declaration(28, "Struct", pair, *types(1, 10)),
            "a span": declaration(29, "Struct", pair, *types(1, 11)),
            "reversed members": declaration(30, "Struct", pair, *types(2, 1)),
            "a third member": declaration(31, "Struct", pair, *types(1, 2, 4)),
            "a missing array": declaration(32, "Struct", pair, *types(1)),
            "no nominal identity": declaration(33, "Struct", *types(1, 2)),
            "a value argument": declaration(34, "Struct", pair, *types(1), {"Value": 2}),
            "an undeclared array": declaration(35, "Struct", pair, *types(1, 99)),
            "an array itself": declaration(36, "Array", *types(4)),
            "an ambiguous argument": declaration(37, "Struct", dict(pair, Type={"id": 1}), *types(1, 2)),
            "an array of generic felts": declaration(38, "Struct", pair, *types(1, 13)),
        }
        program = dict(type_declarations=[
            declaration(1, "Struct", user(gate.PANIC_ID, debug_name="core::panics::Panic")),
            declaration(2, "Array", *types(4)), declaration(3, "Struct", user(gate.TUPLE_ID, debug_name="Tuple"),
                                                            *types(1, 2)),
            declaration(4, "felt252"),
            declaration(5, "Struct", user(other, debug_name="core::panics::Panic")),
            declaration(6, "Struct", user(gate.PANIC_ID), *types(4)),
            declaration(7, "Enum", user(gate.PANIC_ID)), declaration(8, "u128"),
            declaration(9, "Array", *types(8)), declaration(10, "Array", *types(3)),
            declaration(11, "Snapshot", *types(2)), declaration(12, "felt252", *types(4)),
            declaration(13, "Array", *types(12)), *near.values()],
            funcs=[function(0, 4), function(8, 3), function(12, 3), function(16, 4, 3), function(17, 3, 3),
                   function(18, 3, params=[20]), *(function(80 + t["id"]["id"], t["id"]["id"]) for t in near.values())])
        return program, {name: t["id"]["id"] for name, t in near.items()}

    @staticmethod
    def refused(entry, *types, domains=("Struct",), gas_only=False):
        return dict(entry=entry, gas_only=gas_only, domains=list(domains), types=list(types))

    def test_only_the_payload_result_may_lack_a_deterministic_domain(self):
        program, near = self.payload_program()
        refused = self.refused
        good = refused(8, 3)
        for fine in ([], [good], [good, refused(12, 3)]):
            self.assertTrue(gate.family_signatures(program, fine))
        for name, number in near.items():
            with self.subTest(shape=name):
                self.assertFalse(gate.panic_payload({t["id"]["id"]: t["long_id"]
                                                     for t in program["type_declarations"]}, number))
                self.assertFalse(gate.family_signatures(program, [refused(80 + number, number)]))
                self.assertFalse(gate.family_signatures(program, [good, refused(80 + number, number)]))
        for bad in ([good, good], [refused(9, 3)], [refused(0, 4)], [refused(0, 3)], [refused(16, 3)],
                    [refused(16, 4, 3)], [refused(17, 3, 3)], [refused(18, 20, 3)], [refused(18, 20)],
                    [refused(8, 3, domains=["Array"])], [refused(8, 3, domains=[])],
                    [refused(8, 3, domains=["GasBuiltin", "Struct"])], [refused(8, 3, gas_only=True)],
                    [refused(8)], [refused(8, 2)], [refused(8, 3, 3)], [refused(8, "3")], [refused(8, 3.0)],
                    [dict(good, types=3)], [{k: v for k, v in good.items() if k != "types"}],
                    [dict(good, extra=1)], ["Array"], [[8, "Struct"]], [refused(False, 4)],
                    None, "", {}, (good,)):
            with self.subTest(bad=bad):
                self.assertFalse(gate.family_signatures(program, bad))
        # An ambiguous declaration table cannot identify the payload.
        program["type_declarations"].append(deepcopy(program["type_declarations"][2]))
        self.assertFalse(gate.family_signatures(program, [good]))

    def test_payload_identities_are_the_ones_the_checker_compares(self):
        text = (gate.auto.ROOT / "checker/HairyCairoChecker/SierraCasm/AutomaticRegistry.lean").read_text()
        layout = text[text.index("private def layoutOf"):text.index("def successLayout")]
        for binding, identity in (("userId tuple", gate.TUPLE_ID), ("userId marker", gate.PANIC_ID)):
            self.assertIn(f"{binding} == some\n    {json.dumps(identity, separators=(',', ':'))}", layout)

    def test_each_route_explains_its_own_refusals(self):
        """A refusal is judged against its own route's program and strength, never the other route's."""
        name, on = "div_rem", {"reference": gate.WEAKER["typed-family"], "native": gate.WEAKER["typed-family"]}
        program, near = self.payload_program()
        empty = dict(type_declarations=program["type_declarations"], funcs=[])
        keys = gate.auto.SIGNATURE_REFUSALS
        row = dict(status="conditional", signature_refusals=[], native_signature_refusals=[],
                   semantics={route: self.typing("exact-family") for route in gate.ROUTES})
        good, bad = [self.refused(8, 3)], [self.refused(80 + near["a user struct"], near["a user struct"])]
        both = dict.fromkeys(gate.ROUTES, program)
        self.assertTrue(gate.typed_family(name, dict(row, **dict.fromkeys(keys.values(), good)), both, on))
        for route in gate.ROUTES:
            self.assertTrue(gate.typed_family(name, dict(row, **{keys[route]: good}), both, on))
            self.assertFalse(gate.typed_family(name, dict(row, **{keys[route]: bad}), both, on))
            # The entry exists only in the other route's program.
            self.assertFalse(gate.typed_family(name, dict(row, **{keys[route]: good}),
                                               dict(both, **{route: empty}), on))
            missing = {k: v for k, v in row.items() if k != keys[route]}
            with self.assertRaises(KeyError):
                gate.typed_family(name, missing, both, on)
        # u512_divmod: the deterministic reference admits no refusal, not even the payload.
        mixed = dict(on, reference=gate.auto.semantic.DETERMINISTIC)
        row.update(status="typed", semantics=dict(reference=self.typing("unique-raw"),
                                                  native=self.typing("exact-family")))
        self.assertTrue(gate.typed_family("u512_divmod", dict(row, native_signature_refusals=good), both, mixed))
        self.assertFalse(gate.typed_family("u512_divmod", dict(row, native_signature_refusals=bad), both, mixed))
        self.assertFalse(gate.typed_family("u512_divmod", dict(row, signature_refusals=good), both, mixed))

    def test_the_default_gate_reads_native_refusals(self):
        """A native refusal contradicts a deterministic native receipt, and a missing report is invalid."""
        self.report["checker_sha256"] = "f" * 64
        rows = [p["cases"][0] for p in self.report["profiles"].values()]
        for row in rows:
            row["native_signature_refusals"] = [self.refused(8, 3)]
        for policies in (frozenset(), frozenset({"typed-family"})):
            self.assertEqual(self.incomplete(policies, ("unique-raw", "unique-raw")),
                             ([f"{v}/boolean_ops: incomplete typing" for v in self.report["profiles"]], []))
        for row in rows:
            del row["native_signature_refusals"]
        with self.assertRaises(KeyError):
            self.incomplete()

    def test_weaker_contracts_are_never_trusted_assumptions(self):
        """No trusted contract carries the name of a weaker typing contract."""
        declared = json.loads(gate.auto.TRUST_POLICY.read_text())["contracts"]
        self.assertTrue(declared)
        names = {x for c in declared for x in (c["id"], c["family"], *c.get("aliases", ()))}
        self.assertFalse(names & (set(gate.WEAKER) | set(gate.WEAKER.values())))
        self.assertFalse(set(gate.auto.trust_policy()) & set(gate.WEAKER))

    def opt_in_rows(self):
        """Two rows only typed-family can close and, on each route, one line only a contract can."""
        self.report["checker_sha256"] = "f" * 64
        cases = self.report["profiles"]["2.22.0"]["cases"]
        for operation in cases[0]["operations"].values():
            operation["obligations"] = [[0, "range_check"], [1, "range_check"]]
            operation["backend"]["proof_scopes"] = {"range_check": 2}
            operation["range_segment"] = dict(gate.auto.RANGE_SEGMENT, discharged=True, open_obligations=[],
                                              runtime_return=dict(gate.auto.RANGE_RETURN, required=False))
        cases[0].update(status="conditional", semantics={r: self.typing("exact-family") for r in gate.ROUTES})
        # As native u512_divmod: only the native route is weaker.
        cases.append(dict(deepcopy(cases[0]), case="mixed_ops", status="typed", semantics=dict(
            reference=self.typing("unique-raw"), native=self.typing("exact-family"))))
        for row in cases:
            for route, operation in row["operations"].items():
                operation.update(call_fields(row["semantics"][route]["returns"]))
        modes = {("mixed_ops", "reference"): "unique-raw"}
        return patch.object(gate.auto.semantic, "policy",
                            lambda case, route, typed, outcomes: modes.get((case, route), "exact-family"))

    def test_command_preserves_detached_source_and_observation_gaps(self):
        self.report["checker_sha256"] = "f" * 64
        hashes = self.report["profiles"]["2.22.0"]["cases"][0]["source_proof"]["sha256"]
        for key in ("source", "observation"):
            with self.subTest(key=key), patch.dict(hashes, {key: "0" * 64}):
                message, _, summary = self.command("--assume-all")
                gap = f"2.22.0/boolean_ops: missing paired source proof (detached pinned {key})"
                self.assertIn(gap, message)
                self.assertIn(gap, summary["off"])
                self.assertIn(gap, summary["on"])

    def test_trusted_contracts_and_typed_family_are_independent_switches(self):
        """Run the real command under each switch, alone and together."""
        typing = ["2.22.0/boolean_ops: incomplete typing",
                  "2.22.0/mixed_ops: incomplete typing (only exact-up-to-allocation on native)"]
        ranges = [f"2.22.0/{case}/{route}: unproved range_check at statements 0,1"
                  for case in ("boolean_ops", "mixed_ops") for route in gate.ROUTES]
        # Every production contract: neither the test-only cheatcode host nor the caller requirement.
        contracts = sorted(set(gate.auto.trust_policy()) - {"host.cheatcode"} - gate.auto.CALLER_REQUIREMENTS)
        with self.opt_in_rows():
            views = {key: self.command(*options) for key, options in dict(
                default=(), contracts=("--assume-all",), family=("--policy", "typed-family"),
                both=("--assume-all", "--policy", "typed-family"),
                swapped=("--policy", "typed-family", "--assume-all"),
                named=("--assume", ",".join(contracts))).items()}
        for key, (message, err, summary) in views.items():
            with self.subTest(view=key):
                # Every view reports the same policy-off lines and still fails on the open ones.
                self.assertEqual(summary["off"], views["default"][2]["off"])
                self.assertEqual(message, "Open coverage obligations\n" + "\n".join(summary["on"]))
                self.assertIn(f"Trust policy off: {len(summary['off'])} open lines", err)
                self.assertEqual("Weaker typing policies on" in err, key in ("family", "both", "swapped"))
        off, trusted, family, both = (views[k][2] for k in ("default", "contracts", "family", "both"))
        self.assertEqual((off["assumed"], off["policies"], off["weaker"]), ([], [], []))
        self.assertEqual(off["on"], off["off"])
        self.assertLessEqual({*typing, *ranges}, set(off["on"]))
        # --assume-all enables every contract, never typed-family. Its rows stay open.
        self.assertEqual((trusted["assumed"], trusted["policies"], trusted["weaker"]), (contracts, [], []))
        self.assertEqual(trusted["on"], [line for line in off["on"] if line not in ranges])
        self.assertEqual([line for line in trusted["on"] if "incomplete typing" in line], typing)
        self.assertEqual(views["named"][2], trusted)
        # typed-family enables no contract. The range_check rows stay open.
        self.assertEqual((family["assumed"], family["policies"]), ([], ["typed-family"]))
        self.assertEqual(family["on"], [line for line in off["on"] if line not in typing])
        self.assertEqual([line.split(": ")[0] for line in family["weaker"]], ["2.22.0/boolean_ops", "2.22.0/mixed_ops"])
        # Together they close exactly what each closes alone, in either order.
        self.assertEqual(both["on"], [line for line in off["on"] if line in trusted["on"] and line in family["on"]])
        honest = ["alloc.provenance", "alloc.segments"]
        self.assertEqual(both, dict(off, on=both["on"], assumed=contracts, policies=["typed-family"],
                                    weaker=family["weaker"], honest_runs_only=honest,
                                    direct_calls=both["direct_calls"],
                                    status=dict.fromkeys(honest, gate.auto.CONTRACT_STATUS)))
        # The summary and the output say which selected contracts hold for honest runs only.
        self.assertEqual([views[k][2]["honest_runs_only"] for k in ("default", "contracts", "family")], [[], honest, []])
        for key, (_, err, summary) in views.items():
            self.assertEqual("alloc.provenance,alloc.segments: " + gate.auto.CONTRACT_STATUS in err,
                             bool(summary["honest_runs_only"]), key)
        self.assertEqual(views["swapped"][2], both)

    def test_typed_family_cannot_be_named_as_a_contract(self):
        """The command refuses the name before it reports any view, alone or beside real contracts."""
        with self.opt_in_rows():
            for options in (("--assume", "typed-family"), ("--assume=typed-family",),
                            ("--assume", "air.range_check,typed-family"),
                            ("--assume", "air.range_check", "--assume", "typed-family"),
                            ("--assume-all", "--assume", "typed-family"),
                            ("--policy", "typed-family", "--assume", "typed-family")):
                with self.subTest(options=options):
                    message, err, summary = self.command(*options)
                    self.assertRegex(str(message), "^unknown trusted contract typed-family; declared: ")
                    self.assertEqual((err, summary), ("", None))
            message, _, summary = self.command("--assume", gate.WEAKER["typed-family"])
            self.assertRegex(str(message), "^unknown trusted contract exact-up-to-allocation;")
            self.assertIsNone(summary)
            # The converse: a contract is not a typing policy.
            for name in ("air.range_check", "all", ""):
                with self.subTest(policy=name):
                    message, err, summary = self.command("--policy", name)
                    self.assertEqual((message, summary), (2, None))
                    self.assertIn("invalid choice", err)

    def preflight(self, *settings):
        """The policy options make production-preflight passes to the gate. Prints the recipe, runs nothing."""
        env = {k: v for k, v in os.environ.items() if k not in ("MAKEFLAGS", "MFLAGS", "MAKELEVEL", "HC_ASSUME", "HC_VIEW")}
        proc = subprocess.run(["make", "--no-print-directory", "-n", "-o", "check", "production-preflight", *settings],
                              cwd=gate.auto.ROOT, env=env, text=True, capture_output=True, timeout=60, check=True)
        # The recipe before it runs contract-qualification, which writes evidence and selects no policy.
        recipes = [line for line in proc.stdout.replace("\\\n", " ").splitlines() if "check_release_coverage.py" in line]
        self.assertEqual(len(recipes), 1)
        words = shlex.split(recipes[0])
        self.assertEqual(words[:3], ["python3", "-I", "tools/check_release_coverage.py"])
        # Fixed, and no policy: the runner the contract report must come from.
        self.assertEqual(words[5:7], ["--o2-run", "build/runners/release/o2-run"])
        return words[7:]

    def test_hc_assume_cannot_enable_typed_family(self):
        """HC_ASSUME reaches only --assume, so make refuses the name as the command does."""
        self.assertEqual(self.preflight(), [])
        self.assertEqual(self.preflight("HC_ASSUME=air.range_check"), ["--assume", "air.range_check"])
        with self.opt_in_rows():
            for value in ("typed-family", "air.range_check,typed-family"):
                options = self.preflight("HC_ASSUME=" + value)
                self.assertEqual(options, ["--assume", value])
                message, _, summary = self.command(*options)
                self.assertRegex(str(message), "^unknown trusted contract typed-family;")
                self.assertIsNone(summary)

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

    def test_gas_composition_discharges_only_its_exact_scope(self):
        uses = [[1, "gas_metadata"], [3, "gas_metadata"], [3, "range_check"]]
        full = dict(status="discharged", theorem=gate.auto.GAS_COMPOSITION_THEOREM,
                    sites=[uses[0], uses[1]], lf_cost="ok", lf_cost_theorem=gate.auto.GAS_TARIFF_THEOREM,
                    precondition=gate.auto.GAS_PRECONDITION)
        for route in ("reference", "native"):
            for name, receipt, discharged in [
                    ("loop_sum", full, True),
                    ("loop_sum", dict(full, sites=[uses[0]]), False),
                    ("loop_sum", dict(full, sites=[uses[1], uses[0]]), False),
                    ("loop_sum", dict(full, theorem="other"), False),
                    ("loop_sum", dict(full, lf_cost="unchecked"), False),
                    ("loop_sum", dict(full, precondition="gas+wallet(entry)<2^64"), False),
                    ("loop_sum", {k: v for k, v in full.items() if k != "lf_cost_theorem"}, False),
                    ("loop_sum", dict(status="open", reason="OBL-GAS-COMPOSE: OBL-LF-COST: statement 4"), False),
                    ("loop_sum", dict(status="open", reason="OBL-GAS-COMPOSE: syscall"), False),
                    ("loop_sum", None, False)]:
                report = dict(rows=[None]*6, obligations=deepcopy(uses))
                if receipt is not None:
                    report["gas_composition"] = deepcopy(receipt)
                before = len(gate.COMPOSED)
                gaps = gate.premise_gaps("2.22.0", name, route, report, False)
                with self.subTest(route=route, receipt=receipt):
                    self.assertEqual(report["obligations"], uses)
                    self.assertIn(f"2.22.0/{name}/{route}: unproved range_check at statements 3", gaps)
                    self.assertEqual(any("gas_metadata" in g for g in gaps), not discharged)
                    self.assertEqual(len(gate.COMPOSED) - before, int(discharged))

    def test_syscall_host_rows_count_only_on_opt_in(self):
        uses = [[1, "gas_metadata"], [3, "gas_metadata"]]
        plain = dict(status="discharged", theorem=gate.auto.GAS_COMPOSITION_THEOREM,
                     sites=deepcopy(uses), lf_cost="ok", lf_cost_theorem=gate.auto.GAS_TARIFF_THEOREM,
                     precondition=gate.auto.GAS_PRECONDITION)
        host = dict(plain, status=gate.auto.GAS_CONDITIONAL_STATUS,
                    host_assumption=gate.auto.GAS_HOST_ASSUMPTION, host_predicate=gate.auto.GAS_HOST_PREDICATE,
                    host_contract=gate.auto.GAS_HOST_CONTRACT, host_sites=[2])
        # The host contract is the trust-policy id starknet_os.syscall_gas, off by default.
        self.assertNotIn(gate.auto.GAS_HOST_POLICY, gate.assumed_contracts([], False))
        self.assertIn(gate.auto.GAS_HOST_POLICY, gate.auto.trust_policy())
        for route in ("reference", "native"):
            for accept, receipt, counted in [
                    (False, host, None), (True, host, "contract"), (True, plain, "plain"), (False, plain, "plain"),
                    (True, dict(host, host_assumption="other"), None),
                    (True, dict(host, host_predicate="True"), None),
                    (True, dict(host, sites=[uses[0]]), None),
                    (True, dict(host, lf_cost="unchecked"), None),
                    (True, dict(host, theorem="other"), None),
                    (True, dict(host, status="conditional-on-Contracts"), None)]:
                report = dict(rows=[None]*6, obligations=deepcopy(uses), gas_composition=deepcopy(receipt))
                counts = [len(gate.COMPOSED), len(gate.COMPOSED_HOST), len(gate.HOST_PENDING)]
                assumed = frozenset({gate.auto.GAS_HOST_POLICY}) if accept else frozenset()
                gaps = gate.premise_gaps("2.22.0", "sn_storage", route, report, False, assumed)
                with self.subTest(route=route, accept=accept, receipt=receipt):
                    self.assertEqual(any("gas_metadata" in g for g in gaps), counted is None)
                    self.assertEqual(len(gate.COMPOSED) - counts[0], int(counted == "plain"))
                    self.assertEqual(len(gate.COMPOSED_HOST) - counts[1], int(counted == "contract"))
                    pending = receipt is host and not accept
                    self.assertEqual(len(gate.HOST_PENDING) - counts[2], int(pending))

    def test_segment_arena_rows_need_every_named_contract(self):
        uses = [[1, "gas_metadata"], [3, "gas_metadata"]]
        base = dict(status=gate.auto.GAS_CONDITIONAL_STATUS, theorem=gate.auto.GAS_COMPOSITION_THEOREM,
                    sites=deepcopy(uses), lf_cost="ok", lf_cost_theorem=gate.auto.GAS_TARIFF_THEOREM,
                    precondition=gate.auto.GAS_PRECONDITION)
        host = dict(host_assumption=gate.auto.GAS_HOST_ASSUMPTION, host_predicate=gate.auto.GAS_HOST_PREDICATE,
                    host_contract=gate.auto.GAS_HOST_CONTRACT, host_sites=[2])
        arena = dict(arena_assumption=gate.auto.GAS_ARENA_ASSUMPTION,
                     arena_predicate=gate.auto.GAS_ARENA_PREDICATE,
                     arena_contract=gate.auto.GAS_ARENA_CONTRACT, arena_sites=[0, 4])
        only, both = dict(base, **arena), dict(base, **host, **arena)
        # Each contract is its own trust-policy id, off by default. runtime.segment_arena is another contract.
        ids = (gate.auto.GAS_HOST_POLICY, gate.auto.GAS_ARENA_POLICY)
        self.assertEqual(gate.assumed_contracts([], False), frozenset())
        self.assertLessEqual(set(ids), set(gate.auto.trust_policy()))
        others = frozenset(gate.auto.trust_policy()) - set(ids)
        self.assertIn("runtime.segment_arena", others)
        for syscall, segment, receipt, counted, pending in [
                (False, False, only, False, True), (True, False, only, False, True),
                (False, True, only, True, False), (True, True, only, True, False),
                (False, False, both, False, True), (True, False, both, False, True),
                (False, True, both, False, True), (True, True, both, True, False),
                (False, True, dict(base, **host), False, True),
                (True, True, base, False, False),  # conditional, but names no contract
                (True, True, dict(only, arena_assumption="other"), False, False),
                (True, True, dict(both, arena_predicate="True"), False, False),
                (True, True, dict(both, host_assumption="other"), False, False),
                (True, True, dict(both, sites=[uses[0]]), False, False)]:
            report = dict(rows=[None]*6, obligations=deepcopy(uses), gas_composition=deepcopy(receipt))
            counts = [len(gate.COMPOSED), len(gate.COMPOSED_HOST), len(gate.HOST_PENDING)]
            assumed = others | {i for i, on in zip(ids, (syscall, segment)) if on}
            gaps = gate.premise_gaps("2.22.0", "dict_felt", "native", report, False, assumed)
            with self.subTest(syscall=syscall, segment=segment, receipt=receipt):
                self.assertEqual(any("gas_metadata" in g for g in gaps), not counted)
                self.assertEqual(len(gate.COMPOSED), counts[0])
                self.assertEqual(len(gate.COMPOSED_HOST) - counts[1], int(counted))
                self.assertEqual(len(gate.HOST_PENDING) - counts[2], int(pending))

    def test_gas_composition_receipt_is_validated_in_the_gate(self):
        self.report["checker_sha256"] = "f" * 64
        cases = self.report["profiles"]["2.22.0"]["cases"]
        original = deepcopy(cases[0])
        for route in ("reference", "native"):
            backend = original["operations"][route]["backend"]
            good = dict(status="discharged", theorem=gate.auto.GAS_COMPOSITION_THEOREM, sites=[],
                        entries=[[0, 0, [0] * 7], [13, 0, [0] * 7]], precondition=gate.auto.GAS_PRECONDITION,
                        price_cap=gate.auto.GAS_PRICE_CAP, lf_cost="ok",
                        lf_cost_theorem=gate.auto.GAS_TARIFF_THEOREM, lf_cost_scope=gate.auto.GAS_TARIFF_SCOPE,
                        **{k: backend[k] for k in ("sierra_sha256", "meta_sha256", "costs_sha256")})
            cases[0] = deepcopy(original)
            cases[0]["operations"][route]["gas_composition"] = good
            self.assertFalse(any("invalid operation" in i for i in self.gaps()))
            for edit in ("theorem", "digest", "extra_site", "status", "v2", "unchecked_cost", "no_cost_theorem"):
                cases[0] = deepcopy(original)
                proof = cases[0]["operations"][route]
                forged = deepcopy(good)
                if edit == "theorem":
                    forged["theorem"] = "HairyCairoChecker.Gas.Compose.Composed.sound"
                elif edit == "digest":
                    forged["costs_sha256"] = "0" * 64
                elif edit == "extra_site":
                    forged["sites"] = [[0, "gas_metadata"]]
                elif edit == "status":
                    forged = dict(status="discharged")
                elif edit == "unchecked_cost":
                    forged["lf_cost"] = "unchecked"
                elif edit == "no_cost_theorem":
                    del forged["lf_cost_theorem"]
                else:
                    proof["format"] = "hc-check/operation-coverage/v2"
                proof["gas_composition"] = forged
                with self.subTest(route=route, edit=edit):
                    self.assertTrue(any("invalid operation" in i for i in self.gaps()))
        cases[0] = original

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
        for route in ["reference", "native"]:
            report = {"rows": [None]*15,
                      "obligations": deepcopy(gate.auto.SOURCE_OBLIGATIONS["bounded_guarantees"][route])}
            def problems(paired, name="bounded_guarantees"):
                return gate.premise_gaps("2.22.0", name, route, report, paired)
            self.assertEqual(problems(True), [])
            self.assertEqual(len(problems(False)), 2)
            self.assertEqual(len(problems(True, "unknown")), 2)
            report["obligations"][-1][0] -= 1
            self.assertEqual(len(problems(True)), 2)
            report["obligations"][-1][0] += 1
            reads = ("array_pop_front", "array_snapshot_pop_front", "array_pop_front_consume", "array_get", "array_len")
            spans = ("array_slice", "array_snapshot_pop_back", "array_snapshot_multi_pop_front",
                     "array_snapshot_multi_pop_back", "span_from_tuple", "tuple_from_span", "struct_boxed_deconstruct")
            self.assertEqual(gate.DESCRIPTOR_OPERATIONS, {"array_new", "array_append", *reads, *spans})
            for operation, rules in [("array_new", "hc-math/array/v1"), ("array_append", "hc-math/array/v1"),
                                     *((name, "hc-math/array-read/v1") for name in reads),
                                     *((name, "hc-math/array-span/v1") for name in spans)]:
                report["rows"][0] = [0, operation, rules]
                self.assertEqual(problems(True), [
                    f"2.22.0/bounded_guarantees/{route}: unproved array ownership at statements 0"])
            report["rows"][0] = None

    def test_range_rows_leave_only_with_the_kernel_verdict(self):
        uses = [[3, "deferred"], [4, "range_check"], [9, "range_check"]]
        local = dict(gate.auto.RANGE_RETURN, required=False)
        verdict = dict(gate.auto.RANGE_SEGMENT, discharged=True, open_obligations=[[3, "deferred"]],
                       runtime_return=local)
        kept = dict(verdict, discharged=False, open_obligations=deepcopy(uses))
        policy = frozenset({gate.auto.RANGE_POLICY})
        for route in ("reference", "native"):
            def problems(segment, name="unpaired_program", paired=False, assumed=policy):
                report = dict(rows=[None]*10, obligations=deepcopy(uses))
                if segment is not None:
                    report["range_segment"] = deepcopy(segment)
                return gate.premise_gaps("2.22.0", name, route, report, paired, assumed)
            deferred = f"2.22.0/unpaired_program/{route}: unproved deferred at statements 3"
            ranged = f"2.22.0/unpaired_program/{route}: unproved range_check at statements 4,9"
            self.assertEqual(problems(verdict), [deferred])
            # With the opt-in policy off (the default) a passing verdict drops nothing.
            self.assertEqual(problems(verdict, assumed=frozenset()), [deferred, ranged])
            self.assertEqual(problems(verdict, assumed=frozenset({"air.pedersen"})), [deferred, ranged])
            report = dict(rows=[None]*10, obligations=deepcopy(uses), range_segment=deepcopy(verdict))
            self.assertEqual(gate.premise_gaps("2.22.0", "unpaired_program", route, report, False),
                             [deferred, ranged])
            # A branch that under-advances the pointer fails rcValidB, so the kernel reports
            # discharged=false and every range_check row stays open.
            self.assertEqual(problems(kept), [deferred, ranged])
            # A report without a verdict discharges nothing.
            self.assertEqual(problems(None), [deferred, ranged])
            # Forged or detached verdicts fail closed instead of dropping rows.
            for forged in (dict(kept, open_obligations=[[3, "deferred"]]),
                           dict(verdict, open_obligations=[]),
                           dict(verdict, open_obligations=deepcopy(uses)),
                           dict(verdict, open_obligations=[[3, "deferred"], [9, "range_check"]]),
                           dict(verdict, discharged="true"),
                           dict(verdict, theorem="HairyCairoChecker.V1.check_sound"),
                           dict(verdict, receipt_theorem="HairyCairoChecker.V1.check_open_uses"),
                           dict(verdict, assumption=None),
                           {k: v for k, v in verdict.items() if k != "assumption"},
                           dict(verdict, runtime_return=dict(local, required=True)),
                           {k: v for k, v in verdict.items() if k != "runtime_return"},
                           dict(verdict, exempt=True)):
                with self.subTest(route=route, forged=forged), self.assertRaisesRegex(ValueError, "range segment"):
                    problems(forged)
                # Even with the policy off a forged verdict fails closed.
                with self.subTest(route=route, forged=forged, policy="off"), \
                        self.assertRaisesRegex(ValueError, "range segment"):
                    problems(forged, assumed=frozenset())
            # The verdict never touches other scopes or the descriptor ownership rows.
            report = dict(rows=[[0, "array_new", "hc-math/array/v1"]] + [None]*9, obligations=deepcopy(uses),
                          range_segment=deepcopy(verdict))
            self.assertEqual(gate.premise_gaps("2.22.0", "unpaired_program", route, report, False, policy),
                             [deferred, f"2.22.0/unpaired_program/{route}: unproved array ownership at statements 0"])

    def test_runtime_return_word_is_a_separate_policy(self):
        """A verdict through the runner's return word needs both contracts."""
        uses = [[1, "runtime_return"], [1, "gas_metadata"], [1, "range_check"]]
        tail = dict(gate.auto.RANGE_RETURN, required=True)
        verdict = dict(gate.auto.RANGE_SEGMENT, discharged=True, open_obligations=uses[:2], runtime_return=tail)
        air, os = gate.auto.RANGE_POLICY, gate.auto.RANGE_TAIL_POLICY
        for route in ("reference", "native"):
            report = dict(rows=[None]*3, obligations=deepcopy(uses), range_segment=deepcopy(verdict))
            lines = [f"2.22.0/unpaired_program/{route}: unproved {scope} at statements 1"
                     for scope in ("runtime_return", "gas_metadata", "range_check")]
            for assumed in ((), (air,), (os,)):
                self.assertEqual(gate.premise_gaps("2.22.0", "unpaired_program", route, report, False,
                                                   frozenset(assumed)), lines, assumed)
            # Both together drop only the range row. Without a contract row for it, the
            # runtime_return row itself stays open.
            self.assertEqual(gate.premise_gaps("2.22.0", "unpaired_program", route, report, False,
                                               frozenset({air, os})), lines[:2])
            # With that row the tail id closes runtime_return, and range_check only beside the AIR id.
            cited = dict(report, discharges=[], contract_discharges=[[1, "runtime_return", [os]]])
            for assumed, left in (((), lines), ((air,), lines), ((os,), lines[1:]), ((air, os), lines[1:2])):
                self.assertEqual(gate.premise_gaps("2.22.0", "unpaired_program", route, cited, False,
                                                   frozenset(assumed)), left, assumed)
            # Hiding the dependency to pass under air.range_check alone fails closed.
            report["range_segment"]["runtime_return"]["required"] = False
            for assumed in ((), (air,), (air, os)):
                with self.assertRaisesRegex(ValueError, "range segment"):
                    gate.premise_gaps("2.22.0", "unpaired_program", route, report, False, frozenset(assumed))

    def test_range_policy_views_in_the_release_gate(self):
        """Policy off reports the original range_check rows; air.range_check drops them."""
        self.report["checker_sha256"] = "f" * 64
        for profile in self.report["profiles"].values():
            for route, operation in profile["cases"][0]["operations"].items():
                operation["obligations"] = [[0, "range_check"], [1, "range_check"]]
                operation["backend"]["proof_scopes"] = {"range_check": 2}
                operation["range_segment"] = dict(gate.auto.RANGE_SEGMENT, discharged=True, open_obligations=[],
                                                  runtime_return=dict(gate.auto.RANGE_RETURN, required=False))
        off = self.gaps()
        lines = [i for i in off if "range_check" in i]
        self.assertEqual(len(lines), 2, off)  # the 2.22.0 release, two routes
        self.assertEqual(gate.range_rows(off), 4)
        policy = frozenset({gate.auto.RANGE_POLICY})
        both = self.gaps(policy)
        self.assertEqual(both, [i for i in off if "range_check" not in i])
        self.assertEqual(gate.range_rows(both), 0)

    def test_range_policy_is_declared_and_off_by_default(self):
        policy = json.loads(gate.auto.TRUST_POLICY.read_text())
        self.assertEqual(policy["format"], "hc-trust-policy/v2")
        self.assertEqual(policy["enabled"], [])
        declared = gate.auto.trust_policy()
        self.assertEqual(declared[gate.auto.RANGE_POLICY],
                         ({"range_check"}, gate.auto.RANGE_SEGMENT["theorem"], gate.auto.RANGE_SEGMENT["assumption"]))
        entry = next(c for c in policy["contracts"] if c["id"] == gate.auto.RANGE_POLICY)
        self.assertEqual(len(entry["premises"]), 7)
        self.assertEqual(declared[gate.auto.RANGE_TAIL_POLICY],
                         ({"runtime_return"}, "HairyCairoChecker.V1.Host.program_tail_discharged",
                          "HairyCairoSpec.Trust.ProgramTail"))
        tail = next(i for i, c in enumerate(policy["contracts"]) if c["id"] == gate.auto.RANGE_TAIL_POLICY)
        self.assertEqual(policy["contracts"][tail]["companions"], [gate.auto.RANGE_COMPANION])
        # The default selection (no --assume, no HC_ASSUME) is empty, and only declared ids are accepted.
        self.assertEqual(gate.assumed_contracts([], False), frozenset())
        self.assertEqual(gate.assumed_contracts(["air.range_check"], False), frozenset({"air.range_check"}))
        # Every production contract; the test-only host never counts.
        self.assertEqual(gate.assumed_contracts([], True), frozenset(declared) - {"host.cheatcode"} - gate.auto.CALLER_REQUIREMENTS)
        with self.assertRaises(SystemExit):
            gate.assumed_contracts(["air.range_chek"], False)
        # Mutations: enabling the policy in the file, or rebinding it, is refused.
        original = gate.auto.TRUST_POLICY.read_text()
        for mutate in (lambda d: d.__setitem__("enabled", [gate.auto.RANGE_POLICY]),
                       lambda d: d["contracts"][0].__setitem__("contract", "HairyCairoChecker.V1.RcHyp"),
                       lambda d: d["contracts"][0].__setitem__("theorem", "HairyCairoChecker.V1.check_sound"),
                       lambda d: d["contracts"][0].__setitem__("scopes", ["range_check", "allocation"]),
                       lambda d: d["contracts"].pop(tail),
                       lambda d: d["contracts"][tail].__setitem__("contract", "HairyCairoChecker.V1.RcAir"),
                       lambda d: d["contracts"][tail].__setitem__("scopes", ["range_check", "runtime_return"]),
                       lambda d: d["contracts"][tail].pop("companions"),
                       lambda d: d["contracts"][tail]["companions"][0].__setitem__("requires", ["air.bitwise"]),
                       lambda d: d["contracts"][tail]["companions"][0].__setitem__("scopes", ["allocation"]),
                       lambda d: d["contracts"][tail]["companions"][0].__setitem__("agreement", "HairyCairoSpec.X"),
                       lambda d: d["contracts"][0].__setitem__("companions", d["contracts"][tail]["companions"]),
                       lambda d: d["roots"].remove("HairyCairoChecker.V1.RcTail"),
                       lambda d: d["modules"].__setitem__(next(iter(d["modules"])), "0" * 64)):
            mutated = json.loads(original)
            mutate(mutated)
            with tempfile.TemporaryDirectory() as tmp, self.subTest(mutated=mutated):
                path = Path(tmp) / "trust-policy.json"
                path.write_text(json.dumps(mutated))
                with patch.object(gate.auto, "TRUST_POLICY", path), self.assertRaises(ValueError):
                    gate.auto.trust_policy()
        # Mutation: a gate whose default view drops range rows would fail here.
        uses = [[4, "range_check"]]
        report = dict(rows=[None]*5, obligations=uses,
                      range_segment=dict(gate.auto.RANGE_SEGMENT, discharged=True, open_obligations=[],
                                         runtime_return=dict(gate.auto.RANGE_RETURN, required=False)))
        self.assertEqual(gate.open_premises(report), uses)
        self.assertEqual(gate.open_premises(report, frozenset({gate.auto.RANGE_POLICY})), [])
        defaults = [gate.open_premises.__defaults__, gate.premise_gaps.__defaults__,
                    gate.operation_gaps.__defaults__, gate.gaps.__defaults__, gate.gaps_both.__defaults__]
        # Every policy default is the empty (off) policy; premise_gaps also takes CASM sites.
        self.assertTrue(all(d[0] == frozenset() for d in defaults), defaults)
        self.assertEqual(gate.premise_gaps.__defaults__, (frozenset(), None, None))

    def test_release_gate_consumes_the_operation_verdict(self):
        self.report["checker_sha256"] = "f" * 64
        cases = self.report["profiles"]["2.22.0"]["cases"]
        for route in ("reference", "native"):
            operation = cases[0]["operations"][route]
            original = deepcopy(operation)
            operation["range_segment"]["open_obligations"] = [[0, "range_check"]]
            self.assertTrue(any("invalid operation coverage" in i and "range segment" in i for i in self.gaps()))
            operation["range_segment"] = dict(original["range_segment"], discharged=True)
            self.assertFalse(any("boolean_ops/" + route in i and "range" in i for i in self.gaps()))
            del operation["range_segment"]
            self.assertTrue(any("invalid operation coverage" in i for i in self.gaps()))
            cases[0]["operations"][route] = original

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
        # A read of an input descriptor keeps the whole line: Located places the read cell in one
        # allocation, not in the array the descriptor names.
        for name in sorted(gate.DESCRIPTOR_OPERATIONS - {"array_new", "array_append"}):
            read = [[3, name, None]]
            report = dict(rows=rows + read, obligations=[], ownership=ownership(
                [0, 1, 2], [0, 2], contract=True, sites=[5, 9], appends=[1], append=True))
            gate.auto.inspect_ownership(rows + read, report["ownership"])
            with self.subTest(read=name):
                self.assertEqual(gate.premise_gaps("2.22.0", "array_ops", "reference", report, True, BOTH, [5, 9], []),
                                 [line + ",3"])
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
        # The shared policy declares every branch's contracts; these are among them.
        self.assertLessEqual(BOTH | ENTRY | ARENA, set(declared))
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
        # Every production contract; the test-only host and what the caller must meet never count.
        self.assertEqual(gate.assumed_contracts([], True),
                         frozenset(declared) - {"host.cheatcode"} - gate.auto.CALLER_REQUIREMENTS)
        self.assertLessEqual(BOTH, gate.assumed_contracts([], True))
        self.assertFalse((ENTRY | ARENA) & gate.assumed_contracts([], True))
        with self.assertRaises(SystemExit):
            gate.assumed_contracts(["alloc.everything"], False)
        policy = json.loads(gate.auto.TRUST_POLICY.read_text())
        for edit in (dict(enabled=["alloc.segments"]),
                     dict(modules={k: "0" * 64 for k in policy["modules"]}),
                     dict(modules={**policy["modules"], "spec/HairyCairoSpec/Casm/Access.lean": "0" * 64}),
                     dict(roots=policy["roots"][1:]),
                     # Every premise of a contract or a model is a root of the module pins.
                     *(dict(roots=[r for r in policy["roots"] if r != premise]) for premise in
                       ("HairyCairoSpec.Trust.SegmentProvenance", "HairyCairoSpec.Trust.ProgramTail",
                        "HairyCairoSpec.Trust.ModelValid")),
                     # Exactly the two allocator contracts carry the honest-run status, and the caller's have their own.
                     dict(contracts=[dict(c, status="proved") for c in policy["contracts"]]),
                     dict(contracts=[dict(c, status=gate.auto.CONTRACT_STATUS) for c in policy["contracts"]]),
                     dict(contracts=[{k: v for k, v in c.items() if k != "status"} for c in policy["contracts"]]),
                     # The extra bounds of the arena condition cannot be left out.
                     dict(contracts=[{k: v for k, v in c.items() if k != "assumes"} for c in policy["contracts"]]),
                     dict(contracts=[dict(c, assumes=c["assumes"][:-1]) if "assumes" in c else c
                                     for c in policy["contracts"]]),
                     # Nor can the caller's part of the entry contract, or the ids it needs.
                     dict(contracts=[dict(c, assumes=c["assumes"][5:]) if c["id"] == gate.auto.ENTRY else c
                                     for c in policy["contracts"]]),
                     dict(contracts=[dict(c, requires=[]) if c["id"] == gate.auto.ENTRY else c
                                     for c in policy["contracts"]]),
                     dict(contracts=[dict(c, requires=["alloc.segments"]) if c["id"] == gate.auto.ARENA else c
                                     for c in policy["contracts"]]),
                     # Neither may become a production contract that --assume-all enables.
                     *(dict(contracts=[dict(c, route="none", production=True) if c["id"] == ident else c
                                       for c in policy["contracts"]]) for ident in sorted(ENTRY | ARENA)),
                     # Each premise keeps its own status: neither text stands for the other.
                     dict(contracts=[dict(c, status=gate.auto.ARENA_STATUS) for c in policy["contracts"]]),
                     dict(contracts=[dict(c, status=gate.auto.ARENA_STATUS) if c["id"] == gate.auto.ENTRY else c
                                     for c in policy["contracts"]])):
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
                                   **gate.returned_calls.fields([]),
                                   obligations=[[0, "allocation"]], ownership=ownership(
                                       [0], [0], contract=route == "native", sites=sites, makers=makers))
                       for route in ("reference", "native")}
            with patch.object(gate.auto, "inspect_operations", return_value=({}, {})), \
                    patch.object(gate, "word_gap_items", return_value=[]), \
                    patch.object(gate.auto, "digest", return_value="f" * 64), \
                    patch.object(gate.auto, "trust_policy", return_value=declared):
                lines = gate.operation_gaps("2.22.0", Path("base"), dict(
                    row, case="boxes", operations=reports, native_sierra="{}",
                    semantics=dict.fromkeys(gate.ROUTES, dict(refusal="x"))), b"{}", {}, False, ALLOC)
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
                        proof["upstream"] = f"cairo-lang-{OTHER_VERSION}"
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
            for edit in (dict(status="conditional"), dict(signature_refusals=["Array"]),
                         dict(native_signature_refusals=["Array"]), dict(source_proof={})):
                with self.subTest(version=version, edit=edit):
                    profile["cases"][0] = {**deepcopy(row), **edit}
                    self.assertTrue(self.gaps())
            profile["cases"][0] = row
        self.math["disjoint_groups"]["bridge_and_local_witness"].pop()
        self.assertEqual(self.gaps(), ["op_287: missing bridge"])

    def test_matching_source_hashes_are_insufficient(self):
        self.report["checker_sha256"] = "f" * 64
        cases = self.report["profiles"]["2.22.0"]["cases"]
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

    def test_counted_calls_never_close_the_paired_source_line(self):
        """The real command: the calls leave the open lines, and the source proof stays missing."""
        self.report["checker_sha256"] = "f" * 64
        row = self.report["profiles"]["2.22.0"]["cases"][0]
        paired = row.pop("source_proof")
        row["source_proof"] = None
        operations = [f"2.22.0/boolean_ops/{route}: 2 uncovered invocations across 1 operation IDs"
                      for route in gate.ROUTES]
        source = "2.22.0/boolean_ops: missing paired source proof"
        for typing in ("unique-raw", "exact-family"):
            for counted in ((), ("reference",), ("native",), gate.ROUTES):
                with self.subTest(typing=typing, counted=counted):
                    for route in gate.ROUTES:
                        row["semantics"][route] = self.typing(typing)
                        row["operations"][route].update(call_fields(typing, route in counted))
                    message, _, summary = self.command()
                    self.assertIn("Open coverage obligations", message)
                    self.assertEqual([x for x in summary["on"] if "uncovered" in x],
                                     [x for x, route in zip(operations, gate.ROUTES) if route not in counted])
                    self.assertEqual(sum(x.startswith(source) for x in summary["on"]), 1)
                    self.assertEqual(summary["direct_calls"], [
                        dict(row=f"2.22.0/boolean_ops/{route}", paired=0, counted=2 * (route in counted),
                             open=2 * (route not in counted), typing=typing) for route in gate.ROUTES])
                    self.assertIn(f"{2 * len(counted)} calls on {len(counted)} program routes. 0 other calls belong "
                                  f"to a paired source proof and {4 - 2 * len(counted)} stay open", self.output)
        # Both routes count here, and the gate still fails on the source proof alone.
        self.assertEqual([x for x in summary["on"] if "boolean_ops: missing" in x or "boolean_ops/" in x],
                         [x for x in summary["on"] if x.startswith(source)])
        # With the source proof the same calls belong to it and are not counted a second time.
        row["source_proof"] = paired
        for route in gate.ROUTES:
            row["semantics"][route] = self.typing("unique-raw")
            row["operations"][route].update(call_fields("unique-raw", True))
        self.assertEqual(self.gaps(), [])
        self.assertEqual([call[1:4] for call in gate.DIRECT_CALLS], [(2, 0, 0)] * 2)

    def test_a_forged_count_is_refused(self):
        """Every way to count a call without its evidence leaves the row open as invalid."""
        self.report["checker_sha256"] = "f" * 64
        row = self.report["profiles"]["2.22.0"]["cases"][0]
        row["source_proof"] = None
        good = call_fields("unique-raw", True)
        refused = dict(refusal="OBL-SEMANTIC: x / y")
        weakest = dict(refused, format="hc-check/safe-typing/v1", exactness="safe-typed-returns")
        for label, semantics, fields in [
                ("no typing in the semantic receipt", refused, good),
                ("only the weakest typing level", weakest, good),
                ("another typing policy", self.typing("exact-family"), good),
                ("status without typing", refused, dict(call_fields(None), counted_calls=dict(
                    good["counted_calls"], typing=None))),
                ("sites of an open status", refused, dict(call_fields(None), counted_calls=dict(
                    call_fields(None)["counted_calls"], sites=CALLS))),
                ("a statement that is no call", self.typing("unique-raw"), dict(good, counted_calls=dict(
                    good["counted_calls"], sites=[[19, 0], [20, 0]]))),
                ("an unresolved call", self.typing("unique-raw"), dict(good, returned_calls=gate.returned_calls.field(
                    CALLS, "unique-raw", (24,)))),
                ("a call twice", self.typing("unique-raw"), dict(good, counted_calls=dict(
                    good["counted_calls"], sites=[CALLS[0], CALLS[0]]))),
                ("another callee", self.typing("unique-raw"), dict(good, counted_calls=dict(
                    good["counted_calls"], sites=[[20, 13], [24, 0]]))),
                ("a source claim", self.typing("unique-raw"), dict(good, counted_calls=dict(
                    good["counted_calls"], source_preservation=True))),
                ("a machine claim", self.typing("unique-raw"), dict(good, counted_calls=dict(
                    good["counted_calls"], machine_existence=True)))]:
            for route in gate.ROUTES:
                with self.subTest(label=label, route=route):
                    for each in gate.ROUTES:
                        row["semantics"][each] = self.typing("unique-raw")
                        row["operations"][each].update(good)
                    self.assertFalse([x for x in self.gaps() if "invalid operation" in x])
                    row["semantics"][route] = semantics
                    row["operations"][route].update(fields)
                    self.assertEqual(sum("invalid operation coverage" in x for x in self.gaps()), 1)

    def test_lines_closed_for_honest_runs_are_listed_apart(self):
        self.assertEqual(gate.honest_only(["b"], ["a", "b", "c"]), ["a", "c"])
        with self.assertRaisesRegex(ValueError, "opened a line"):
            gate.honest_only(["a", "b"], ["a"])
        self.report["checker_sha256"] = "f" * 64
        row = self.report["profiles"]["2.22.0"]["cases"][0]
        operation = row["operations"]["native"]
        sites = [i for i, site in enumerate(operation["rows"]) if site][:1]
        closes = {frozenset({"alloc.segments"}): [], frozenset(): ["2.22.0/boolean_ops/native: unproved allocation "
                                                                 f"at statements {sites[0]}"]}
        real = gate.gap_items

        def items(*args, assumed=frozenset(), **options):
            """One allocation line that alloc.segments closes, and one range line that it does not."""
            found = real(*args, assumed=assumed, **options)
            for text in closes[assumed & {"alloc.segments"}]:
                found.append(gate.Gap("premise", "2.22.0", "boolean_ops", "native", (("scope:allocation", 0),), text))
            if "air.range_check" not in assumed:
                found.append(gate.Gap("premise", "2.22.0", "boolean_ops", "native", (("scope:range_check", 0),),
                                      "2.22.0/boolean_ops/native: unproved range_check at statements 1"))
            return found

        with patch.object(gate, "gap_items", side_effect=items):
            line = closes[frozenset()][0]
            for options, listed in [((), None), (("--assume", "air.range_check"), None),
                                    (("--assume", "alloc.segments"), [line]), (("--assume-all",), [line]),
                                    (("--assume-all", "--policy", "typed-family"), [line]),
                                    (("--view", "production"), [line])]:
                with self.subTest(options=options):
                    _, _, summary = self.command(*options)
                    self.assertEqual(summary["closed_for_honest_runs_only"], listed or [])
                    self.assertEqual("honest runs only: " + line in self.output, listed is not None)
                    self.assertEqual("Closed for honest runs only, under" in self.output, listed is not None)
                    # A line that an AIR contract closes is never listed here.
                    self.assertNotIn("honest runs only: 2.22.0/boolean_ops/native: unproved range_check", self.output)
                    self.assertEqual(line in summary["on"], listed is None)
                    # The views say the same in every run.
                    views = summary["views_closed_for_honest_runs_only"]
                    self.assertEqual((views["off"], views["qualified"], views["production"]), ([], [], [line]))
                    self.assertIn("View all contracts (production): 1 lines are closed for honest runs only", self.output)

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
                gate.auto.check_calls("boolean_ops", "native", p, original["source_receipts"]["native"])

    def test_route_swapped_obligations_are_not_discharged(self):
        name = "bounded_guarantees"
        reference = [[10, "deferred"], [11, "range_check"]]
        native = [[10, "deferred"], [12, "range_check"]]
        policy = dict(gate.auto.SOURCE_OBLIGATIONS, **{name: {"reference": reference, "native": native}})
        with patch.object(gate.auto, "SOURCE_OBLIGATIONS", policy):
            for route, own, other in (("reference", reference, native), ("native", native, reference)):
                with self.subTest(route=route):
                    self.assertEqual(gate.premise_gaps("2.22.0", name, route,
                                                       {"rows": [None]*15, "obligations": own}, True), [])
                    self.assertEqual(len(gate.premise_gaps("2.22.0", name, route,
                                                           {"rows": [None]*15, "obligations": other}, True)), 2)

    def test_version_mismatched_registration_is_not_paired(self):
        self.report["checker_sha256"] = "f" * 64
        self.assertEqual(self.gaps(), [])
        with patch.dict(gate.auto.SOURCE_VERSIONS, {"boolean_ops": ("2.22.0",)}):
            # The release report has no rows of another release, so ask for one directly.
            row = self.report["profiles"]["2.22.0"]["cases"][0]
            foreign, paired = gate.paired_gap_items(OTHER_VERSION, gate.auto.CURRENT, row)
            self.assertEqual(self.gaps(), [])
        self.assertFalse(paired)
        self.assertEqual([gap.text for gap in foreign],
                         [f"{OTHER_VERSION}/boolean_ops: missing paired source proof (no registered source proof)"])
        with patch.dict(gate.auto.SOURCE_VERSIONS, {"boolean_ops": (OTHER_VERSION,)}), \
             patch.dict(gate.auto.MANIFESTS, {OTHER_VERSION: ("e" * 64, 0)}):
            issues = self.gaps()
        self.assertIn("2.22.0/boolean_ops: missing paired source proof (no registered source proof)", issues)
        self.assertFalse(any(x.startswith(f"{OTHER_VERSION}/") for x in issues), issues)
        with patch.dict(gate.auto.SOURCE_VERSIONS, {"boolean_ops": ("2.22.1",)}), \
             self.assertRaisesRegex(ValueError, "releases"):
            self.gaps()

    def test_stale_or_missing(self):
        with self.assertRaisesRegex(ValueError, "checker"):
            self.gaps()
        self.report["checker_sha256"] = "f" * 64
        self.assertEqual(self.gaps(), [])
        del self.report["profiles"]["2.22.0"]
        with self.assertRaisesRegex(ValueError, "exactly the 2.22.0 profile"):
            self.gaps()

    def test_release_report_requires_exactly_2_22_0(self):
        self.report["checker_sha256"] = "f" * 64
        self.assertEqual(gate.auto.RELEASE, "2.22.0")
        self.assertEqual(gate.readiness.UPSTREAM_VERSION, gate.auto.RELEASE)
        self.assertEqual(self.gaps(), [])
        release, foreign = self.profiles["2.22.0"], self.profiles[OTHER_VERSION]
        refused = {
            # Claims to be the release report but omits or mislabels 2.22.0.
            "omitted": (dict(release="2.22.0", profiles={}), "exactly the 2.22.0 profile"),
            "other release only": (dict(release="2.22.0", profiles={OTHER_VERSION: foreign}),
                                   "exactly the 2.22.0 profile"),
            "other data as 2.22.0": (dict(release="2.22.0", profiles={"2.22.0": foreign}), "mislabelled"),
            "2.22.0 data as other": (dict(release="2.22.0", profiles={OTHER_VERSION: release}),
                                     "exactly the 2.22.0 profile"),
            "other version key": (dict(release="2.22.0", profiles={"2.22.1": release}),
                                  "exactly the 2.22.0 profile"),
            # Fewer or more profiles are never accepted in general.
            "both profiles": (dict(release="2.22.0", profiles={OTHER_VERSION: foreign, "2.22.0": release}),
                              "exactly the 2.22.0 profile"),
            "other release label": (dict(release=OTHER_VERSION), "not a release coverage report"),
            "non-release report": (dict(release=None), "not a release coverage report"),
            "unlabelled report": (dict(release=gate.auto.ensure), "not a release coverage report"),
        }
        for name, (edit, message) in refused.items():
            with self.subTest(name=name):
                report = deepcopy(self.report)
                if edit.get("release") is gate.auto.ensure:
                    del report["release"]
                else:
                    report.update(edit)
                saved, self.report = self.report, report
                try:
                    with self.assertRaisesRegex(ValueError, message):
                        self.gaps()
                    with patch.object(gate.readiness, "reconcile",
                                      return_value=dict(cairo="2.22.0", issues={}, programs={})), \
                         patch.object(gate.readiness, "POLICIES", {"complete": [], "gas": []}), \
                         self.assertRaisesRegex(ValueError, message):
                        gate.replay_gaps(report, Path("work"))
                finally:
                    self.report = saved

    def test_release_shape_of_the_producer(self):
        shape = gate.auto.release_shape
        self.assertEqual(shape(["2.22.0"])["release"], "2.22.0")
        for versions in ([], ["2.22.0", "2.22.0"], ["2.22.1"], [OTHER_VERSION], [OTHER_VERSION, "2.22.0"]):
            with self.subTest(versions=versions), self.assertRaises(ValueError):
                shape(versions)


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
                # The gas host id starknet_os.syscall_gas closes only gas_metadata.
                report([[4, "external_system", ["starknet_os.syscall_gas"]]],
                       theorems={"starknet_os.syscall_gas": host})]:
            with self.subTest(report=bad):
                with self.assertRaises((ValueError, TypeError, KeyError)):
                    gate.auto.inspect_contracts(uses, bad)
        # The second use of program_tail, for range_check, is never a contract row.
        with self.assertRaisesRegex(ValueError, "range_check"):
            gate.auto.inspect_contracts([*uses[:1], [5, "range_check"]],
                                        report([[5, "range_check", ["starknet_os.program_tail"]]]))
        # A policy entry citing a theorem outside the reviewed set is refused
        # even when the report agrees with it.
        unreviewed = "HairyCairoChecker.V1.Host.guard_lift"
        policy = dict(gate.auto.declared_contracts())
        policy["host.cheatcode"] = ({"external_cheatcode"}, unreviewed, policy["host.cheatcode"][2])
        with patch.object(gate.auto, "declared_contracts", return_value=policy):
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
        squash = lambda route: f"2.22.0/dict_entry/{route}: unproved external_squash at statements 4"
        for route in ("reference", "native"):
            report_ = dict(rows=[None] * 8, obligations=deepcopy(uses), discharges=[],
                           contract_discharges=good)
            off = gate.premise_gaps("2.22.0", "dict_entry", route, report_, False)
            self.assertEqual(len(off), 6, "runtime rows never count with the policy off")
            # The dictionary line has no row and stays open under every policy. So does the squash
            # line: its row leaves the squash's range-check interval unreported, whatever else is assumed.
            for policy in (frozenset(cited), frozenset(gate.auto.trust_policy())):
                self.assertEqual(gate.premise_gaps("2.22.0", "dict_entry", route, report_, False, policy),
                                 [dictionary(route), squash(route)])
            # One allocation without a row keeps the whole arena line.
            partial = dict(report_, contract_discharges=[r for r in good if r[0] != 2])
            self.assertEqual(gate.premise_gaps("2.22.0", "dict_entry", route, partial, False,
                                               frozenset(cited)),
                             [f"2.22.0/dict_entry/{route}: unproved external_arena at statements 1,2",
                              dictionary(route), squash(route)])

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
                  "discharges": [], "contract_discharges": rows, "backend": {"casm_sha256": "x"},
                  **gate.returned_calls.fields([])}
        row = {"case": "blake_guarantees", "operations": {"reference": report, "native": report},
               "semantics": dict.fromkeys(gate.ROUTES, {"refusal": "x"}), "native_sierra": "{}"}
        with patch.object(gate.auto, "inspect_operations", return_value=({}, {})), \
                patch.object(gate.auto, "digest", return_value="x"):
            off = gate.operation_gaps("2.22.0", Path("base"), row, b"{}", {}, False)
            on = gate.operation_gaps("2.22.0", Path("base"), row, b"{}", {}, False,
                                     frozenset({"host.returned_block"}))
        self.assertEqual(len(off), 6, "the policy-off view never uses a contract row")
        self.assertEqual(on, [])

    def test_assume_policy_is_explicit_and_declared(self):
        declared = set(gate.auto.trust_policy())
        self.assertEqual(gate.assumed_contracts([], False), frozenset())
        # --assume-all means every production contract; a test host never counts.
        production = frozenset(declared - {"host.cheatcode"} - gate.auto.CALLER_REQUIREMENTS)
        self.assertEqual(gate.assumed_contracts([], True), production)
        # A caller requirement counts only when it is named, alone or beside --assume-all.
        self.assertEqual(gate.assumed_contracts(["host.returned_block"], False), frozenset({"host.returned_block"}))
        self.assertEqual(gate.assumed_contracts(["host.returned_block"], True), production | {"host.returned_block"})
        self.assertEqual(gate.assumed_contracts(["air.pedersen,air.bitwise", "air.ec_op"], False),
                         frozenset({"air.pedersen", "air.bitwise", "air.ec_op"}))
        # The merged policy declares the gas host id; a misspelling is still unknown.
        self.assertIn("starknet_os.syscall_gas", declared)
        for unknown in (["air.unknown"], ["air.pedersen,starknet_os.syscall_gass"], ["proved.diagnostic"],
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
        self.assertEqual(views["production"], frozenset(declared - {"host.cheatcode"} - gate.auto.CALLER_REQUIREMENTS))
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

    def test_assume_all_is_exactly_the_documented_set(self):
        """Written out, so that a new production id is a reviewed change and not a side effect."""
        documented = {
            "air.add_mod", "air.bitwise", "air.ec_op", "air.mul_mod", "air.pedersen", "air.poseidon",
            "air.range_check", "air.range_check96", "alloc.segments", "alloc.provenance",
            "runtime.builtin_costs", "runtime.dict_squash", "runtime.ec_init_alloc", "runtime.segment_arena",
            "runtime.segment_arena_gas", "starknet_os.program_tail", "starknet_os.syscall_gas",
            "starknet_os.syscall_io"}
        enabled = gate.assumed_contracts([], True)
        self.assertEqual(enabled, documented)
        self.assertEqual(self.tp.views(self.policy)["production"], documented)
        self.assertEqual({c["id"] for c in self.policy["contracts"]} - enabled,
                         {"host.cheatcode", "host.returned_block", "alloc.entry", "arena.validated"})
        self.assertFalse(enabled & (set(gate.WEAKER) | set(gate.WEAKER.values())))
        text = (gate.auto.ROOT / "docs/spec/02-trust-base.md").read_text(encoding="utf-8")
        section = text.split("**What `--assume-all` enables.** Exactly the 18 production ids:", 1)[1]
        listed = re.findall(r"`([a-z_]+\.[a-z0-9_]+)`", section.split("It never enables", 1)[0])
        self.assertEqual(sorted(listed), sorted(documented))

    def test_a_caller_requirement_is_listed_and_in_no_production_view(self):
        ident = "host.returned_block"
        others = {"alloc.entry", "arena.validated"}
        self.assertEqual(self.tp.caller_requirements(self.policy), {ident} | others)
        views = self.tp.views(self.edited(ident, evidence=[self.pin]))
        self.assertEqual([name for name in self.tp.VIEWS if ident in views[name]], ["test-host"])
        # It cannot be production, and it cannot pass for a qualified route.
        for fields in (dict(production=True), dict(route="none"), dict(route="audited"), dict(route="air-derived")):
            with self.subTest(fields=fields), self.assertRaises(ValueError):
                self.edited(ident, evidence=[self.pin], **fields)
        with self.assertRaises(ValueError):
            self.edited("runtime.builtin_costs", route="caller-requirement")
        # The real command lists the rows that rest on it under every view, and counts them only by name.
        fixture = Qualification("test_rows_override_summary")
        fixture.setUp()
        self.addCleanup(fixture.doCleanups)
        with fixture.opt_in_rows():
            row = fixture.report["profiles"]["2.22.0"]["cases"][0]
            for operation in row["operations"].values():
                operation["contract_discharges"] = [[7, "deferred", [ident]], [7, "external_boxed_guarantee", [ident]]]
            found = gate.caller_rows(fixture.report, self.policy)
            for operation in row["operations"].values():
                operation["contract_discharges"] = []
            runs = {options: fixture.command(*options) for options in ((), ("--assume-all",), ("--assume", ident))}
        self.assertEqual(found, {ident: [f"2.22.0/{row['case']}/{r}: statements 7" for r in gate.ROUTES],
                                 **{other: [] for other in others}})
        for options, (_, err, summary) in runs.items():
            with self.subTest(options=options):
                self.assertEqual(ident in summary["assumed"], "--assume" in options)
                self.assertEqual(summary["caller_requirements"], {ident: [], **{other: [] for other in others}})
                counted = "assumed by name" if "--assume" in options else "not counted"
                self.assertIn(f"Caller requirement {ident} ({counted}): 0 program routes rest on it", err)

    def test_the_lines_that_rest_on_a_caller_are_listed(self):
        """alloc.entry and arena.validated have no contract row: their statements come from the receipt."""
        def rows(**edit):
            receipt = ownership([0, 1], [0], **{"contract": True, "sites": [5], "appends": [1], "calls": True,
                                                "callers": [[7, [[-5, -4, 1]], []]], "arena": True,
                                                "dictionary": [2, 3], "entries": [7], **edit})
            operations = {route: dict(ownership=receipt, contract_discharges=[]) for route in gate.ROUTES}
            coverage = {"profiles": {"2.22.0": {"cases": [dict(case="mixed", operations=operations)]}}}
            return gate.caller_rows(coverage, self.policy)

        def listed(sites):
            return [f"2.22.0/mixed/{route}: statements {sites}" for route in gate.ROUTES]
        nothing = {"host.returned_block": [], "alloc.entry": [], "arena.validated": []}
        self.assertEqual(rows(), dict(nothing, **{"alloc.entry": listed("1"), "arena.validated": listed("2,3")}))
        # An unverified check supports no line, and a verified append check needs no caller.
        self.assertEqual(rows(calls=False, arena=False), nothing)
        self.assertEqual(rows(append=True, arena=False), nothing)

    def test_naming_a_caller_requirement_prints_every_clause(self):
        """The output and the summary say what each premise is about and all that it assumes."""
        fixture = Qualification("test_rows_override_summary")
        fixture.setUp()
        self.addCleanup(fixture.doCleanups)
        ids = ["alloc.entry", "alloc.provenance", "alloc.segments", "arena.validated"]
        with fixture.opt_in_rows():
            _, quiet, off = fixture.command()
            _, err, on = fixture.command("--assume", ",".join(ids))
        self.assertEqual((off["status"], off["assumes"], off["honest_runs_only"]), ({}, {}, []))
        self.assertEqual(on["honest_runs_only"], ids[:3])
        self.assertEqual(on["status"], gate.auto.POLICY_STATUS)
        self.assertEqual(on["assumes"], gate.auto.POLICY_ASSUMES)
        for ident, clauses in gate.auto.POLICY_ASSUMES.items():
            self.assertIn(f"{ident}: {gate.auto.POLICY_STATUS[ident]}.", err)
            for clause in clauses:
                self.assertIn(f"  {ident} assumes {clause}\n", err)
                self.assertNotIn(clause, quiet)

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
        # air.range_check has its own reduction and is not one of the seven builtin record kinds.
        air = frozenset(c["id"] for c in self.policy["contracts"] if c["id"].startswith("air.")) - {"air.range_check"}
        good = dict(programs=3, passed=3, failed=0, unexplained_skips=0)
        report = {"version": "2.22.0", "contracts": dict.fromkeys([*air, "model.builtin_segments"], good)}
        policy = self.model_policy(evidence=[self.pin])
        self.assertEqual(gate.qualified_policy(policy, report), air)
        self.assertEqual(gate.qualified_policy(policy, None), frozenset())
        for version in (OTHER_VERSION, None):
            self.assertEqual(gate.qualified_policy(policy, dict(report, version=version)), frozenset())
        # An independent proof route is not tied to the version that ran.
        derived = self.edited("air.bitwise", route="air-derived", evidence=[self.pin])
        self.assertEqual(gate.qualified_policy(derived, dict(report, version=OTHER_VERSION)), frozenset({"air.bitwise"}))

    def test_each_view_closes_its_own_rows_and_no_typing_row(self):
        """The real command: four views, one selected, and no view enables typed-family."""
        fixture = Qualification("test_rows_override_summary")
        fixture.setUp()
        self.addCleanup(fixture.doCleanups)
        with fixture.opt_in_rows():
            runs = {name: fixture.command("--view", name) for name in self.tp.VIEWS}
            family = fixture.command("--view", "production", "--policy", "typed-family")[2]
            both = fixture.command("--view", "off", "--assume", "air.range_check")
        ranges = [f"2.22.0/{case}/{route}: unproved range_check at statements 0,1"
                  for case in ("boolean_ops", "mixed_ops") for route in gate.ROUTES]
        for name, (message, _, summary) in runs.items():
            with self.subTest(view=name):
                self.assertEqual(summary["views"], runs["off"][2]["views"])
                self.assertEqual(summary["on"], summary["views"][name]["open"])
                self.assertEqual(message, "Open coverage obligations\n" + "\n".join(summary["on"]))
                self.assertEqual(sum("incomplete typing" in line for line in summary["on"]), 2)
                self.assertEqual([line for line in ranges if line in summary["on"]],
                                 ranges if name in ("off", "qualified") else [])
        # The weaker typing policy changes the selected result only, never a view.
        self.assertEqual(family["views"], runs["off"][2]["views"])
        self.assertEqual((sum("incomplete typing" in line for line in family["on"]), len(family["weaker"])), (0, 2))
        self.assertRegex(both[0], "give only one")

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
        # air.range_check has its own reduction and is not one of the seven builtin record kinds.
        air = frozenset(c["id"] for c in self.policy["contracts"] if c["id"].startswith("air.")) - {"air.range_check"}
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
