"""Negative controls for the pinned automatic semantic typing floors.

The controls use the committed corpus with its release pins as a fixture: it needs
no build. ReleaseProfile checks the shape of the report make production-preflight
consumes.
"""

import json
from copy import deepcopy
from pathlib import Path
import shutil
import sys
import tempfile
from unittest import TestCase, main
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_automatic_coverage as coverage  # noqa: E402
import check_registry_forgeries as forgeries  # noqa: E402
from _common import OTHER_VERSION, UPSTREAM_VERSION  # noqa: E402
from release_corpus import COMMITTED  # noqa: E402


class TestAutomaticCoverage(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.version = UPSTREAM_VERSION
        with tempfile.TemporaryDirectory() as tmp:
            corpus = Path(tmp) / "corpus"
            shutil.copytree(COMMITTED, corpus)
            for name in ("MANIFEST.sha256", "PROVENANCE.json"):
                shutil.copyfile(coverage.PROFILE / name, corpus / name)
            cls.cases = coverage.pinned(cls.version, corpus)
        cls.baseline = {}
        for name in cls.cases:
            program = json.loads((COMMITTED / name / "program.sierra.json").read_bytes())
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
        path = COMMITTED / "bounded_guarantees" / "program.sierra.json"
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

    def test_gas_composition_receipt_is_exact(self):
        program = {"funcs": [{"entry_point": 0}, {"entry_point": 9}]}
        backend = {key + "_sha256": c * 64 for key, c in (("sierra", "a"), ("meta", "b"), ("costs", "c"))}
        uses = [[2, "gas_metadata"], [2, "range_check"], [5, "gas_metadata"]]
        good = dict(status="discharged", theorem=coverage.GAS_COMPOSITION_THEOREM, sites=[uses[0], uses[2]],
                    entries=[[0, 3200, [2, 1, 0, 0, 0, 0, 0]], [9, 0, [0] * 7]],
                    precondition=coverage.GAS_PRECONDITION, price_cap=2**32, lf_cost="ok",
                    lf_cost_theorem=coverage.GAS_TARIFF_THEOREM, lf_cost_scope=coverage.GAS_TARIFF_SCOPE, **backend)
        report = dict(backend=backend, obligations=uses, gas_composition=good)
        self.assertTrue(coverage.inspect_gas_composition(program, report))
        opened = dict(report, gas_composition=dict(status="open", reason="OBL-GAS-COMPOSE: syscall"))
        self.assertFalse(coverage.inspect_gas_composition(program, opened))
        costly = dict(report, gas_composition=dict(status="open", reason=(
            "OBL-GAS-COMPOSE: OBL-LF-COST: statement 4 (enum_match_v2): branch 1: machine 100 > tariff 90")))
        self.assertFalse(coverage.inspect_gas_composition(program, costly))
        forged = [dict(good, theorem="HairyCairoChecker.Gas.Compose.Composed.sound"),
                  dict(good, sites=[uses[0]]), dict(good, sites=[uses[0], [7, "gas_metadata"], uses[2]]),
                  dict(good, sites=[uses[2], uses[0]]), dict(good, meta_sha256="d" * 64),
                  dict(good, entries=[[0, 3200, [0] * 7]]),
                  dict(good, entries=[[9, 0, [0] * 7], [0, 3200, [0] * 7]]),
                  dict(good, entries=[[0, 2**64, [0] * 7], [9, 0, [0] * 7]]),
                  dict(good, entries=[[0, -1, [0] * 7], [9, 0, [0] * 7]]),
                  dict(good, entries=[[0, 3200], [9, 0]]),
                  dict(good, entries=[[0, 3200, [0] * 6], [9, 0, [0] * 7]]),
                  dict(good, entries=[[0, 3200, [-1] + [0] * 6], [9, 0, [0] * 7]]),
                  dict(good, entries=[[0, 3200, [1.0] + [0] * 6], [9, 0, [0] * 7]]),
                  dict(good, entries=[[0, 2**64 - 2**32, [1] + [0] * 6], [9, 0, [0] * 7]]),
                  dict(good, precondition="none"), dict(good, precondition="gas+wallet(entry)<2^64"),
                  dict(good, price_cap=2**64), dict(good, price_cap=float(2**32)),
                  {k: v for k, v in good.items() if k != "price_cap"}, dict(good, lf_cost="ok?"), dict(good, lf_cost="exceeds"),
                  dict(good, lf_cost="unchecked"), dict(good, lf_cost_theorem="HairyCairoChecker.Gas.Tariff.check"),
                  {k: v for k, v in good.items() if k != "lf_cost_theorem"},
                  {k: v for k, v in good.items() if k != "lf_cost_scope"}, dict(good, lf_cost_scope="steps"),
                  # the earlier scope, which left the missing range-check base unnamed
                  dict(good, lf_cost_scope="steps+range_checks per branch; builtin records one per builtin libfunc, "
                                           "none elsewhere assumed; holes alloc_local+size store_local-size "
                                           "branch_align+ap, balance assumed"),
                  # the earlier scope with its three unproved items, and the theorem it was cited with
                  dict(good, lf_cost_scope="steps+range_checks per branch; no range-check base: 0 assumed; "
                                           "builtin records one per builtin libfunc, none elsewhere assumed; "
                                           "holes alloc_local+size store_local-size branch_align+ap, balance assumed"),
                  dict(good, lf_cost_theorem="HairyCairoChecker.Gas.Tariff.Tariffed.within"),
                  dict({k: v for k, v in good.items() if k != "lf_cost_theorem"}, lf_cost="unchecked"),
                  dict(good, status="Discharged"),
                  dict(good, extra=True), {k: v for k, v in good.items() if k != "costs_sha256"},
                  dict(status="open"), dict(status="open", reason="unrelated"), None]
        for receipt in forged:
            with self.subTest(receipt=receipt), self.assertRaises(ValueError):
                coverage.inspect_gas_composition(program, dict(report, gas_composition=receipt))

    def test_host_conditional_gas_receipt_is_exact_and_never_discharges(self):
        decls = [{"id": {"id": 7}, "long_id": {"generic_id": "storage_read_syscall"}},
                 {"id": {"id": 8}, "long_id": {"generic_id": "store_temp"}}]
        stmts = [{"Invocation": {"libfunc_id": {"id": 8}}}, {"Invocation": {"libfunc_id": {"id": 7}}},
                 {"Return": []}]
        program = {"funcs": [{"entry_point": 0}], "statements": stmts, "libfunc_declarations": decls}
        backend = {key + "_sha256": c * 64 for key, c in (("sierra", "a"), ("meta", "b"), ("costs", "c"))}
        uses = [[1, "external_system"]]
        plain = dict(status="discharged", theorem=coverage.GAS_COMPOSITION_THEOREM, sites=[],
                     entries=[[0, 12000, [0] * 7]], precondition=coverage.GAS_PRECONDITION, price_cap=2**32,
                     lf_cost="ok", lf_cost_theorem=coverage.GAS_TARIFF_THEOREM,
                     lf_cost_scope=coverage.GAS_TARIFF_SCOPE, **backend)
        host = dict(host_assumption=coverage.GAS_HOST_ASSUMPTION, host_predicate=coverage.GAS_HOST_PREDICATE,
                    host_contract=coverage.GAS_HOST_CONTRACT, host_sites=[1])
        good = dict(plain, status=coverage.GAS_CONDITIONAL_STATUS, **host)
        report = dict(backend=backend, obligations=uses, gas_composition=good)
        # Validated, but never reported as discharging without the host assumption.
        self.assertIs(coverage.inspect_gas_composition(program, report), False)
        with self.assertRaisesRegex(ValueError, "program with syscalls"):
            coverage.inspect_gas_composition(program, dict(report, gas_composition=plain))
        quiet = dict(program, statements=[stmts[0], stmts[0], stmts[2]])
        self.assertIs(coverage.inspect_gas_composition(quiet, dict(report, gas_composition=plain)), True)
        with self.assertRaises(ValueError):  # no syscall, so nothing to be conditional on
            coverage.inspect_gas_composition(quiet, report)
        forged = [dict(plain, **host),  # host fields on an unconditional receipt
                  dict(plain, status=coverage.GAS_CONDITIONAL_STATUS),  # conditional without the host fields
                  dict(good, host_assumption="STARKNET-OS"), dict(good, host_predicate="True"),
                  dict(good, host_contract="trusted"), dict(good, host_sites=[]), dict(good, host_sites=[0]),
                  # the earlier, broader wording: any heap location that looks like a System record
                  dict(good, host_contract="at every System record the caller wrote, the syscall's response gas "
                                           "<= its request gas (the OS's cost is paid from the gas handed over)"),
                  dict(good, host_sites=[2]), dict(good, host_sites=[1, 1]), dict(good, host_sites=[3]),
                  dict(good, host_sites=[1.0]), dict(good, host_sites="1"),
                  {k: v for k, v in good.items() if k != "host_sites"},
                  dict(good, lf_cost="unchecked"), dict(good, theorem="HairyCairoChecker.Gas.Compose.Composed.sound"),
                  dict(good, status="conditional-on-Contracts"),
                  # the name before the rename
                  dict(good, status="discharged-assuming-host"), dict(good, extra=True)]
        for receipt in forged:
            with self.subTest(receipt=receipt), self.assertRaises(ValueError):
                coverage.inspect_gas_composition(program, dict(report, gas_composition=receipt))
        with self.assertRaises(ValueError):  # host sites need the program's statements
            coverage.inspect_gas_composition({"funcs": program["funcs"]}, report)

    def test_a_conditional_gas_receipt_does_not_read_as_a_discharge(self):
        """One status name in the checker, the gate and the forgery suite, without "discharged"."""
        status = coverage.GAS_CONDITIONAL_STATUS
        self.assertNotIn("discharged", status)
        self.assertEqual(status, forgeries.HOST_STATUS)
        lean = (coverage.ROOT / "checker/HairyCairoChecker/Gas/Compose.lean").read_text(encoding="utf-8")
        self.assertIn(f'def conditionalStatus : String := "{status}"\n', lean)

    def test_gas_composition_forgery_counts_are_pinned(self):
        pins = forgeries.COMPOSE_EDITS
        self.assertEqual(forgeries.check_composed(dict(pins)), 68)
        for bad in ({}, dict(pins, dict_felt=6), dict(pins, loop_sum=5), dict(pins, other=1),
                    {k: v for k, v in pins.items() if k != "sn_storage"},
                    dict(pins, hash_mix=8, loop_sum=3)):  # the same total
            with self.subTest(composed=bad), self.assertRaises(ValueError):
                forgeries.check_composed(bad)

    def test_the_price_cap_has_one_definition(self):
        """The receipt check, the gas composition and runtime.builtin_costs use the same bound."""
        prices = (coverage.ROOT / "spec/HairyCairoSpec/Sierra/Libfuncs/Prices.lean").read_text(encoding="utf-8")
        self.assertIn("def cap : Nat := 2 ^ 32\n", prices)
        self.assertEqual(coverage.GAS_PRICE_CAP, 2 ** 32)
        for path in ("spec/HairyCairoSpec/Trust/Runtime.lean", "checker/HairyCairoChecker/Gas/Compose.lean"):
            text = (coverage.ROOT / path).read_text(encoding="utf-8")
            self.assertIn("Price.cap", text)
            self.assertNotRegex(text, r"def \w*[cC]ap\b")

    def test_arena_conditional_gas_receipt_is_exact_and_never_discharges(self):
        names = ["storage_read_syscall", "felt252_dict_new", "felt252_dict_squash", "store_temp"]
        decls = [{"id": {"id": i}, "long_id": {"generic_id": n}} for i, n in enumerate(names)]
        call = [{"Invocation": {"libfunc_id": {"id": i}}} for i in range(4)]
        backend = {key + "_sha256": c * 64 for key, c in (("sierra", "a"), ("meta", "b"), ("costs", "c"))}
        plain = dict(status="discharged", theorem=coverage.GAS_COMPOSITION_THEOREM, sites=[],
                     entries=[[0, 12000, [0] * 7]], precondition=coverage.GAS_PRECONDITION, price_cap=2**32,
                     lf_cost="ok", lf_cost_theorem=coverage.GAS_TARIFF_THEOREM,
                     lf_cost_scope=coverage.GAS_TARIFF_SCOPE, **backend)
        arena = dict(arena_assumption=coverage.GAS_ARENA_ASSUMPTION, arena_predicate=coverage.GAS_ARENA_PREDICATE,
                     arena_contract=coverage.GAS_ARENA_CONTRACT, arena_sites=[1, 2])
        host = dict(host_assumption=coverage.GAS_HOST_ASSUMPTION, host_predicate=coverage.GAS_HOST_PREDICATE,
                    host_contract=coverage.GAS_HOST_CONTRACT, host_sites=[3])
        good = dict(plain, status=coverage.GAS_CONDITIONAL_STATUS, **arena)
        dicts = {"funcs": [{"entry_point": 0}], "libfunc_declarations": decls,
                 "statements": [call[3], call[1], call[2], {"Return": []}]}
        mixed = dict(dicts, statements=[call[3], call[1], call[2], call[0], {"Return": []}])
        def inspect(program, receipt):
            return coverage.inspect_gas_composition(
                program, dict(backend=backend, obligations=[], gas_composition=receipt))
        self.assertIs(inspect(dicts, good), False)
        self.assertIs(inspect(mixed, dict(good, **host)), False)
        self.assertIs(inspect(dict(dicts, statements=[call[3], {"Return": []}]), plain), True)
        for program, receipt in [
                (dicts, plain),  # hides the dictionaries
                (mixed, good),  # hides the syscall
                (mixed, dict(plain, status=coverage.GAS_CONDITIONAL_STATUS, **host)),  # hides the dictionaries
                (dicts, dict(good, **dict(host, host_sites=[]))),  # names a contract it does not need
                (dicts, dict(plain, status=coverage.GAS_CONDITIONAL_STATUS)),
                (dicts, dict(plain, **arena)), (dicts, dict(good, arena_assumption="STARKNET-SYSCALL-GAS-HOST")),
                (dicts, dict(good, arena_predicate="True")), (dicts, dict(good, arena_contract="trusted")),
                (dicts, dict(good, arena_sites=[])), (dicts, dict(good, arena_sites=[1])),
                (dicts, dict(good, arena_sites=[2, 1])), (dicts, dict(good, arena_sites=[1.0, 2])),
                (dicts, {k: v for k, v in good.items() if k != "arena_contract"}),
                (dicts, {k: v for k, v in good.items() if k != "arena_sites"}),
                # the entry bound before it named the dictionary credit
                (dicts, dict(good, precondition="gas+wallet(entry)+sum(price*token_wallet(entry))<2^64; "
                                                "BuiltinCosts parameters hold the runner's table"))]:
            with self.subTest(receipt=receipt), self.assertRaises(ValueError):
                inspect(program, receipt)

    def test_a_program_that_only_accesses_a_dictionary_names_the_arena_contract(self):
        names = ["felt252_dict_entry_get", "felt252_dict_entry_finalize", "store_temp"]
        decls = [{"id": {"id": i}, "long_id": {"generic_id": n}} for i, n in enumerate(names)]
        program = {"funcs": [{"entry_point": 0}], "libfunc_declarations": decls, "statements": [
            *({"Invocation": {"libfunc_id": {"id": i}}} for i in range(3)), {"Return": []}]}
        backend = {key + "_sha256": c * 64 for key, c in (("sierra", "a"), ("meta", "b"), ("costs", "c"))}
        plain = dict(status="discharged", theorem=coverage.GAS_COMPOSITION_THEOREM, sites=[],
                     entries=[[0, 5220, [0] * 7]], precondition=coverage.GAS_PRECONDITION, price_cap=2**32,
                     lf_cost="ok", lf_cost_theorem=coverage.GAS_TARIFF_THEOREM,
                     lf_cost_scope=coverage.GAS_TARIFF_SCOPE, **backend)
        named = dict(plain, status=coverage.GAS_CONDITIONAL_STATUS, arena_assumption=coverage.GAS_ARENA_ASSUMPTION,
                     arena_predicate=coverage.GAS_ARENA_PREDICATE, arena_contract=coverage.GAS_ARENA_CONTRACT,
                     arena_sites=[0, 1])
        def inspect(receipt):
            return coverage.inspect_gas_composition(
                program, dict(backend=backend, obligations=[], gas_composition=receipt))
        self.assertIs(inspect(named), False)
        # Neither an unconditional receipt nor one that omits an access is accepted.
        for bad in (plain, dict(named, arena_sites=[0]), dict(named, arena_sites=[1])):
            with self.subTest(receipt=bad), self.assertRaises(ValueError):
                inspect(bad)

    def test_gas_reserve_sites_are_exact(self):
        decls = [{"id": {"id": 7}, "long_id": {"generic_id": "gas_reserve_create"}},
                 {"id": {"id": 8}, "long_id": {"generic_id": "gas_reserve_utilize"}}]
        create = {"Invocation": {"libfunc_id": {"id": 7}, "branches": [
            {"target": "Fallthrough", "results": []}, {"target": {"Statement": 3}, "results": []}]}}
        stmts = [create, {"Invocation": {"libfunc_id": {"id": 8}, "branches": [
            {"target": "Fallthrough", "results": []}]}}, {"Return": []}, {"Return": []}]
        program = {"funcs": [{"entry_point": 0}], "statements": stmts, "libfunc_declarations": decls}
        backend = {key + "_sha256": c * 64 for key, c in (("sierra", "a"), ("meta", "b"), ("costs", "c"))}
        plain = dict(status="discharged", theorem=coverage.GAS_COMPOSITION_THEOREM, sites=[],
                     entries=[[0, 900, [0] * 7]], precondition=coverage.GAS_PRECONDITION, price_cap=2**32,
                     lf_cost="ok", lf_cost_theorem=coverage.GAS_TARIFF_THEOREM,
                     lf_cost_scope=coverage.GAS_TARIFF_SCOPE, **backend)
        good = dict(plain, reserve_sites=[1])
        report = dict(backend=backend, obligations=[], gas_composition=good)
        self.assertIs(coverage.inspect_gas_composition(program, report), True)
        quiet = dict(program, statements=[stmts[1], stmts[1], stmts[2], stmts[3]])
        self.assertIs(coverage.inspect_gas_composition(quiet, dict(report, gas_composition=plain)), True)
        with self.assertRaises(ValueError):  # no creation, so no reserve to report
            coverage.inspect_gas_composition(quiet, report)
        forged = [plain, dict(good, reserve_sites=[]), dict(good, reserve_sites=[2]),
                  dict(good, reserve_sites=[3]), dict(good, reserve_sites=[1, 1]),
                  dict(good, reserve_sites=[2, 1]), dict(good, reserve_sites=[1, 4]),
                  dict(good, reserve_sites=[1.0]), dict(good, reserve_sites="1"),
                  dict(good, reserve_sites=[-1, 1])]
        for receipt in forged:
            with self.subTest(receipt=receipt), self.assertRaises(ValueError):
                coverage.inspect_gas_composition(program, dict(report, gas_composition=receipt))

    def test_scope_sites_are_bound_to_each_program(self):
        assignments = [("left", "a"*64, [[1, "range_check"]]), ("right", "b"*64, [[4, "range_check"]])]
        rows = [dict(case=name, operations={"reference": {
            "backend": {"sierra_sha256": digest}, "obligations": uses}}) for name, digest, uses in assignments]
        encoded = json.dumps([self.version, assignments], separators=(",", ":")).encode()
        pin = coverage.sha256(encoded).hexdigest()
        with patch.object(coverage, "REFERENCE_OBLIGATIONS", {self.version: pin, OTHER_VERSION: pin}):
            coverage.check_scope_sites(self.version, rows[::-1])
            with self.assertRaisesRegex(ValueError, "indexed proof obligations"):
                coverage.check_scope_sites(OTHER_VERSION, rows)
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

    def test_contract_rows_are_bound_to_each_route_and_program(self):
        rows = [dict(case=name, operations={route: {
            "backend": {"sierra_sha256": digest + route[0]},
            "contract_discharges": [[i, "external_air", ["air.pedersen"]]]} for route in ("reference", "native")})
            for name, digest, i in (("left", "a"*63, 1), ("right", "b"*63, 4))]
        pins = {route: {self.version: coverage.contract_pin(self.version, rows, route)}
                for route in ("reference", "native")}
        with patch.object(coverage, "REFERENCE_CONTRACTS", pins["reference"]), \
             patch.object(coverage, "NATIVE_CONTRACTS", pins["native"]):
            coverage.check_contract_sites(self.version, rows[::-1])
            for route in ("reference", "native"):
                for edit in ("site", "id", "digest", "drop", "add"):
                    mutated = deepcopy(rows)
                    proof = mutated[0]["operations"][route]
                    if edit == "site":
                        proof["contract_discharges"][0][0] += 1
                    elif edit == "id":
                        proof["contract_discharges"][0][2] = ["air.poseidon"]
                    elif edit == "digest":
                        proof["backend"]["sierra_sha256"] = "c"*64
                    elif edit == "drop":
                        proof["contract_discharges"] = []
                    else:
                        proof["contract_discharges"].append([9, "external_rc96", ["air.range_check96"]])
                    with self.subTest(route=route, edit=edit), \
                         self.assertRaisesRegex(ValueError, route + " contract rows changed"):
                        coverage.check_contract_sites(self.version, mutated)

    def test_recording_contract_pins_still_fails_on_a_mismatch(self):
        rows = [dict(case="only", operations={route: {
            "backend": {"sierra_sha256": "a"*63 + route[0]},
            "contract_discharges": [[1, "external_air", ["air.pedersen"]]]} for route in ("reference", "native")})]
        stale = {self.version: "0"*64}
        with patch.object(coverage, "REFERENCE_CONTRACTS", stale), \
             patch.object(coverage, "NATIVE_CONTRACTS", stale), \
             patch.object(coverage, "RECORDED_CONTRACTS", {}), \
             patch.object(coverage, "DEFERRED_CONTRACT_ERRORS", []):
            with self.assertRaisesRegex(ValueError, "contract rows changed"):
                coverage.check_contract_sites(self.version, rows)
            coverage.check_contract_sites(self.version, rows, record=True)
            self.assertEqual(coverage.RECORDED_CONTRACTS[f"{self.version}/reference"],
                             coverage.contract_pin(self.version, rows, "reference"))
            self.assertEqual(len(coverage.DEFERRED_CONTRACT_ERRORS), 2,
                             "a recorded mismatch is deferred, never dropped")

    def test_discharges_are_bound_to_each_route_and_program(self):
        rows = [dict(case=name, operations={route: {
            "backend": {"sierra_sha256": digest + route[0]},
            "discharges": [[i, "deferred", "proved.deferred_paired"]]} for route in ("reference", "native")})
            for name, digest, i in (("left", "a"*63, 1), ("right", "b"*63, 4))]
        pins = {route: {self.version: coverage.discharge_pin(self.version, rows, route)}
                for route in ("reference", "native")}
        with patch.object(coverage, "REFERENCE_DISCHARGES", pins["reference"]), \
             patch.object(coverage, "NATIVE_DISCHARGES", pins["native"]):
            coverage.check_discharge_sites(self.version, rows[::-1])
            for route in ("reference", "native"):
                for edit in ("site", "case", "digest", "drop", "add"):
                    mutated = deepcopy(rows)
                    proof = mutated[0]["operations"][route]
                    if edit == "site":
                        proof["discharges"][0][0] += 1
                    elif edit == "case":
                        mutated[0]["case"] = "other"
                    elif edit == "digest":
                        proof["backend"]["sierra_sha256"] = "c"*64
                    elif edit == "drop":
                        proof["discharges"] = []
                    else:
                        proof["discharges"].append([9, "external_debug", "proved.diagnostic"])
                    with self.subTest(route=route, edit=edit), \
                         self.assertRaisesRegex(ValueError, ("" if edit == "case" else route) + " discharges changed"):
                        coverage.check_discharge_sites(self.version, mutated)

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
        # Pretend that a second release is pinned, to see that proofs do not move between releases.
        name, other = "boolean_ops", OTHER_VERSION
        rows = [{"case": c, "source_proof": {}} for c in coverage.SOURCE_PROOFS]
        coverage.check_source_rows(UPSTREAM_VERSION, rows)
        with self.assertRaisesRegex(ValueError, "unexpected source proof"):
            coverage.check_source_rows(other, rows)
        coverage.check_source_rows(other, [])
        both = {c: (other, UPSTREAM_VERSION) for c in coverage.SOURCE_VERSIONS}
        old = [r for r in rows if r["case"] != "i128_ops"]
        only = dict(both, **{name: (UPSTREAM_VERSION,), "i128_ops": (UPSTREAM_VERSION,)})
        with patch.object(coverage, "SOURCE_VERSIONS", only), \
             patch.dict(coverage.MANIFESTS, {other: coverage.MANIFESTS[UPSTREAM_VERSION]}):
            coverage.check_source_policy()
            coverage.check_source_rows(UPSTREAM_VERSION, rows)
            self.assertFalse(coverage.registered(other, name))
            for wrong in (rows, old):
                with self.assertRaisesRegex(ValueError, "unexpected source proof"):
                    coverage.check_source_rows(other, wrong)
            coverage.check_source_rows(other, [r for r in old if r["case"] != name])
            with self.assertRaisesRegex(ValueError, "unexpected source proof"):
                coverage.check_source_rows(UPSTREAM_VERSION, [r for r in rows if r["case"] != name])
            with self.assertRaisesRegex(ValueError, "unregistered"):
                coverage.expected_metered(other, name, {}, False)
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
                coverage.expected_metered(OTHER_VERSION, name, hashes, False)
        # Closed programs keep their own label and carry no source model.
        closed = coverage.expected_metered("2.22.0", "felt_arith", hashes, False)
        self.assertEqual(closed["program"], "felt_arith")
        self.assertNotIn("source_model", closed)
        self.assertEqual([c for c in coverage.SOURCE_PROOFS if coverage.derived(c)], ["i128_ops", "sint_ops"])
        for case in ("i128_ops", "sint_ops"):
            integer = coverage.expected_metered("2.22.0", case, hashes, False)
            self.assertEqual((integer["program"], integer["source_model"]), ("derived", "derived-int/v1"))
            with self.assertRaisesRegex(ValueError, "unregistered"):
                coverage.expected_metered(OTHER_VERSION, case, hashes, False)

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
                      replays=25, refused=182, sha256=hashes, coordinated_alignments=rows["reference"])
        report["native"] = dict(sha256=native, replays=25, refused=182, detached_lir_refused=2,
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

    def test_receipt_free_rows_cannot_claim_a_receipt(self):
        # The relabelled version is legal for the same ID, so only the exact
        # per-statement assignment separates the two kinds of evidence.
        lean = dict(groups=[dict(rules="hc-math/store/v1", witnesses=["store_temp"]),
                            dict(rules="hc-math/enum/v1", witnesses=["enum_match_v2"])],
                    strength=dict(additional=[dict(rules=rules, names=ids)
                                              for rules, ids in coverage.math.ADDITIONAL.items()]))
        rules = coverage.math.site_rules(lean)
        self.assertEqual(rules["enum_match_v2"], {"hc-math/enum/v1", "hc-math/enum-dispatch/v1"})
        self.assertEqual({v for v in rules["store_temp"] if coverage.math.strength(v) == "receipt-bound"},
                         {"hc-math/cursor-store/v1", "hc-math/packet-store/v1"})
        site = [8, "store_temp", "hc-math/store/v1"]
        rows = [dict(case="fixture", operations={"reference": {"rows": [site, None]}})]
        encoded = json.dumps([["fixture", [site, None]]], separators=(",", ":")).encode()
        self.assertEqual(coverage.operation_counts(rows, "reference")["by_evidence"], {"receipt-free": 1})
        with patch.dict(coverage.REFERENCE_OPERATIONS, {self.version: coverage.sha256(encoded).hexdigest()}):
            coverage.check_operation_scope(self.version, rows)
            for claim in ("hc-math/packet-store/v1", "hc-math/cursor-store/v1"):
                site[2] = claim
                self.assertEqual(coverage.operation_counts(rows, "reference")["by_evidence"], {"receipt-bound": 1})
                with self.subTest(claim=claim), self.assertRaisesRegex(ValueError, "operation coverage changed"):
                    coverage.check_operation_scope(self.version, rows)
        for unknown in ("hc-math/store/v2", "hc-math/packet-store/v0", ""):
            with self.subTest(unknown=unknown), self.assertRaisesRegex(ValueError, "unreviewed rules version"):
                coverage.math.strength(unknown)

    def test_rule_must_belong_to_the_operation(self):
        """A packet or dispatch version on another operation is refused before any pin."""
        program = dict(statements=[{"Invocation": {"libfunc_id": {"id": 4}}}, {"Return": []}],
                       libfunc_declarations=[dict(id={"id": 4}, long_id=dict(generic_id="enum_match_v2"))],
                       type_declarations=[], funcs=[])
        raw = json.dumps(program).encode()
        proof = dict(kernel=True, scope="complete", format="hc-check/sierra-casm/v1", mode="metered",
                     proof_scopes={}, sierra_sha256=coverage.sha256(raw).hexdigest(),
                     **{k + "_sha256": "a" * 64 for k in ("casm", "certificate", "meta", "costs")})
        rules = {"enum_match_v2": frozenset(["hc-math/enum/v1", "hc-math/enum-dispatch/v1"])}

        def inspect(version):
            return coverage.inspect_operations(self.version, raw, dict(
                format="hc-check/operation-coverage/v5", upstream="cairo-lang-" + self.version, production=False,
                scope="standalone-specializations", statements=2, backend=proof, every_invocation=True,
                gas_composition=dict(status="open", reason="OBL-GAS-COMPOSE: test"),
                range_segment=dict(coverage.RANGE_SEGMENT, discharged=False, open_obligations=[],
                                   runtime_return=dict(coverage.RANGE_RETURN, required=False)),
                ownership=dict(coverage.OWNERSHIP, verified=False, writes=[], contract=dict(
                    coverage.OWNERSHIP_CONTRACT, verified=False, sites=None, makers=None, fresh=[]),
                    append=dict(coverage.OWNERSHIP_APPEND, verified=False, fresh=[]),
                    calls=dict(coverage.OWNERSHIP_CALLS, verified=False, entries=[], fresh=[]),
                    arena=dict(coverage.OWNERSHIP_ARENA, verified=False, entries=[], sites=[])),
                discharges=[], discharge_theorems={}, contract_discharges=[], contract_theorems={},
                assumed_contracts={}, assurance="in-model",
                obligations=[], rows=[[4, "enum_match_v2", version], None],
                **coverage.returned_calls.fields([])), rules)

        self.assertEqual(inspect("hc-math/enum-dispatch/v1")[0], {"hc-math/enum-dispatch/v1": 1})
        for wrong in ("hc-math/packet-enum/v1", "hc-math/packet-match/v1", "hc-math/enum", 7):
            with self.subTest(wrong=wrong), self.assertRaisesRegex(ValueError, "unsupported mathematical rule"):
                inspect(wrong)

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
        claims = dict(upstream="cairo-lang-2.22.0", functions=5, statements=46, scope="all-functions-outcomes",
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
        report = dict(format="hc-test/source-field/v1", upstream="cairo-lang-2.22.0",
                      production=False, replays=10, refused=202, sha256=hashes)
        coverage.verify_source_report(self.version, "felt_arith", report, hashes)
        changed = [dict(sha256={**hashes, k: "f" * 64}) for k in names]
        changed.extend([dict(production=True), dict(production=0), dict(upstream=f"cairo-lang-{OTHER_VERSION}"),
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

    def test_range_segment_verdict(self):
        uses = [[3, "deferred"], [4, "range_check"], [9, "range_check"]]
        local = dict(coverage.RANGE_RETURN, required=False)
        good = dict(coverage.RANGE_SEGMENT, discharged=True, open_obligations=[[3, "deferred"]],
                    runtime_return=local)
        coverage.inspect_range_segment(uses, good)
        kept = dict(good, discharged=False, open_obligations=uses)
        coverage.inspect_range_segment(uses, kept)
        bad = [dict(good, discharged=False), dict(kept, discharged=True), dict(good, discharged=1),
               dict(good, open_obligations=[]), dict(good, open_obligations=uses[:2]),
               dict(kept, open_obligations=[[3, "deferred"]]), dict(good, assumption="none"),
               dict(good, theorem="HairyCairoChecker.V1.check_sound"),
               {k: v for k, v in good.items() if k != "receipt_theorem"}, dict(good, extra=True), None,
               {k: v for k, v in good.items() if k != "runtime_return"}, dict(good, runtime_return=None),
               *(dict(good, runtime_return=tail) for tail in (
                   dict(local, required=True), dict(local, required=0), dict(local, assumption="none"),
                   dict(local, policy="air.range_check"), dict(local, extra=1), {"required": False}))]
        for probe in bad:
            with self.subTest(probe=probe), self.assertRaisesRegex(ValueError, "range segment"):
                coverage.inspect_range_segment(uses, probe)
        # An artifact that calls the runner's return word cannot hide that dependency.
        called = [[1, "runtime_return"], *uses]
        tailed = dict(good, open_obligations=called[:2], runtime_return=dict(local, required=True))
        coverage.inspect_range_segment(called, tailed)
        self.assertEqual(coverage.range_policies(tailed), {coverage.RANGE_POLICY, coverage.RANGE_TAIL_POLICY})
        self.assertEqual(coverage.range_policies(good), {coverage.RANGE_POLICY})
        with self.assertRaisesRegex(ValueError, "hides or invents"):
            coverage.inspect_range_segment(called, dict(tailed, runtime_return=local))

    def test_range_segment_discharges_are_pinned(self):
        uses = [[2, "range_check"]]
        def report(discharged, obligations=uses):
            return dict(obligations=deepcopy(obligations), range_segment=dict(
                coverage.RANGE_SEGMENT, discharged=discharged,
                runtime_return=dict(coverage.RANGE_RETURN, required=["runtime_return"] in [u[1:] for u in obligations]),
                open_obligations=[u for u in obligations if not (discharged and u[1] == "range_check")]))
        rows = [dict(case="left", operations=dict(reference=report(True), native=report(False))),
                dict(case="right", operations=dict(reference=report(True), native=report(True))),
                dict(case="plain", operations=dict(reference=report(True, []), native=report(False, [])))]
        pin = {"reference": ["left", "right"], "native": ["right"]}
        self.assertEqual(coverage.range_discharges(self.version, rows), (pin, {}))
        called = deepcopy(rows)
        called[1]["operations"]["native"] = report(True, [[1, "runtime_return"], *uses])
        tail = {"native": ["right"]}
        self.assertEqual(coverage.range_discharges(self.version, called), (pin, tail))
        # A verdict that starts or stops needing the runner's return word needs review too.
        for pinned, passing, failing in (({}, rows, called), (tail, called, rows)):
            with patch.object(coverage, "RANGE_DISCHARGED", {self.version: pin}), \
                    patch.object(coverage, "RANGE_RUNTIME_RETURN", {self.version: pinned}):
                coverage.check_range_segments(self.version, passing)
                with self.assertRaisesRegex(ValueError, "range segment"):
                    coverage.check_range_segments(self.version, failing)
        with patch.object(coverage, "RANGE_DISCHARGED", {self.version: pin}), \
                patch.object(coverage, "RANGE_RUNTIME_RETURN", {self.version: {}}):
            coverage.check_range_segments(self.version, rows[::-1])
            # A program without range rows changes nothing either way.
            changed = deepcopy(rows)
            changed[2]["operations"]["native"] = report(True, [])
            coverage.check_range_segments(self.version, changed)
            for edit in ("lost", "gained", "renamed", "forged", "missing"):
                changed = deepcopy(rows)
                ops = changed[0]["operations"]
                if edit == "lost":
                    changed[1]["operations"]["native"] = report(False)
                elif edit == "gained":
                    ops["native"] = report(True)
                elif edit == "renamed":
                    changed[1]["case"] = "other"
                elif edit == "forged":
                    ops["native"]["range_segment"]["open_obligations"] = []
                else:
                    del ops["native"]["range_segment"]
                with self.subTest(edit=edit), self.assertRaisesRegex(ValueError, "range segment"):
                    coverage.check_range_segments(self.version, changed)

    def test_gas_group_bindings(self):
        case = "gas_balance"
        program = json.loads((COMMITTED / case / "program.sierra.json").read_bytes())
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
            program = json.loads((COMMITTED / case / "program.sierra.json").read_bytes())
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
            report = dict(format="hc-test/source-addresses/v1", upstream="cairo-lang-2.22.0",
                          production=False, replays=32, refused=674, sha256=hashes)
            extra = dict(report, format="hc-test/address-witnesses/v1", replays=9, refused=11)
            if paired:
                report["native"] = dict(sha256=native, replays=32, refused=674, detached_lir_refused=2)
                extra["native"] = dict(report["native"], replays=9, refused=11)

            def check(proof):
                coverage.verify_source_report(self.version, case, proof, hashes, None, native if paired else None)

            check(dict(report, alternate_witnesses=extra))
            with self.assertRaisesRegex(ValueError, "proof binding"):
                check(report)
            for wrong in [dict(extra, sha256=native), dict(extra, refused=10), dict(extra, replays=8),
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
                                             ("legacy_constants", "constants", 1, 22),
                                             ("ap_revocation", "revocation", 10, 149),
                                             ("int_consts", "integers", 13, 324),
                                             ("gas_balance", "gas-balance", 9, 202),
                                             ("conversions", "conversions", 14, 453),
                                             ("bounded_guarantees", "guarantees", 20, 460)):
            report = dict(format=f"hc-test/source-{name}/v1", upstream="cairo-lang-2.22.0",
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


class ReleaseProfile(TestCase):
    """The report covers the 2.22.0 release and nothing else."""

    def produce(self, *argv):
        measured = []

        def fake(checker, version, base, oracle, jobs, native=None, record=False):
            measured.append((version, base, oracle))
            return {"manifest_sha256": coverage.MANIFESTS[version][0], "summary": {}, "cases": []}

        out = Path("/nonexistent/hc-report.json")
        written = {}
        with patch.object(coverage, "profile", side_effect=fake), \
             patch.object(coverage, "digest", return_value="f" * 64), \
             patch.object(Path, "mkdir"), \
             patch.object(Path, "write_text", lambda path, text: written.update({path: text})), \
             patch.object(sys, "argv", ["check_automatic_coverage.py", "--report", str(out), *argv]):
            coverage.main()
        return measured, json.loads(written[out])

    def test_default_is_release_only(self):
        for argv in ((), ("--current",), ("--current", str(coverage.CURRENT))):
            with self.subTest(argv=argv):
                measured, report = self.produce(*argv)
                self.assertEqual([v for v, _, _ in measured], ["2.22.0"])
                self.assertEqual(measured[0][1], coverage.CURRENT)
                self.assertEqual(report["release"], "2.22.0")
                self.assertEqual(list(report["profiles"]), ["2.22.0"])

    def test_no_other_release_can_be_requested(self):
        for argv in (("--legacy",), ("--legacy-oracle", "hc-oracle")):
            with self.subTest(argv=argv), patch("sys.stderr"), self.assertRaises(SystemExit):
                self.produce(*argv)
        self.assertEqual(list(coverage.MANIFESTS), [UPSTREAM_VERSION])


if __name__ == "__main__":
    main()
