"""Focused native role, outcome and execution receipt mutation tests."""

from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from unittest import TestCase, main
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import native_outcomes as native  # noqa: E402
from native_outcomes import ALLOC, K, M, P, RC  # noqa: E402


class TestNativeOutcomes(TestCase):
    def test_independent_arithmetic_and_padding(self):
        split = native._limbs
        cases = [
            ("match_enum", [[5, 0, 65535]], [65535**2]),
            ("match_enum", [[5, 0, 65536]], "u32_mul Overflow"),
            ("match_enum", [[3, 1, 2**32-1]], [2**32-1]),
            ("match_enum", [[3, 65536, 65536]], "u32_mul Overflow"),
            ("match_enum", [[1, 0, 0]], [0]),
            ("i8_math", [[P-40], [23]], [31]),
            ("i8_math", [[P-128], [1]], "i8_sub Underflow"),
            ("i8_math", [[P-128], [0]], "i8_neg Underflow"),
            ("i128_math", [[P-1]], [25]),
            ("i128_math", [[2**63]], "i128_mul Overflow"),
            ("small_checks", [[0], [1], [1], [2]], "u16_sub Overflow"),
            ("struct_option", [[P-17, 25]], [0, 42]),
            ("tuple_struct", [[2**63-1, 1], [0, 0]], "i64_add Overflow"),
            ("u256_math", [split(0), split(K)], "u256_mul Overflow"),
            ("u256_muldiv", [split(M-1), split(M-1), split(1), [0]], [1, 0, 0]),
            ("u256_muldiv", [split(M-2), split(M-2), split(M-3), [1]], "u256_add Overflow"),
            ("u512_divmod", [split(M-1), split(M-2), split(M-3)], [2, 0]),
        ]
        for name, args, expected in cases:
            with self.subTest(name=name, expected=expected):
                self.assertEqual(native._answer(name, args), expected)
        self.assertEqual(native._render([5], 3), ([[RC + 3], [0, 0, 5]], None))
        self.assertEqual(native._render([0, 1], 99, True), ([[RC + 99], [0, 1]], None))
        self.assertEqual(native._render("panic", 0, minimum=3),
                         ([[RC], [1, 0, ALLOC, ALLOC+1]], int.from_bytes(b"panic", "big")))

    def test_match_enum_requires_exact_long_selector_padding_and_payload(self):
        for cells in [[2, 0, 0], [4, 3, 5], [5, 1, 0], [1, 0, 1], [1, 1, 0],
                      [3, 2**32, 0], [3, 0, 2**32], [5, 0, 2**32], [5, 0], [1, 0, 0, 0]]:
            with self.subTest(cells=cells), self.assertRaises(ValueError):
                native._answer("match_enum", [cells])

    def test_roles_follow_declarations_instead_of_debug_names(self):
        def decl(g, *args):
            return dict(generic_id=g, generic_args=list(args))

        a = {"UserType": {"id": [1]}}
        types = {7: decl("felt252"), 11: decl("Struct", a), 12: decl("Array", {"Type": {"id": 7}}),
                 14: decl("Struct", a, {"Type": {"id": 11}}, {"Type": {"id": 12}})}
        param = dict(id=7, debug_name="RangeCheck")
        sig = dict(param_types=[param], ret_types=[{"id": 14}])
        function = dict(id=dict(id=93, debug_name="main"), params=[dict(ty=param)], signature=sig)
        self.assertEqual(native._role("u32_math", types, function), "terminal")
        function["params"] = [dict(ty=dict(id=12))]
        with self.assertRaisesRegex(ValueError, "parameter mismatch"):
            native._role("u32_math", types, function)
        function["params"] = [dict(ty=param)]
        with self.assertRaisesRegex(ValueError, "wrong ABI"):
            native._role("u32_math", {**types, 7: decl("u32")}, function)
        with self.assertRaisesRegex(ValueError, "cyclic"):
            native._role("u32_math", {**types, 12: decl("Array", {"Type": {"id": 12}})}, function)

    def test_literal_uses_the_actual_constant(self):
        f = dict(entry_point=0, id=dict(debug_name="panic_with_const_felt252::<0>"))
        p = dict(statements=[dict(Invocation=dict(libfunc_id=dict(id=3), args=[]))])
        lib = {3: dict(generic_id="const_as_immediate", generic_args=[{"Type": {"id": 1}}])}
        ty = {0: dict(generic_id="felt252", generic_args=[]),
              1: dict(generic_id="Const", generic_args=[{"Type": {"id": 0}}, {"Value": [1, [5, 2]]}])}
        self.assertEqual(native._literal(p, ty, lib, f), 5 + 2*2**32)
        for bad in [[-1, [5, 2]], [1, []], [1, [5, 0]], [1, [True]], [1, [2**32]]]:
            ty[1]["generic_args"][1]["Value"] = bad
            with self.assertRaises(ValueError):
                native._literal(p, ty, lib, f)


class TestNativeEvidence(TestCase):
    def setUp(self):
        self.name, self.version = "u512_divmod", "2.22.0"
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.base, self.scratch = Path(tmp.name) / "base", Path(tmp.name) / "work"
        self.work = self.scratch / self.name / "native"
        self.work.mkdir(parents=True)
        (self.base / self.name).mkdir(parents=True)
        (self.base / self.name / "run.json").write_text("observation")
        names = {"sierra": "program.sierra", "casm": "program.casm", "meta": "meta",
                 "costs": "costs", "certificate": "cert"}
        backend = dict(format="hc-check/sierra-casm/v1", mode="metered", scope="complete", kernel=True)
        for key, file in names.items():
            (self.work / (file + ".json")).write_text(key)
            backend[key + "_sha256"] = sha256(key.encode()).hexdigest()
        for item in ("lir", "lir-cert", "native-outcomes"):
            (self.work / (item + ".json")).write_text(item)
        lir = dict(format="hc-check/lir-sierra/v1", upstream="cairo-lang-2.22.0", metered=True,
                   lir_sha256=sha256(b"lir").hexdigest(), certificate_sha256=sha256(b"lir-cert").hexdigest(),
                   sierra_sha256=backend["sierra_sha256"], functions=4, statements=133, blocks=6,
                   fragment="linear-blocks-v1", theorem="HairyCairoChecker.LirSierra.backward",
                   composition="HairyCairoChecker.LirSierra.check_sound_typed")
        (self.work / "lir-receipt.json").write_text(json.dumps(lir))
        proof = native.semantic.contract(self.version, "exact-family", backend, 4, 133, lir)
        self.row = dict(case=self.name, status="typed", native_sierra="sierra", native_lir=lir,
                        semantics=dict(native=proof), operations=dict(native=dict(backend=backend)))
        trials = sha256(b"native-outcomes").hexdigest()
        pin = sha256(native.semantic.encoded([[self.name, trials]])).hexdigest()
        for field, value in [("FLOOR", {self.name: (4, 133, 9, 1582, 4)}), ("TRIALS_SHA", pin)]:
            change = patch.object(native, field, value)
            change.start()
            self.addCleanup(change.stop)
        self.report = native._expected(self.version, self.name, self.base / self.name, self.work, self.row)

    def check(self, row, *reports):
        return native._attach(self.version, self.base, self.scratch, [row], reports)

    def test_native_extra_wrapper_is_not_raw_determinism(self):
        self.assertEqual(self.check(deepcopy(self.row), self.report),
                         dict(programs=1, terminal_helpers=1, entries=4, statements=133,
                              runs=9, steps=1582, allocations=4))
        for part, key, bad in [("semantics", "returns", "unique-raw"), ("semantics", "machine_existence", True),
                               ("semantics", "source_preservation", True), ("lir", "metered", 1),
                               ("lir", "blocks", True), ("lir", "functions", 3)]:
            changed = deepcopy(self.row)
            target = changed["semantics"]["native"] if part == "semantics" else changed["native_lir"]
            target[key] = bad
            with self.subTest(key=key), self.assertRaises(ValueError):
                self.check(changed, self.report)
        with self.assertRaises(ValueError):
            self.check(dict(self.row, status="conditional"), self.report)

    def test_fields_and_membership_are_exact(self):
        for count in (0, 2):
            with self.assertRaises(ValueError):
                self.check(self.row, *([self.report] * count))
        for section in (None, "sha256", "terminal_payload"):
            for key in self.report if section is None else self.report[section]:
                changed = deepcopy(self.report)
                target = changed if section is None else changed[section]
                target[key] = True
                with self.subTest(key=key), self.assertRaises(ValueError):
                    self.check(self.row, changed)
        self.assertNotIn("native_outcome_execution", self.row)

    def test_changed_trial_and_matching_report_still_fail(self):
        (self.work / "native-outcomes.json").write_bytes(b"substitute trial")
        self.report["sha256"]["trials"] = sha256(b"substitute trial").hexdigest()
        with self.assertRaisesRegex(ValueError, "unreviewed"):
            self.check(self.row, self.report)
        self.assertNotIn("native_outcome_execution", self.row)


if __name__ == "__main__":
    main()
