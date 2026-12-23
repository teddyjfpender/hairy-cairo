"""Check the receipt field and the separate view for returned direct calls."""
from copy import deepcopy
import contextlib
import io
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_release_coverage as gate  # noqa: E402
import returned_calls as calls  # noqa: E402

V = "2.22.0"
PAIRS = [[1, 0], [3, 0]]


def report(rows, pairs, typing=None, unresolved=(), counted=False):
    proved = [p for p in pairs if p[0] not in unresolved] if typing else []
    return dict(rows=rows, returned_calls=calls.field(pairs, typing, unresolved),
                counted_calls=calls.counted_field(proved if counted else [], typing))


def call_rows(*others):
    """Two calls at statements 1 and 3, and other uncovered operations after them."""
    return [[1, "drop", "hc-math/drop/v1"], [7, calls.CALL, None], None, [7, calls.CALL, None],
            *([9, name, None] for name in others), None]


def coverage(**programs):
    """One profile. Both routes of a program share the report."""
    return dict(profiles={V: dict(cases=[
        dict(case=name, operations={route: item for route in calls.ROUTES}) for name, item in programs.items()])})


def lines(name, sites, ids):
    return [f"{V}/{name}: missing paired source proof (no registered source proof)",
            *(f"{V}/{name}/{route}: {sites} uncovered invocations across {ids} operation IDs" for route in calls.ROUTES)]


class Field(unittest.TestCase):
    def test_accepts_only_the_exact_field(self):
        for typing in (None, *calls.TYPING):
            for unresolved in ((), (3,), (1, 3)):
                calls.inspect(report(call_rows(), PAIRS, typing, unresolved), PAIRS)

    def test_forged_fields(self):
        good = report(call_rows(), PAIRS)
        for key, value in [
                ("claim", "hc-call/returned/v2"), ("claim", "hc-math/call/v1"), ("theorem", calls.TYPED_THEOREM),
                ("sites", []), ("sites", [[1, 0]]), ("sites", [[1, 0], [3, 2]]), ("sites", [[3, 0], [1, 0]]),
                ("sites", [*PAIRS, [4, 0]]), ("sites", [[1, 0], [1, 0]]), ("sites", [[1, False], [3, 0]]),
                ("unresolved", [1]), ("unresolved", [0]), ("unresolved", [True]), ("unresolved", None),
                ("unresolved", [3, 1]), ("unresolved", [3, 3]),
                ("premises", calls.PREMISES[1:]), ("premises", []), ("ill_typed", "excluded-for-admissible-arguments"),
                ("typing", "unique-raw"), ("typing", "unknown"), ("typed_theorem", calls.TYPED_THEOREM),
                ("termination", True), ("termination", 0), ("machine_existence", True), ("source_preservation", True),
                ("counted", True)]:
            with self.subTest(key=key, value=value):
                bad = deepcopy(good)
                bad["returned_calls"][key] = value
                with self.assertRaises(ValueError):
                    calls.inspect(bad, PAIRS)
        for key in good["returned_calls"]:
            with self.subTest(missing=key), self.assertRaises(ValueError):
                bad = deepcopy(good)
                del bad["returned_calls"][key]
                calls.inspect(bad, PAIRS)
        with self.assertRaisesRegex(ValueError, "missing returned call evidence"):
            calls.inspect(dict(rows=call_rows()), PAIRS)

    def test_counted_field(self):
        """Only listed calls under a typing policy count, and no key of the field can differ."""
        for typing in calls.TYPING:
            for unresolved, proved in ((), [1, 3]), ((3,), [1]):
                good = report(call_rows(), PAIRS, typing, unresolved, counted=True)
                calls.inspect(good, PAIRS)
                self.assertEqual(calls.counted(good), proved)
                self.assertEqual(calls.uncovered(good), {calls.CALL: 1} if unresolved else {})
        # A checker that proves fewer calls is honest. The rest stays open.
        some = report(call_rows(), PAIRS, "unique-raw")
        some["counted_calls"] = calls.counted_field(PAIRS[1:], "unique-raw")
        calls.inspect(some, PAIRS)
        self.assertEqual((calls.counted(some), calls.uncovered(some)), ([3], {calls.CALL: 1}))
        off = report(call_rows(), PAIRS)
        calls.inspect(off, PAIRS)
        self.assertEqual(calls.counted(off), [])
        with self.assertRaisesRegex(ValueError, "only under a typing policy"):
            calls.counted_field(PAIRS)
        good = report(call_rows(), PAIRS, "exact-family", counted=True)
        for key, value in [
                ("claim", calls.CLAIM), ("claim", "hc-call/terminating/v2"), ("status", calls.OPEN), ("status", "proved"),
                ("sites", [[1, 0], [3, 2]]), ("sites", [[3, 0], [1, 0]]), ("sites", [[1, 0], [1, 0]]),
                ("sites", [[0, 0]]), ("sites", [[True, 0]]), ("sites", None), ("typing", "unique-raw"), ("typing", None),
                ("typing", "safe-typed-returns"), ("theorem", calls.THEOREM), ("theorem", None),
                ("reached_theorem", calls.TYPED_THEOREM), ("machine_theorem", None), ("premises", []),
                ("premises", calls.COUNTED_PREMISES[1:]), ("machine_premises", calls.PREMISES[1:]), ("termination", True),
                ("termination", None), ("machine_existence", True), ("machine_existence", 0),
                ("source_preservation", True), ("production", True)]:
            with self.subTest(key=key, value=value), self.assertRaises(ValueError):
                calls.inspect(dict(good, counted_calls=dict(good["counted_calls"], **{key: value})), PAIRS)
        for key in good["counted_calls"]:
            with self.subTest(missing=key), self.assertRaises(ValueError):
                calls.inspect(dict(good, counted_calls={
                    k: v for k, v in good["counted_calls"].items() if k != key}), PAIRS)
        # An untyped report cannot borrow the field of a typed one, in whole or only its sites.
        for forged in (good["counted_calls"], dict(off["counted_calls"], sites=PAIRS),
                       dict(good["counted_calls"], typing=None)):
            with self.subTest(forged=forged["status"]), self.assertRaises(ValueError):
                calls.inspect(dict(off, counted_calls=forged), PAIRS)
        with self.assertRaisesRegex(ValueError, "missing counted call evidence"):
            calls.inspect({k: v for k, v in good.items() if k != "counted_calls"}, PAIRS)

    def test_a_call_never_becomes_a_covered_operation(self):
        for claim in (calls.CLAIM, "hc-math/call/v1"):
            bad = report(call_rows(), PAIRS)
            bad["rows"][1] = [7, calls.CALL, claim]
            with self.subTest(claim=claim), self.assertRaisesRegex(ValueError, "counted as a covered operation"):
                calls.inspect(bad, PAIRS)
        # The rules of the release gate do not know the claim either.
        self.assertNotIn(calls.CALL, gate.auto.operation_rules())
        with self.assertRaisesRegex(ValueError, "unreviewed rules version"):
            gate.math.strength(calls.CLAIM)

    def test_typing_comes_from_the_semantic_receipt(self):
        accepted, refused = dict(returns="exact-family"), dict(refusal="OBL-SEMANTIC: no")
        calls.check_typing(report(call_rows(), PAIRS, "exact-family"), accepted)
        calls.check_typing(report(call_rows(), PAIRS), refused)
        for typing, result in [("unique-raw", accepted), (None, accepted), ("exact-family", refused),
                               ("unique-raw", dict(refused, returns="unique-raw"))]:
            with self.subTest(typing=typing), self.assertRaisesRegex(ValueError, "semantic receipt"):
                calls.check_typing(report(call_rows(), PAIRS, typing), result)
        # Each field is compared on its own.
        for key in ("returned_calls", "counted_calls"):
            bad = report(call_rows(), PAIRS, "exact-family", counted=True)
            bad[key] = dict(bad[key], typing="unique-raw")
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, "semantic receipt"):
                calls.check_typing(bad, accepted)


class View(unittest.TestCase):
    def test_only_lines_about_calls_close(self):
        data = coverage(only=report(call_rows(), PAIRS, "unique-raw"),
                        mixed=report(call_rows("blake", "blake", "ec"), PAIRS),
                        part=report(call_rows(), PAIRS, None, (3,)), done=report([None], []))
        issues = [*lines("only", 2, 1), *lines("mixed", 5, 3), *lines("part", 2, 1),
                  f"{V}/only/native: unproved range_check at statements 0", f"{V}/corpus/done: unresolved gas",
                  "op_3: missing bridge"]
        before = list(issues)
        view = calls.view(data, issues)[V]
        self.assertEqual(issues, before)
        self.assertFalse(view["counted"])
        self.assertEqual(len(view["closed"]), 2)
        self.assertEqual(len(view["reduced"]), 4)
        self.assertIn(f"{V}/mixed/native: 3 uncovered invocations across 2 operation IDs", view["open"])
        self.assertIn(f"{V}/part/native: 1 uncovered invocations across 1 operation IDs", view["open"])
        self.assertIn(f"{V}/only/native: unproved range_check at statements 0", view["open"])
        self.assertEqual(view["sites"], {"calls": 10, "reference": 5, "native": 5, "possible": 6,
                                         "excluded-for-admissible-arguments": 4})
        self.assertEqual(view["programs"], dict(total=4, covered=1, covered_in_view=2))
        # Every program still has its missing source proof or replay line, so no row closes.
        self.assertEqual(view["rows"], dict(total=8, clean=0, clean_in_view=0))

    def test_a_row_closes_only_without_any_other_line(self):
        data = coverage(only=report(call_rows(), PAIRS))
        view = calls.view(data, lines("only", 2, 1)[1:])[V]
        self.assertEqual((view["rows"]["clean"], view["rows"]["clean_in_view"], view["open"]), (0, 2, []))

    def test_counted_calls_are_not_in_the_view(self):
        """The gate has no line for them, so the view must neither expect nor close one."""
        data = coverage(only=report(call_rows(), PAIRS, "unique-raw", counted=True),
                        mixed=report(call_rows("blake"), PAIRS, "unique-raw", (3,), counted=True))
        issues = [lines("only", 0, 0)[0], *lines("mixed", 2, 2)]
        view = calls.view(data, issues)[V]
        self.assertEqual((view["closed"], view["reduced"], view["sites"]), ([], [], {}))
        self.assertEqual(view["open"], issues)
        with self.assertRaisesRegex(ValueError, "differ from the gate"):
            calls.view(data, lines("only", 2, 1))

    def test_detached_lines(self):
        data = coverage(only=report(call_rows(), PAIRS))
        for line in (f"{V}/only/native: 3 uncovered invocations across 1 operation IDs",
                     f"{V}/only/native: 2 uncovered invocations across 2 operation IDs",
                     f"{V}/other/native: 2 uncovered invocations across 1 operation IDs",
                     f"{V}/only: 2 uncovered invocations across 1 operation IDs"):
            with self.subTest(line=line), self.assertRaises(ValueError):
                calls.view(data, [line])


class Gate(unittest.TestCase):
    """The option adds a section and changes neither the open lines nor the exit status."""

    def run_gate(self, issues, *options):
        out = io.StringIO()

        def by_policy(*args):
            return list(issues), list(issues), [list(issues) for _ in args[-1]]

        with tempfile.TemporaryDirectory() as work, patch.object(gate, "gaps_by_policy", side_effect=by_policy), \
             patch.object(gate, "replay_gaps", return_value=[]), \
             patch.object(gate.math, "lean_inventory", return_value={}), \
             patch.object(gate.math, "report", return_value={}), patch.object(gate.math, "check_snapshot"), \
             patch.object(gate.math, "site_rules", return_value={}), \
             patch.object(sys, "argv", ["gate", work + "/coverage.json", __file__, *options]), \
             contextlib.redirect_stdout(out), contextlib.redirect_stderr(io.StringIO()):
            Path(work, "coverage.json").write_text(json.dumps(coverage(only=report(call_rows(), PAIRS))))
            try:
                gate.main()
                verdict = None
            except SystemExit as stop:
                verdict = stop.code
        return verdict, out.getvalue()

    def test_verdict_is_the_same(self):
        for issues in (lines("only", 2, 1), lines("only", 2, 1)[1:], []):
            with self.subTest(issues=len(issues)):
                off, plain = self.run_gate(issues)
                on, shown = self.run_gate(issues, "--show-returned-calls")
                self.assertEqual(off, on)
                self.assertEqual(off is None, not issues)
                self.assertNotIn("returned", plain)
                self.assertIn("Not counted by the gate", shown)
        # No switch for trusted contracts enables this section, and it closes nothing under one.
        for options in (("--assume-all",), ("--view", "production")):
            with self.subTest(options=options):
                self.assertNotIn("Not counted by the gate", self.run_gate([], *options)[1])
                issues = lines("only", 2, 1)[1:]
                self.assertEqual(self.run_gate(issues, *options)[0],
                                 self.run_gate(issues, *options, "--show-returned-calls")[0])

    def test_field_is_checked_without_the_option(self):
        call = {"id": {"id": 7}, "long_id": {"generic_id": calls.CALL, "generic_args": [{"UserFunc": {"id": 5}}]}}
        invoke = {"Invocation": dict(libfunc_id={"id": 7}, args=[], branches=[dict(target="Fallthrough", results=[])])}
        raw = json.dumps(dict(
            statements=[{"Return": []}, invoke, {"Return": []}], type_declarations=[], libfunc_declarations=[call],
            funcs=[dict(id={"id": 5}, params=[], signature={"param_types": [], "ret_types": []}, entry_point=0)])).encode()
        proof = dict(kernel=True, scope="complete", format="hc-check/sierra-casm/v1", mode="metered",
                     proof_scopes={}, sierra_sha256=gate.auto.sha256(raw).hexdigest(),
                     **{k + "_sha256": "a" * 64 for k in ("casm", "certificate", "meta", "costs")})
        auto, off = gate.auto, dict(verified=False)
        good = dict(format="hc-check/operation-coverage/v5", upstream="cairo-lang-" + V, production=False,
                    scope="standalone-specializations", statements=3, backend=proof, every_invocation=False,
                    obligations=[], rows=[None, [7, calls.CALL, None], None], **calls.fields([[1, 0]]),
                    gas_composition=dict(status="open", reason="OBL-GAS-COMPOSE: test"),
                    range_segment=dict(auto.RANGE_SEGMENT, discharged=False, open_obligations=[],
                                       runtime_return=dict(auto.RANGE_RETURN, required=False)),
                    ownership=dict(
                        auto.OWNERSHIP, **off, writes=[],
                        contract=dict(auto.OWNERSHIP_CONTRACT, **off, sites=None, makers=None, fresh=[]),
                        append=dict(auto.OWNERSHIP_APPEND, **off, fresh=[]),
                        calls=dict(auto.OWNERSHIP_CALLS, **off, entries=[[5, [], []]], fresh=[]),
                        arena=dict(auto.OWNERSHIP_ARENA, **off, entries=[], sites=[])),
                    discharges=[], discharge_theorems={}, contract_discharges=[], contract_theorems={},
                    assumed_contracts={}, assurance="in-model")
        self.assertEqual(gate.auto.inspect_operations(V, raw, good, {}), ({}, {calls.CALL: 1}))
        for forged in (calls.field([]), calls.field([[1, 2]]), calls.field([[1, 0]]) | {"termination": True}):
            with self.subTest(forged=forged), self.assertRaisesRegex(ValueError, "returned call"):
                gate.auto.inspect_operations(V, raw, dict(good, returned_calls=forged), {})
        covered = dict(good, every_invocation=True, rows=[None, [7, calls.CALL, calls.CLAIM], None])
        with self.assertRaisesRegex(ValueError, "unsupported mathematical rule"):
            gate.auto.inspect_operations(V, raw, covered, {})


if __name__ == "__main__":
    unittest.main()
