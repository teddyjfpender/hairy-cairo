"""Check the frontier's incidence, greedy order and agreement with the gate."""
import argparse
from copy import deepcopy
import json
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import obligation_frontier as frontier  # noqa: E402
import test_release_coverage as release  # noqa: E402

Gap = frontier.gate.Gap
V = "2.22.0"


def op(name, route, **missing):
    total = sum(missing.values())
    return Gap("operations", V, name, route, tuple(sorted(missing.items())),
               f"{V}/{name}/{route}: {total} uncovered invocations across {len(missing)} operation IDs")


def scope(name, route, label, *sites):
    return Gap("premise", V, name, route, (("scope:" + label, 0),),
               f"{V}/{name}/{route}: unproved {label} at statements {','.join(map(str, sites))}")


def typing(name):
    return Gap("typing", V, name, None, (("typing", 0),), f"{V}/{name}: incomplete typing")


def universe(*names):
    return [(V, name, route) for name in names for route in frontier.ROUTES]


class Incidence(unittest.TestCase):
    def test_only_blocker_counts_rows_with_nothing_else(self):
        gaps = [op("a", "reference", array_get=3), op("a", "native", array_get=2, array_len=1),
                scope("b", "native", "range_check", 4), op("b", "native", array_get=1), typing("c")]
        result = frontier.analyse(universe("a", "b", "c", "d"), gaps)
        stats = {b["blocker"]: b for b in result["blockers"]}
        self.assertEqual(result["headline"]["rows_clean"], 3)  # a, b reference and both routes of d
        self.assertEqual(stats["array_get"]["rows_blocked"], 3)
        self.assertEqual(stats["array_get"]["invocations"], 6)
        # Only a/reference has array_get alone. a/native also needs array_len,
        # b/native also needs the range check.
        self.assertEqual(stats["array_get"]["rows_finished_if_proved"], 1)
        self.assertEqual(stats["array_len"]["rows_finished_if_proved"], 0)
        self.assertEqual(stats["scope:range_check"]["rows_finished_if_proved"], 0)
        # A per-program gap blocks both routes.
        self.assertEqual((stats["typing"]["rows_blocked"], stats["typing"]["rows_finished_if_proved"]), (2, 2))
        rows = {r["row"]: r["blockers"] for r in result["rows"]}
        self.assertEqual(rows[f"{V}/a/native"], ["array_get", "array_len"])

    def test_global_and_replay_attachment(self):
        bridge = Gap("bridge", None, None, None, (("bridge:x", 0),), "x: missing bridge")
        replay = Gap("replay", V, "corpus/a", None, (("replay:native_partial", 0),),
                     f"{V}/corpus/a: unresolved native_partial")
        stray = Gap("replay", V, "corpus/zz", None, (("replay:native_partial", 0),),
                    f"{V}/corpus/zz: unresolved native_partial")
        result = frontier.analyse(universe("a"), [bridge, replay, stray])
        stats = {b["blocker"]: b for b in result["blockers"]}
        self.assertTrue(stats["bridge:x"]["global_only"])
        self.assertEqual(stats["bridge:x"]["rows_blocked"], 0)
        self.assertEqual(stats["replay:native_partial"]["rows_blocked"], 2)
        self.assertEqual(stats["replay:native_partial"]["lines"], 2)
        self.assertFalse(stats["replay:native_partial"]["global_only"])

    def test_greedy_follows_earlier_picks_and_breaks_ties(self):
        gaps = [
            # p and q each finish one row alone; q blocks more rows, so q first.
            op("a", "reference", p=1), op("b", "reference", q=1), op("b", "native", q=1, r=1),
            # s and t tie on finished and rows blocked; t has more invocations.
            op("c", "reference", s=1), op("d", "reference", t=5),
            # u and w tie on everything; the name decides.
            op("e", "reference", w=1), op("f", "reference", u=1),
            # r finishes b/native only after q is picked, then ties on everything but the name.
        ]
        result = frontier.analyse(universe("a", "b", "c", "d", "e", "f"), gaps)
        order = [(g["blocker"], g["rows_finished"], g["rows_clean"]) for g in result["greedy"]]
        # Five of twelve rows start clean. After q, r ties p, s, t, u and w.
        self.assertEqual(order, [("q", 1, 6), ("t", 1, 7), ("p", 1, 8), ("r", 1, 9), ("s", 1, 10),
                                 ("u", 1, 11), ("w", 1, 12)])
        # Before any pick r finishes nothing: it shares b/native with q.
        stats = {b["blocker"]: b for b in result["blockers"]}
        self.assertEqual(stats["r"]["rows_finished_if_proved"], 0)

    def test_greedy_prefers_joint_finish_over_static_score(self):
        # x alone finishes one row; y blocks three rows that all also need z.
        gaps = [op("a", "reference", x=1)] + [op(n, "reference", y=1, z=1) for n in ("b", "c", "d")]
        order = frontier.analyse(universe("a", "b", "c", "d"), gaps)["greedy"]
        self.assertEqual([g["blocker"] for g in order], ["x", "y", "z"])
        self.assertEqual([g["rows_finished"] for g in order], [1, 0, 3])
        self.assertEqual([g["rows_clean"] for g in order], [5, 5, 8])

    def test_coverage_headline(self):
        tally = [(V, "a", "reference", 10, 2), (V, "a", "native", 30, 0)]
        head = frontier.analyse(universe("a"), [], tally)["headline"]
        self.assertEqual((head["invocation_sites"], head["invocations_uncovered"], head["operation_coverage"]),
                         (40, 2, 0.95))


class Agreement(unittest.TestCase):
    """Every structured gap the gate builds must classify to its own kind."""

    def setUp(self):
        self.fixture = release.Qualification("test_a_raw_producer_alone_cannot_qualify")
        self.fixture.setUp()

    def items(self, report, tally=None):
        program = self.fixture.program
        digest = release.sha256(program).hexdigest()
        with release.patch.object(release.gate.auto, "digest",
                                  side_effect=lambda f: digest if f.name == "program.sierra.json" else "f" * 64), \
             release.patch.object(Path, "read_bytes", return_value=program):
            return frontier.gate.gap_items(report, self.fixture.catalog, self.fixture.math, self.fixture.rules,
                                           tally=tally)

    def test_every_kind_round_trips_through_the_printed_text(self):
        report = deepcopy(self.fixture.report)
        row = report["profiles"][V]["cases"][0]
        row["status"] = "conditional"
        row["semantics"]["native"] = {"refusal": "x"}
        row["source_proof"] = None
        ops = row["operations"]["native"]
        ops["rows"][3] = [7, "bool_xor_impl", None]
        ops["every_invocation"] = False
        ops["obligations"] = [[1, "allocation"], [2, "range_check"]]
        ops["backend"]["proof_scopes"] = {"allocation": 1, "range_check": 1}
        self.fixture.math["disjoint_groups"]["bridge_and_local_witness"].remove("op_1")
        broken = report["profiles"]["2.19.6"]["cases"][0]
        broken["source_proof"] = None
        del broken["native_sierra"]
        items = self.items(report)
        site = [1, "u128_to_u32_guarantees", "hc-math/word-witness/v1"]
        items += frontier.gate.word_gap_items(V, "blake_guarantees", "native", {"rows": [None, site]}, False)
        kinds = {frontier.norm(frontier.label(g)) for g in items}
        self.assertEqual(kinds, {"typing", "semantic", "paired", "operations", "word", "premise:allocation",
                                 "premise:range_check", "invalid", "bridge"})
        for gap in items:
            self.assertEqual(frontier.classify(gap.text), frontier.norm(frontier.label(gap)), gap.text)
        check = frontier.self_check(items, [g.text for g in items])
        self.assertTrue(check["ok"])
        # A missing, extra or relabelled line fails the comparison.
        self.assertFalse(frontier.self_check(items[1:], [g.text for g in items])["ok"])
        self.assertFalse(frontier.self_check(items, [g.text for g in items] + ["x: missing bridge"])["ok"])
        relabelled = [g._replace(kind="typing") if g.kind == "semantic" else g for g in items]
        self.assertFalse(frontier.self_check(relabelled, [g.text for g in items])["ok"])
        # The operation line names each uncovered generic ID with its invocations.
        operation = next(g for g in items if g.kind == "operations" and g.route == "native")
        self.assertIn(("bool_xor_impl", 1), operation.blockers)

    def test_text_matches_the_gate_and_coverage_is_tallied(self):
        report = deepcopy(self.fixture.report)
        tally = []
        items = self.items(report, tally)
        self.assertEqual(items, [])
        # Paired programs: the two direct calls count as covered.
        self.assertEqual([t[3:] for t in tally], [(27, 0)] * 4)
        report["checker_sha256"] = "f" * 64
        self.fixture.report = report
        self.assertEqual(self.fixture.gaps(), [g.text for g in items])

    def test_run_reads_a_v2_report_end_to_end(self):
        report = deepcopy(self.fixture.report)
        row = report["profiles"][V]["cases"][0]
        row["source_proof"] = None
        program = self.fixture.program
        digest = release.sha256(program).hexdigest()
        read = Path.read_bytes
        with tempfile.TemporaryDirectory() as work:
            path = Path(work) / "metered-coverage.json"
            path.write_text(json.dumps(report))
            args = argparse.Namespace(coverage=path, current_corpus=None, legacy_corpus=None, rules="report",
                                      no_replay=True, work=None, checker=None)
            with release.patch.object(release.gate.auto, "pinned", return_value=["boolean_ops"]), \
                 release.patch.object(release.gate.auto, "digest", side_effect=lambda f:
                                      digest if f.name == "program.sierra.json" else "f" * 64), \
                 release.patch.object(Path, "read_bytes", autospec=True, side_effect=lambda f:
                                      program if f.name == "program.sierra.json" else read(f)):
                result = frontier.run(args)
        self.assertTrue(result["self_check"]["ok"])
        head = result["headline"]
        # Unpaired, the two direct calls in each 2.22.0 route are uncovered.
        self.assertEqual(head["kinds"], {"bridge": 121, "operations": 2, "paired": 1})
        self.assertEqual((head["invocation_sites"], head["invocations_uncovered"]), (108, 4))
        self.assertEqual((head["rows_total"], head["rows_clean"]), (4, 2))
        self.assertEqual(result["source"]["unevaluated"], ["replay"])
        stats = {b["blocker"]: b for b in result["blockers"]}
        self.assertEqual((stats["function_call"]["rows_blocked"], stats["function_call"]["invocations"]), (2, 4))
        # Both 2.22.0 rows need both blockers. The tie goes to invocations.
        self.assertEqual([(g["blocker"], g["rows_finished"], g["rows_clean"]) for g in result["greedy"][:2]],
                         [("function_call", 0, 2), ("paired source proof", 2, 4)])
        self.assertIn("Self-check: PASS", frontier.human(result))

    def test_unclassified_line_is_rejected(self):
        with self.assertRaisesRegex(ValueError, "unclassified"):
            frontier.classify("2.22.0/a: something new")

    def test_report_rules_require_one_rule_per_name(self):
        report = deepcopy(self.fixture.report)
        self.assertEqual(frontier.report_rules(report), {"bool_xor_impl": "hc-math/bool/v1"})
        report["profiles"][V]["cases"][0]["operations"]["native"]["rows"][0][2] = "hc-math/other/v1"
        with self.assertRaisesRegex(ValueError, "more than one rule"):
            frontier.report_rules(report)


if __name__ == "__main__":
    unittest.main()
