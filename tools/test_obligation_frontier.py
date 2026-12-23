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
STRONG = {"exactness": "deterministic"}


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


def paired(name):
    return Gap("paired", V, name, None, (("paired source proof", 0),),
               f"{V}/{name}: missing paired source proof (no registered source proof)")


def proof(name):
    return frontier.instance("paired source proof", V, name)


def stats_of(result):
    return {b["blocker"]: b for b in result["blockers"]}


class Incidence(unittest.TestCase):
    def test_only_blocker_counts_rows_with_nothing_else(self):
        gaps = [op("a", "reference", array_get=3), op("a", "native", array_get=2, array_len=1),
                scope("b", "native", "range_check", 4), op("b", "native", array_get=1), typing("c")]
        result = frontier.analyse(universe("a", "b", "c", "d"), gaps)
        stats = stats_of(result)
        self.assertEqual(result["headline"]["rows_clean"], 3)  # a, b reference and both routes of d
        self.assertEqual(stats["op:array_get"]["rows_blocked"], 3)
        self.assertEqual(stats["op:array_get"]["instances"], 2)
        self.assertEqual(stats["op:array_get"]["invocations"], 6)
        # Only a/reference has array_get alone. a/native also needs array_len,
        # b/native also needs the range check.
        self.assertEqual(stats["op:array_get"]["rows_finished_if_proved"], 1)
        self.assertEqual(stats["op:array_len"]["rows_finished_if_proved"], 0)
        self.assertEqual(stats["scope:range_check"]["rows_finished_if_proved"], 0)
        # A per-program gap is its own blocker and blocks both routes.
        typed = stats[f"typing @ {V}/c"]
        self.assertEqual((typed["rows_blocked"], typed["instances"], typed["rows_finished_if_proved"]), (2, 1, 2))
        rows = {r["row"]: r["blockers"] for r in result["rows"]}
        self.assertEqual(rows[f"{V}/a/native"], ["op:array_get", "op:array_len"])

    def test_per_program_gaps_are_separate_blockers(self):
        result = frontier.analyse(universe("a", "b"), [typing("a"), typing("b"), paired("a")])
        self.assertEqual(result["headline"]["blockers_by_kind"], {"paired": 1, "typing": 2})
        self.assertEqual([g["blocker"] for g in result["greedy"]], [f"typing @ {V}/b", proof("a"),
                                                                     f"typing @ {V}/a"])

    def test_global_and_replay_attachment(self):
        bridge = Gap("bridge", None, None, None, (("bridge:x", 0),), "x: missing bridge")

        def replay(name, key):
            return Gap("replay", V, name, None, (("replay:" + key, 0),), f"{V}/{name}: unresolved {key}")

        # The names readiness.reconcile actually produces.
        gaps = [bridge, replay("metered/corpus/a", "native_partial"), replay("unmetered/corpus/a", "native_partial"),
                replay("corpus/a", "pinned_partial"), replay("upstream/a", "optimized_partial"),
                replay("corpus/a", "spend_or_probe"), replay("o1/fib", "transition_outcome"),
                replay("metered/o1/fib", "native_partial"), replay("native/fib", "optimized_partial"),
                Gap("replay", V, "a", None, (("replay:complete native replay", 0),),
                    f"{V}/a: missing complete native replay")]
        stray = replay("metered/corpus/zz", "native_partial")
        result = frontier.analyse(universe("a"), gaps + [stray])
        stats = stats_of(result)
        self.assertTrue(stats["bridge:x"]["global_only"])
        self.assertEqual(stats["bridge:x"]["rows_blocked"], 0)
        blocked = {b["blocker"]: b["rows_blocked"] for b in result["blockers"]}
        self.assertEqual(blocked[f"replay:native_partial (metered) @ {V}/a/native"], 1)
        self.assertEqual(blocked[f"replay:native_partial (unmetered) @ {V}/a/native"], 1)
        self.assertEqual(blocked[f"replay:pinned_partial @ {V}/a/reference"], 1)
        self.assertEqual(blocked[f"replay:optimized_partial @ {V}/a/reference"], 1)
        self.assertEqual(blocked[f"replay:spend_or_probe @ {V}/a"], 2)
        self.assertEqual(blocked[f"replay:complete native replay @ {V}/a/native"], 1)
        # o1 loop workloads are not report rows: global, not attachment failures.
        for name in (f"replay:transition_outcome @ {V}/o1/fib", f"replay:native_partial (metered) @ {V}/o1/fib",
                     f"replay:optimized_partial @ {V}/o1/fib/native"):
            self.assertTrue(stats[name]["global_only"], name)
        rows = {r["row"]: r["blockers"] for r in result["rows"]}
        self.assertEqual(len(rows[f"{V}/a/native"]), 4)
        self.assertEqual(len(rows[f"{V}/a/reference"]), 3)
        # A corpus program outside the report is reported and fails the self-check.
        self.assertEqual(result["unmatched"], [stray.text])
        check = frontier.self_check(gaps + [stray], {}, unmatched=result["unmatched"])
        self.assertFalse(check["ok"])
        self.assertTrue(frontier.self_check(gaps, {}, unmatched=frontier.analyse(universe("a"), gaps)["unmatched"])
                        ["ok"])
        self.assertIn("WARNING", frontier.human(dict(result, source=dict(
            report="r", format=frontier.V2, report_sha256="0" * 64, checker_sha256=None, unevaluated=[],
            notes=[]), self_check=check, headline=dict(result["headline"], diagnostic_lines=3, kinds={},
                                                         categories={}))))

    def test_shared_blocker_tables_list_only_ids_and_scopes(self):
        gaps = [op("a", "reference", array_get=3), scope("a", "native", "range_check", 4), typing("b")]
        result = frontier.analyse(universe("a", "b"), gaps)
        check = frontier.self_check(gaps, {})
        text = frontier.human(dict(result, self_check=check, source=dict(
            report="r", format=frontier.V2, report_sha256="0" * 64, checker_sha256=None, unevaluated=[],
            notes=[]), headline=dict(result["headline"], diagnostic_lines=3, kinds={}, categories={})))
        shared = text.split("## Shared blockers")[1].split("## Blockers")[0]
        self.assertIn("### Premise scopes (1)", shared)
        self.assertIn("| scope:range_check | 1 | 1 | 0 | 1 |", shared)
        self.assertIn("### Operation IDs (1)", shared)
        self.assertIn("| op:array_get | 1 | 1 | 3 | 1 |", shared)
        self.assertNotIn("typing @", shared)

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
        self.assertEqual(order, [("op:q", 1, 6), ("op:t", 1, 7), ("op:p", 1, 8), ("op:r", 1, 9),
                                 ("op:s", 1, 10), ("op:u", 1, 11), ("op:w", 1, 12)])
        # Before any pick r finishes nothing: it shares b/native with q.
        self.assertEqual(stats_of(result)["op:r"]["rows_finished_if_proved"], 0)

    def test_greedy_prefers_joint_finish_over_static_score(self):
        # x alone finishes one row; y blocks three rows that all also need z.
        gaps = [op("a", "reference", x=1)] + [op(n, "reference", y=1, z=1) for n in ("b", "c", "d")]
        order = frontier.analyse(universe("a", "b", "c", "d"), gaps)["greedy"]
        self.assertEqual([g["blocker"] for g in order], ["op:x", "op:y", "op:z"])
        self.assertEqual([g["rows_finished"] for g in order], [1, 0, 3])
        self.assertEqual([g["rows_clean"] for g in order], [5, 5, 8])

    def test_ties_use_residual_rows_not_static_ones(self):
        # The paired proof of a clears range_check from both of a's rows.
        # Statically range_check then blocks three rows and g two, but only
        # c/reference still needs range_check, so g wins the zero-finish tie.
        gaps = [paired("a"), scope("a", "reference", "range_check", 1), scope("a", "native", "range_check", 1),
                scope("c", "reference", "range_check", 1), op("c", "reference", h1=1, h2=1),
                op("d", "reference", g=5, h1=1, h3=1), op("e", "reference", g=5, h2=1, h3=1)]
        relief = {(V, "a", r): {"scope:range_check"} for r in frontier.ROUTES}
        result = frontier.analyse(universe("a", "c", "d", "e"), gaps, relief=relief)
        self.assertEqual(stats_of(result)["scope:range_check"]["rows_blocked"], 3)
        greedy = result["greedy"]
        self.assertEqual([(g["blocker"], g["rows_finished"], g["rows_still_blocked"]) for g in greedy[:2]],
                         [(proof("a"), 2, 2), ("op:g", 0, 2)])

    def test_coverage_headline(self):
        tally = [(V, "a", "reference", 10, 2), (V, "a", "native", 30, 0)]
        head = frontier.analyse(universe("a"), [], tally)["headline"]
        self.assertEqual((head["invocation_sites"], head["invocations_uncovered"], head["operation_coverage"]),
                         (40, 2, 0.95))


class Coupling(unittest.TestCase):
    """A paired source proof also clears what the gate drops once it holds."""

    def test_gate_relief_names_the_coupled_blockers(self):
        site = [10, "u128_to_u32_guarantees", "hc-math/word-witness/v1"]
        report = {"rows": [None] * 10 + [site] + [None] * 4,
                  "obligations": deepcopy(frontier.auto.SOURCE_OBLIGATIONS["bounded_guarantees"]["native"])}
        relieved = frontier.gate.paired_relief(V, "bounded_guarantees", "native", report)
        self.assertEqual(relieved, {"function_call", "word settlement", "scope:deferred", "scope:range_check"})
        # Without a registered policy the scopes stay, as in the gate.
        self.assertEqual(frontier.gate.paired_relief(V, "unknown", "native", report), {"function_call"})
        # Array ownership is never discharged by pairing.
        report["rows"][0] = [0, "array_new", "hc-math/array/v1"]
        self.assertNotIn("scope:array ownership",
                         frontier.gate.paired_relief(V, "bounded_guarantees", "native", report))
        # function_call is part of the paired proof itself, never its own blocker.
        self.assertEqual(frontier.relief_ids(V, "p", "native", {"function_call", "scope:x", "word settlement"}),
                         {"scope:x", f"word settlement @ {V}/p/native"})

    def test_paired_proof_gets_credit_for_what_it_clears(self):
        gaps = [paired("a"), op("a", "reference", function_call=2), op("a", "native", function_call=2),
                scope("a", "native", "range_check", 1),
                paired("b"), op("b", "reference", function_call=1, array_get=1)]
        relief = {(V, "a", "reference"): {"scope:range_check"}, (V, "a", "native"): {"scope:range_check"},
                  (V, "b", "reference"): set(), (V, "b", "native"): set()}
        result = frontier.analyse(universe("a", "b"), gaps, relief=relief)
        stats = stats_of(result)
        # The direct calls are the paired proof's own invocations.
        self.assertNotIn("op:function_call", stats)
        self.assertEqual((stats[proof("a")]["invocations"], stats[proof("a")]["lines"]), (4, 1))
        # Uncoupled, proof(a) would leave a/native blocked by the range check.
        self.assertEqual(stats[proof("a")]["rows_finished_if_proved"], 2)
        self.assertEqual(stats[proof("a")]["also_clears"], ["scope:range_check"])
        # b/reference still needs array_get; b/native has only the paired gap.
        self.assertEqual(stats[proof("b")]["rows_finished_if_proved"], 1)
        greedy = result["greedy"]
        self.assertEqual([(g["blocker"], g["rows_clean"]) for g in greedy],
                         [(proof("a"), 2), (proof("b"), 3), ("op:array_get", 4)])
        self.assertEqual([(d["blocker"], d["after_step"]) for d in result["discharged"]],
                         [("scope:range_check", 1)])

    def test_whole_program_calls_are_never_shared_candidates(self):
        # Three unpaired programs, each with direct calls, its own operation and
        # a range check. function_call must not win the zero-finish tie and
        # strip itself from every row.
        gaps = []
        for name in ("a", "b", "c"):
            gaps += [paired(name), scope(name, "reference", "range_check", 1),
                     op(name, "reference", function_call=3, coupon_call=1, **{"own_" + name: 1})]
        result = frontier.analyse(universe("a", "b", "c"), gaps)
        stats = stats_of(result)
        self.assertNotIn("op:function_call", stats)
        self.assertNotIn("op:coupon_call", stats)
        self.assertEqual(stats[proof("a")]["invocations"], 3)
        coupon = frontier.instance("whole-program call coupon_call", V, "a", "reference")
        self.assertEqual((stats[coupon]["rows_blocked"], stats[coupon]["invocations"]), (1, 1))
        # Each paired proof finishes its native row, which has no other gap.
        self.assertEqual(stats[proof("a")]["rows_finished_if_proved"], 1)
        greedy = result["greedy"]
        self.assertEqual([(g["blocker"], g["rows_finished"]) for g in greedy[:3]],
                         [(proof("a"), 1), (proof("b"), 1), (proof("c"), 1)])
        # Then the shared range check, which blocks all three reference rows.
        self.assertEqual((greedy[3]["blocker"], greedy[3]["rows_finished"], greedy[3]["rows_still_blocked"]),
                         ("scope:range_check", 0, 3))
        self.assertFalse(any(g["blocker"] in ("op:function_call", "op:coupon_call") for g in greedy))
        self.assertEqual(greedy[-1]["rows_clean"], 6)


class SelfCheck(unittest.TestCase):
    def test_recount_detects_a_dropped_line(self):
        items = [typing("a"), typing("b"), Gap("bridge", None, None, None, (("bridge:x", 0),), "x: missing bridge")]
        expected = {"typing": (2, 2), "bridge": (1, 1)}
        self.assertTrue(frontier.self_check(items, expected)["ok"])
        dropped = frontier.self_check(items[1:], expected)
        self.assertFalse(dropped["ok"])
        self.assertFalse(dropped["gate_run"])
        self.assertEqual([c["name"] for c in dropped["checks"] if not c["ok"]], ["recount typing"])
        # A bound allows a range of lines.
        self.assertTrue(frontier.self_check(items, {"typing": (1, 3)})["ok"])

    def test_gate_lines_must_match_exactly(self):
        items = [typing("a"), scope("a", "native", "range_check", 2)]
        texts = [g.text for g in items]
        check = frontier.self_check(items, {}, list(reversed(texts)))
        self.assertTrue(check["ok"] and check["gate_run"])
        self.assertEqual(check["gate_lines"], 2)
        self.assertFalse(frontier.self_check(items[:1], {}, texts)["ok"])
        self.assertFalse(frontier.self_check(items, {}, texts + ["x: missing bridge"])["ok"])

    def test_parse_gate_output(self):
        self.assertEqual(frontier.parse_gate(1, "", "Open coverage obligations\na\nb\n"), ["a", "b"])
        self.assertEqual(frontier.parse_gate(0, "Coverage preflight passed. x\n", ""), [])
        gate = frontier.gate
        lines = ["2.22.0/a/native: unproved external_air at statements 1", "op_1: missing bridge"]
        views = ["Contract report x is for another coverage file and qualifies nothing",
                 "Trust policy off: 2 open lines, 0 range_check rows",
                 "Trust policy on (none): 2 open lines, 0 range_check rows",
                 "Weaker typing policies on (typed-family): 1 rows discharged apart",
                 *(f"View {title} (none): 2 open lines" for title in gate.VIEW_TITLES.values()),
                 *gate.scope_table(dict.fromkeys(gate.VIEW_TITLES, lines)),
                 "Caller requirement alloc.entry (not counted): 1 program routes rest on it",
                 "  2.22.0/a/native: statements 1,2",
                 "Caller requirement arena.validated (assumed by name): 0 program routes rest on it"]
        body = "Open coverage obligations\n" + "\n".join(lines) + "\n"
        self.assertEqual(frontier.parse_gate(1, "", "\n".join(views) + "\n" + body), lines)
        with self.assertRaisesRegex(ValueError, "aborted"):
            frontier.parse_gate(1, "", "\n".join([*views, "Traceback (most recent call last):"]) + "\n" + body)
        with self.assertRaisesRegex(ValueError, "aborted"):
            frontier.parse_gate(1, "", "Invalid coverage evidence (missing or stale checker or profile)\n")

    def test_recount_reads_the_report_directly(self):
        ops = {"rows": [None], "obligations": [], **frontier.returned_calls.fields([])}
        row = dict(case="boolean_ops", status="typed", signature_refusals=[], native_signature_refusals=[],
                   native_sierra="{}", semantics={"reference": STRONG, "native": {"refusal": "x"}},
                   operations={"reference": ops, "native": ops})
        other = dict(row, case="zz", status="conditional")
        coverage = {"profiles": {V: {"cases": [row, other]}}}
        catalog = {"ids": ["a", "b", "c"]}
        evidence = {"disjoint_groups": {"bridge_and_local_witness": ["a"]}}
        self.assertEqual(frontier.recount(coverage, catalog, evidence, frontier.V2),
                         {"typing": (1, 1), "bridge": (2, 2), "semantic": (2, 2), "paired": (2, 2),
                          "invalid": (0, 2), "operations": (0, 0), "word": (0, 0)})
        self.assertEqual(frontier.recount(coverage, catalog, evidence, frontier.V1)["paired+paired-v1"], (2, 2))

    def test_recount_counts_each_weak_or_refused_route_as_untyped(self):
        """The gate's typing line, read again from both routes of the report."""
        typed = dict(case="zz", status="typed", signature_refusals=[], native_signature_refusals=[],
                     semantics={"reference": STRONG, "native": STRONG})
        weak = {"exactness": "exact-up-to-allocation"}
        self.assertFalse(frontier.untyped(typed))
        # A refused semantic proof is a semantic line, not a typing line.
        self.assertFalse(frontier.untyped(dict(typed, semantics={"reference": STRONG, "native": {"refusal": "x"}})))
        for edit in (dict(status="conditional"), dict(signature_refusals=[1]), dict(native_signature_refusals=[1]),
                     dict(semantics={"reference": STRONG, "native": weak}),
                     dict(semantics={"reference": weak, "native": STRONG}),
                     dict(semantics={"reference": STRONG, "native": {}})):
            with self.subTest(edit=edit):
                self.assertTrue(frontier.untyped(dict(typed, **edit)))
        missing = {k: v for k, v in typed.items() if k != "native_signature_refusals"}
        self.assertTrue(frontier.untyped(missing))
        # A v1 row has neither the native refusals nor an exactness.
        self.assertFalse(frontier.untyped_v1(missing))
        for routes in ("native", "reference", "reference,native"):
            line = f"{V}/zz: incomplete typing (only exact-up-to-allocation on {routes})"
            self.assertEqual(frontier.classify(line), "typing")
        with self.assertRaisesRegex(ValueError, "unclassified"):
            frontier.classify(f"{V}/zz: incomplete typing (only partial on native)")

    def test_recount_sees_dropped_operation_premise_and_word_lines(self):
        site = [1, "u128_to_u32_guarantees", "hc-math/word-witness/v1"]
        ops = {"rows": [None, site, [2, "array_get", None], [3, "array_new", "r"]],
               "obligations": [[2, "range_check"]], **frontier.returned_calls.fields([])}
        row = dict(case="zz", status="typed", signature_refusals=[], native_signature_refusals=[],
                   native_sierra="{}", semantics={"reference": STRONG, "native": STRONG}, operations={"reference": ops, "native": ops})
        coverage = {"profiles": {V: {"cases": [row]}}}
        catalog, evidence = {"ids": []}, {"disjoint_groups": {"bridge_and_local_witness": []}}
        items = [paired("zz")]
        for route in frontier.ROUTES:
            items += [op("zz", route, array_get=1),
                      Gap("word", V, "zz", route, (("word settlement", 0),),
                          f"{V}/zz/{route}: unresolved word settlement at statement 1"),
                      scope("zz", route, "range_check", 2), scope("zz", route, "array ownership", 3)]
        expected = frontier.recount(coverage, catalog, evidence, frontier.V2, items)
        self.assertEqual({k: expected[k] for k in ("operations", "word", "premise:range_check",
                                                   "premise:array ownership")},
                         {"operations": (2, 2), "word": (2, 2), "premise:range_check": (2, 2),
                          "premise:array ownership": (2, 2)})
        self.assertTrue(frontier.self_check(items, expected)["ok"])
        for i in range(1, len(items)):
            dropped = items[:i] + items[i + 1:]
            self.assertFalse(frontier.self_check(dropped, expected)["ok"], items[i].text)
        # An unexpected premise kind is a mismatch as well.
        extra = items + [scope("zz", "native", "allocation", 1)]
        self.assertFalse(frontier.self_check(extra, expected)["ok"])

    def test_recount_applies_the_discharges_the_gate_applies(self):
        gate = frontier.gate
        auto = gate.auto
        uses = [[1, "deferred"], [2, "external_debug"], [3, "external_debug"], [4, "gas_metadata"],
                [6, "gas_metadata"], [7, "range_check"]]
        composed = dict(status="discharged", theorem=auto.GAS_COMPOSITION_THEOREM, lf_cost="ok",
                        lf_cost_theorem=auto.GAS_TARIFF_THEOREM, precondition=auto.GAS_PRECONDITION,
                        sites=[[4, "gas_metadata"], [6, "gas_metadata"]])
        full = [[1, "deferred", "proved.a"], [2, "external_debug", "proved.b"], [3, "external_debug", "proved.b"]]
        everything = {"deferred", "external_debug", "gas_metadata", "range_check"}

        def counts(**change):
            ops = dict(dict(rows=[None] * 8, **frontier.returned_calls.fields([]), obligations=uses, discharges=full, gas_composition=composed,
                            contract_discharges=[[7, "range_check", ["air.range_check"]]]), **change)
            row = dict(case="zz", status="typed", signature_refusals=[], native_signature_refusals=[],
                       native_sierra="{}", semantics={"reference": STRONG, "native": STRONG}, operations={"reference": ops, "native": ops})
            gate.reset_ledger()
            items = [paired("zz")]
            for route in frontier.ROUTES:
                items += gate.premise_gap_items(V, "zz", route, ops, False)
            expected = frontier.recount({"profiles": {V: {"cases": [row]}}}, {"ids": []},
                                        {"disjoint_groups": {"bridge_and_local_witness": []}}, frontier.V2, items)
            checked = frontier.self_check(items, expected)
            self.assertTrue(checked["ok"], checked)
            return items, expected, {k[len("premise:"):] for k in expected if k.startswith("premise:")}

        items, expected, left = counts()
        # The contract row is opt-in, so the default view keeps its line.
        self.assertEqual(left, {"range_check"})
        # A line that a validated discharge closed must not come back, and an open one must not vanish.
        self.assertFalse(frontier.self_check(items + [scope("zz", "native", "deferred", 1)], expected)["ok"])
        self.assertFalse(frontier.self_check(items[:-1], expected)["ok"])
        self.assertEqual(counts(discharges=[], gas_composition=dict(status="open", reason="x"))[2], everything)
        # One statement without a discharge keeps its whole line.
        self.assertEqual(counts(discharges=full[:2])[2], {"external_debug", "range_check"})
        # A composition that assumes the syscall host, or that misses a site, closes nothing here.
        for gas in (dict(composed, status=auto.GAS_CONDITIONAL_STATUS, host_assumption=auto.GAS_HOST_ASSUMPTION,
                         host_predicate=auto.GAS_HOST_PREDICATE, host_sites=[4]),
                    dict(composed, sites=composed["sites"][:1])):
            self.assertEqual(counts(gas_composition=gas)[2], {"gas_metadata", "range_check"})
        gate.reset_ledger()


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
        ops.update(frontier.returned_calls.fields([[20, 0], [24, 0]]))  # No typing policy accepts it.
        ops["obligations"] = [[1, "allocation"], [2, "range_check"]]
        # The kernel's range-segment verdict (not discharged) lists every indexed obligation.
        ops["range_segment"]["open_obligations"] = deepcopy(ops["obligations"])
        ops["backend"]["proof_scopes"] = {"allocation": 1, "range_check": 1}
        self.fixture.math["disjoint_groups"]["bridge_and_local_witness"].remove("op_1")
        # The release report holds only the 2.22.0 profile, so the invalid row is a
        # second 2.22.0 program rather than the legacy profile's copy.
        broken = deepcopy(self.fixture.report["profiles"][V]["cases"][0])
        broken["case"] = "broken_ops"
        report["profiles"][V]["cases"].append(broken)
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
        self.assertTrue(frontier.self_check(items, {})["ok"])
        # A typed row whose native route is only exact up to allocation keeps its own typing line.
        weak = deepcopy(self.fixture.report)
        cases = weak["profiles"][V]["cases"]
        cases[0]["semantics"]["native"] = self.fixture.typing("exact-family")
        lines = [g for g in self.items(weak) if g.kind == "typing"]
        self.assertEqual([g.text for g in lines],
                         [f"{V}/boolean_ops: incomplete typing (only exact-up-to-allocation on native)"])
        self.assertEqual(frontier.classify(lines[0].text), "typing")
        self.assertTrue(frontier.untyped(cases[0]))
        # A relabelled line fails the classification check.
        relabelled = [g._replace(kind="typing") if g.kind == "semantic" else g for g in items]
        self.assertFalse(frontier.self_check(relabelled, {})["ok"])
        # The operation line names each uncovered generic ID with its invocations.
        operation = next(g for g in items if g.kind == "operations" and g.route == "native")
        self.assertIn(("bool_xor_impl", 1), operation.blockers)

    def test_text_matches_the_gate_and_coverage_is_tallied(self):
        report = deepcopy(self.fixture.report)
        tally = []
        items = self.items(report, tally)
        self.assertEqual(items, [])
        # Paired programs: the two direct calls count as covered.
        self.assertEqual([t[3:] for t in tally], [(27, 0)] * 2)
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
                                      no_replay=True, work=None, checker=None, show_returned_calls=True)
            with release.patch.object(release.gate.auto, "pinned", return_value=["boolean_ops"]), \
                 release.patch.object(release.gate.auto, "digest", side_effect=lambda f:
                                      digest if f.name == "program.sierra.json" else "f" * 64), \
                 release.patch.object(Path, "read_bytes", autospec=True, side_effect=lambda f:
                                      program if f.name == "program.sierra.json" else read(f)):
                result = frontier.run(args)
        self.assertTrue(result["self_check"]["ok"])
        self.assertFalse(result["self_check"]["gate_run"])
        head = result["headline"]
        # Unpaired, the two direct calls in each 2.22.0 route are uncovered.
        self.assertEqual(head["kinds"], {"bridge": 4, "operations": 2, "paired": 1})
        self.assertEqual((head["invocation_sites"], head["invocations_uncovered"]), (54, 4))
        self.assertEqual((head["rows_total"], head["rows_clean"]), (2, 0))
        self.assertEqual(result["source"]["unevaluated"], ["replay"])
        stats = stats_of(result)
        self.assertNotIn("op:function_call", stats)
        # The direct calls are the paired proof's own sites, so it alone finishes both rows.
        pair = stats[frontier.instance("paired source proof", V, "boolean_ops")]
        self.assertEqual((pair["rows_blocked"], pair["invocations"], pair["lines"]), (2, 4, 1))
        self.assertEqual((pair["rows_finished_if_proved"], pair["also_clears"]), (2, []))
        self.assertEqual([(g["blocker"], g["rows_finished"], g["rows_clean"]) for g in result["greedy"][:1]],
                         [(pair["blocker"], 2, 2)])
        self.assertEqual(result["discharged"], [])
        self.assertIn("Self-check: PASS (release gate not run", frontier.human(result))
        # The uncounted view stays apart. The calls go, and the missing source proof still blocks both rows.
        view = result["returned_calls"]
        self.assertFalse(view["counted"])
        self.assertEqual((view["diagnostic_lines"], view["rows_clean"]), (head["diagnostic_lines"] - 2, 0))
        self.assertEqual(view["greedy"][0]["blocker"], pair["blocker"])
        self.assertIn("If the other returned direct calls counted (they do not)", frontier.human(result))

    def test_returned_calls_leave_the_other_operations(self):
        calls = frontier.returned_calls
        rows = [[1, calls.CALL, None], [2, "blake", None], [1, calls.CALL, None], None]
        report = dict(rows=rows, returned_calls=calls.field([[0, 0], [2, 0]], None, (2,)),
                      counted_calls=calls.counted_field([]))
        data = dict(profiles={V: dict(cases=[dict(case="a", operations=dict.fromkeys(frontier.ROUTES, report))])})
        gaps = [op("a", "native", blake=1, function_call=2), typing("a")]
        kept, views = frontier.returned_items(data, gaps)
        self.assertEqual(kept, [op("a", "native", blake=1, function_call=1), typing("a")])
        self.assertEqual([g.text for g in kept], views[V]["open"])
        with release.patch.object(frontier.returned_calls, "view", return_value={V: dict(views[V], open=[])}), \
                self.assertRaisesRegex(ValueError, "the frontier and the view"):
            frontier.returned_items(data, gaps)

    def test_counted_calls_are_no_blocker_and_no_part_of_the_view(self):
        """Statement 0 is proved to return, 2 is only listed, 4 has no evidence at all."""
        calls = frontier.returned_calls
        pairs = [[0, 0], [2, 0], [4, 0]]
        rows = [[1, calls.CALL, None], [2, "blake", None], [1, calls.CALL, None], None, [1, calls.CALL, None], None]
        report = dict(rows=rows, obligations=[], returned_calls=calls.field(pairs, "unique-raw", (4,)),
                      counted_calls=calls.counted_field(pairs[:1], "unique-raw"))
        calls.inspect(report, pairs)
        row = dict(case="a", status="typed", signature_refusals=[], native_signature_refusals=[], native_sierra="{}",
                   semantics={"reference": STRONG, "native": STRONG},
                   operations=dict.fromkeys(frontier.ROUTES, report))
        data = dict(profiles={V: dict(cases=[row])})
        gaps = [paired("a"), *(op("a", route, blake=1, function_call=2) for route in frontier.ROUTES)]
        evidence = {"disjoint_groups": {"bridge_and_local_witness": []}}
        expected = frontier.recount(data, {"ids": []}, evidence, frontier.V2, gaps)
        self.assertEqual(expected["operations"], (2, 2))
        kept, views = frontier.returned_items(data, gaps)
        self.assertEqual(kept[1:], [op("a", route, blake=1, function_call=1) for route in frontier.ROUTES])
        self.assertEqual(views[V]["sites"]["calls"], 2)
        # Without other open operations the program has no operation line, and keeps the paired blocker.
        done = dict(report, rows=[rows[0]], returned_calls=calls.field(pairs[:1], "unique-raw"))
        row["operations"] = dict.fromkeys(frontier.ROUTES, done)
        self.assertEqual(frontier.recount(data, {"ids": []}, evidence, frontier.V2, gaps[:1])["operations"], (0, 0))
        self.assertEqual(frontier.returned_items(data, gaps[:1])[0], gaps[:1])

    def test_unclassified_line_is_rejected(self):
        with self.assertRaisesRegex(ValueError, "unclassified"):
            frontier.classify("2.22.0/a: something new")

    def test_a_name_can_have_several_rules_as_in_the_gate(self):
        report = deepcopy(self.fixture.report)
        self.assertEqual(frontier.report_rules(report), {"bool_xor_impl": {"hc-math/bool/v1"}})
        report["profiles"][V]["cases"][0]["operations"]["native"]["rows"][0][2] = "hc-math/other/v1"
        self.assertEqual(frontier.report_rules(report), {"bool_xor_impl": {"hc-math/bool/v1", "hc-math/other/v1"}})
        # The live rules come from the function that the gate uses, additional versions included.
        lean = dict(groups=[dict(witnesses=["a"], rules="one")],
                    strength=dict(additional=[dict(names=["a"], rules="two")]))
        self.assertEqual(frontier.math.site_rules(lean), {"a": {"one", "two"}})
        source = (frontier.auto.ROOT / "tools/obligation_frontier.py").read_text()
        self.assertIn("rules = math.site_rules(inventory)", source)


if __name__ == "__main__":
    unittest.main()
