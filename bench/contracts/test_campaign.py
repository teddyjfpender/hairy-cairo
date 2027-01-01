"""Negative controls for campaigns and optional integration tests against installed tools."""

import json
import os
import shutil
import signal
import subprocess
import sys
import tempfile
import time
import unittest
from pathlib import Path
from unittest.mock import Mock, patch

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE.parents[1] / "rs/hc-cli/src/campaign"))
import campaign_cases
import campaign_proofs
from discovery import signature, words
from foundry import relocate
from history import Store, choices, digest, frontier, prioritize, public
from measure import budget_probes, compare, normalized, regression_report, storage
from proofs import TRACE, check, lean_tool
from search import Search, score, weights
from semantics import obligation, packed, quotient, solve


class Safety(unittest.TestCase):
    def test_division_preconditions(self):
        fn = {
            "file": "x",
            "line": 1,
            "function": "f",
            "params": [["x", "u256", False]],
            "returns": "u256",
            "statements": [{"tokens": "x/SCALE", "span": [0, 7]}],
        }
        for n in (0, 2**127, 2**128 + 1, 2**256):
            self.assertFalse(list(quotient(fn, {"SCALE": ("u256", n)})))
        (edit,) = quotient(fn, {"SCALE": ("u256", 3 << 128)})
        self.assertIn("high / 3", edit["parts"][0]["text"])
        edit["parts"][0]["text"] = "x.high.into()"
        with self.assertRaises(ValueError):
            obligation(edit)

    def test_profile_transfer(self):
        hint = {
            "features": "20100",
            "rule": "branch-group",
            "shape": "general",
            "version": "2.22.0",
            "result": "rejected",
        }
        other = dict(hint, features="41000")
        self.assertEqual(prioritize([hint, other], [hint], "2.22.0"), [other, hint])
        with self.assertRaises(ValueError):
            public(dict(hint, features="private_source"))

    def test_deployment_aliases(self):
        def frame(addr):
            return {
                "name": "constructor",
                "contract name": "Child",
                "depth": 1,
                "caller address": "0x33",
                "contract address": addr,
                "events": "[]",
                "calldata": f'ContractAddress({addr}), "{addr}", {addr}',
                "call result": "success",
            }

        actual = [frame("0x2")]
        relocate([frame("0x1")], actual)
        self.assertEqual(actual[0]["calldata"], 'ContractAddress(0x1), "0x2", 0x2')
        self.assertEqual(actual[0]["contract address"], "0x1")
        with self.assertRaises(ValueError):
            relocate([frame("0x1"), frame("0x3")], [frame("0x2"), frame("0x2")])

    @unittest.skipUnless(shutil.which(lean_tool()), "requires Lean 4")
    def test_state_barrier_kernel(self):
        check(
            TRACE
            + "example : compact [] [fetchRead 1, fetchRead 2, fetchRead 1] = [fetchRead 1,fetchRead 2] := by decide +kernel\n"
        )
        with self.assertRaises(ValueError):
            check(
                TRACE
                + "example : compact [] [fetchRead 1, barrier 2, fetchRead 1] = [fetchRead 1,barrier 2] := by decide +kernel\n"
            )

    @unittest.skipUnless(shutil.which(lean_tool()), "requires Lean 4")
    def test_directional_read_certificate(self):
        check(
            TRACE
            + """
example : filterReads true true [] [fetchRead 1, fetchRead 2, fetchRead 1]
    [false,false,true] = some [fetchRead 1,fetchRead 2] := by decide +kernel
example : filterReads false true [] [fetchRead 1, fetchRead 2, fetchRead 1]
    [false,false,true] = none := by decide +kernel
example : filterReads true false [] [fetchRead 1, fetchRead 1]
    [false,true] = none := by decide +kernel
example : filterReads true true [] [fetchRead 1, barrier 2, fetchRead 1]
    [false,false,true] = none := by decide +kernel
example : filterReads true true [] [fetchRead 1] [false] ≠
    some [fetchRead 1, fetchRead 1] := by decide +kernel
example : filterReads true true [] [barrier 0] [true] = none := by decide +kernel
example : filterReads true true [] [fetchRead 1] [] = none := by decide +kernel
"""
        )

    def test_budget_probe_isolation(self):
        runner = Mock()
        row = {
            "name": "x",
            "entry_cost": 100,
            "gas": 90,
            "status": "success",
            "values": [1],
            "context": None,
            "address": 1,
            "syscalls": {},
            "effects": [],
        }
        ref = {"calls": [row]}
        cases = [{"calls": [{"name": "x", "expect": [1]}]}]

        def probe():
            return budget_probes(runner, b"old", b"new", cases, ref, ref, False)

        panic = dict(row, status="panic")
        runner.measure.side_effect = [
            {"calls": [row, row, row]},
            {"calls": [panic, row, row]},
        ]
        result = probe()
        self.assertEqual(result["below_entry_floor"], 3)
        self.assertEqual(result["counts"], {"lost_success": 1, "matched": 1})
        self.assertFalse(result["passed"])
        calls = runner.measure.call_args.args[1][0]["calls"]
        self.assertEqual([x["gas"] for x in calls[:-1]], [100, 101])
        self.assertTrue(all(x["probe_only"] and "expect" not in x for x in calls[:-1]))
        self.assertEqual(calls[-1], {"name": "x", "expect": [1]})
        runner.measure.side_effect = [
            {"calls": [row, row, row]},
            {"calls": [row, row, panic]},
        ]
        with self.assertRaisesRegex(ValueError, "probe interference"):
            probe()

    def test_duplicate_inputs(self):
        def sig(value):
            return signature(
                {
                    "calls": [
                        {"name": "sum", "calldata": [value], "expect": [str(value)]}
                    ]
                }
            )

        self.assertEqual(sig("0x5"), sig(5))
        self.assertNotEqual(sig(6), sig(5))

    def test_display_decoder(self):
        self.assertEqual(words("array![1_u8, 0x2].span()"), [2, "1", "2"])
        self.assertEqual(words(f"{2**128 + 3}_u256"), ["3", "1"])
        self.assertEqual(words('"hi"'), [0, "26729", 2])
        for text in ("256_u8", "array![..., 5]", "Some(0)"):
            with self.assertRaises(ValueError):
                words(text)

    def test_trace_data(self):
        effect = ["Keccak", "400000", ["1", "2"], "210000", "0", "3", "4"]
        self.assertEqual(
            normalized({"effects": [effect]})[0],
            ["Keccak", 190000, ["1", "2"], "0", "3", "4"],
        )
        with self.assertRaises(ValueError):
            normalized({"effects": [["Other"]]})

    def test_adjacent_read_is_opt_in(self):
        a = ["StorageRead", 5000, "0", "7", "0", "10"]
        w = ["StorageWrite", 5000, "0", "7", "8", "0"]

        def obs(seq, status="success"):
            return {
                "interface": "same",
                "calls": [
                    {
                        "name": "x",
                        "address": 1,
                        "context": {},
                        "status": status,
                        "values": [20],
                        "gas": 123,
                        "effects": seq,
                        "syscalls": {
                            "StorageRead": sum(x[0] == "StorageRead" for x in seq)
                        },
                    }
                ],
            }

        with self.assertRaises(ValueError):
            compare(obs([a, a]), obs([a]))
        compare(obs([a, a]), obs([a]), True)
        self.assertEqual(storage(obs([a, w, a, a])["calls"])["repeated"], 1)
        for extra in (w, ["GetExecutionInfo", 0], ["LibraryCall", 0], ["EmitEvent", 1]):
            with self.assertRaises(ValueError):
                compare(obs([a, extra, a]), obs([a, extra]), True)
        for bad in ([*a[:3], "9", *a[4:]], [*a[:4], "1", []], [*a[:-1], "11"]):
            with self.assertRaises(ValueError):
                compare(obs([a, bad]), obs([a]), True)
        with self.assertRaises(ValueError):
            compare(obs([a, a], "panic"), obs([a], "panic"), True)

        cases = [{"calls": [{}]}]
        b = [*a[:3], "9", *a[4:]]
        old, new = obs([a, b, a]), obs([a, b])
        self.assertFalse(regression_report(old, new, cases)["passed"])
        self.assertTrue(regression_report(old, new, cases, True)["passed"])
        self.assertFalse(
            regression_report(obs([a, a], "panic"), obs([a], "panic"), cases, True)[
                "passed"
            ]
        )
        self.assertFalse(
            regression_report(old, dict(old, interface="different"), cases)["passed"]
        )
        with self.assertRaises(ValueError):
            regression_report(old, new, cases * 2)

    def test_comparison_series(self):
        from measure import comparison_series

        def step(a, b, before, after):
            call = dict(name="x", address=1, context={}, status="success",
                        values=[1], effects=[], syscalls={})
            report = regression_report(
                dict(interface="a", calls=[dict(call, gas=before)]),
                dict(interface="a", calls=[dict(call, gas=after)]),
                [{"calls": [{}]}],
            )
            report.update(incumbent={"sha256": a}, candidate={"sha256": b})
            return report

        first = step("a", "b", 100, 110)
        second = step("b", "c", 110, 90)
        points = comparison_series([first, second])["points"]
        self.assertEqual([p["gas"] for p in points], [100, 110, 90])
        self.assertFalse(points[1]["step_passed"])
        self.assertIsNone(points[1]["boundary_passed"])
        self.assertEqual(points[-1]["delta_from_start"], -10)
        for bad in [
            step("a", "c", 110, 90), step("b", "c", 111, 90),
            dict(second, inputs=["different"]), dict(second, samples=[]),
            dict(second, policy="read-window"), dict(second, interface_match=False),
            dict(second, samples=[dict(second["samples"][0], delta=0)]),
            dict(second, samples=[dict(second["samples"][0], call=1)]),
        ]:
            with self.assertRaises(ValueError):
                comparison_series([first, bad])

    def test_regression_report_checks_every_call(self):
        call = {
            "name": "x",
            "address": 1,
            "context": {},
            "status": "success",
            "values": [1],
            "gas": 100,
            "effects": [],
            "syscalls": {},
        }
        base = {"interface": "same", "calls": [call, call]}
        candidate = dict(
            base, calls=[dict(call, gas=101), dict(call, gas=50, values=[2])]
        )
        report = regression_report(base, candidate, [{"calls": [{}]}] * 2)
        self.assertEqual(report["totals"]["after"], 151)
        self.assertFalse(report["passed"])
        self.assertFalse(report["non_regressing"])
        self.assertFalse(report["effects_and_results_match"])
        self.assertEqual(report["gas_regressions"][0]["delta"], 1)
        self.assertEqual(report["behavior_failures"][0]["scenario"], 1)
        samples = report["samples"]
        self.assertEqual([s["delta"] for s in samples], [1, -50])
        self.assertEqual([s["call_match"] for s in samples], [True, False])
        self.assertEqual([(s["scenario"], s["call"]) for s in samples], [(0, 0), (1, 0)])
        tied = regression_report(base, base, [{"calls": [{}, {}]}])
        self.assertEqual([s["call"] for s in tied["samples"]], [0, 1])
        self.assertTrue(all(s["call_match"] and s["delta"] == 0 for s in tied["samples"]))

    def test_heldout_sierra_step_is_strict(self):
        read = ["StorageRead", 5000, "0", "7", "0", "10"]

        def sample(n, gas):
            return {
                "interface": "same",
                "calls": [
                    {
                        "name": "x",
                        "address": 1,
                        "context": {},
                        "status": "success",
                        "values": [10],
                        "gas": gas,
                        "effects": [read] * n,
                        "syscalls": {"StorageRead": n},
                    }
                ],
            }

        with tempfile.TemporaryDirectory() as tmp:
            search = Search.__new__(Search)
            search.out = Path(tmp)
            search.check = [{"calls": [{}]}]
            search.reference = sample(2, 100)
            search.runner = Mock()
            row = {
                "sha": digest(b"final"),
                "verified_from": digest(b"source"),
                "read_policy": "read-window",
            }
            (search.out / "objects").mkdir()
            for raw in [b"source", b"final"]:
                search.path(digest(raw)).write_bytes(raw)
            final = sample(1, 90)
            search.runner.measure.side_effect = [final, sample(1, 95)]
            self.assertEqual(search.validate(row), final)
            for source, error in [
                (sample(2, 95), "ordered effects"),
                (sample(1, 85), "regressed"),
            ]:
                search.runner.measure.side_effect = [final, source]
                with self.assertRaisesRegex(ValueError, error):
                    search.validate(row)
            search.path(row["verified_from"]).write_bytes(b"changed")
            search.runner.measure.side_effect = [final]
            with self.assertRaisesRegex(ValueError, "stale validation"):
                search.validate(row)

    def test_objectives(self):
        def row(name, g, w):
            return {
                "weighted": g,
                "worst": g,
                "words": w,
                "felts": w,
                "bytes": w,
                "edits": [],
                "sha": name,
            }

        pts = [row("a", 10, 40), row("b", 20, 20), row("c", 40, 10), row("d", 25, 25)]
        self.assertEqual(
            choices(frontier(pts[::-1])),
            {"fastest": "a", "compact": "c", "balanced": "b"},
        )
        self.assertEqual(len(frontier(pts)), 3)
        data = {
            "words": 10,
            "bytes": 20,
            "felts": 30,
            "calls": [
                {"name": "make", "gas": 7, "status": "success"},
                {"name": "claim", "gas": 19, "status": "panic"},
            ],
        }
        x = score(data, weights(["make=3"]))
        self.assertEqual((x["total"], x["weighted"], x["worst"]), (26, 21, 19))
        for args in (["bad=0"], ["missing=1"], ["a=1", "a=2"]):
            with self.assertRaises(ValueError):
                score(data, weights(args))

    def test_bounded_cache(self):
        with tempfile.TemporaryDirectory() as d:
            store = Store(Path(d), limit=0)
            store.put("execution", "a", {"ok": True})
            self.assertIsNone(store.get("execution", "a"))
            store.learn(
                {
                    "shape": "general",
                    "rule": "inline",
                    "version": "test",
                    "result": "lost",
                }
            )
            self.assertEqual(len(store.share()), 1)
            store.db.close()
            with self.assertRaises(ValueError):
                Store(Path(d), limit=-1)

    def test_cache_integrity_and_privacy(self):
        with tempfile.TemporaryDirectory() as d:
            a = Store(Path(d))
            b = Store(Path(d))
            a.put("build", ["compiler", "class"], {"sha": "a"})
            self.assertIsNone(b.get("build", ["different", "class"]))
            self.assertEqual(b.get("build", ["compiler", "class"]), {"sha": "a"})
            with b.db:
                b.db.execute("update records set content=x'0000'")
            self.assertIsNone(a.get("build", ["compiler", "class"]))
            hint = {
                "rule": "sum",
                "shape": "packed:43:5",
                "version": "2.22.0",
                "result": "won",
                "recipe": "PRIVATE",
            }
            a.learn(hint)
            self.assertNotIn("PRIVATE", json.dumps(b.share()))
            plan = [{"rule": "other", "shape": "packed:43:5"}, public(hint)]
            self.assertEqual(prioritize(plan, b.hints(), "2.22.0"), plan[::-1])
            self.assertEqual(prioritize(plan, b.hints(), "2.21.0"), plan)
            self.assertEqual(
                prioritize(plan, [dict(hint, shape="packed:62:4")], "2.22.0"), plan
            )
            self.assertEqual(
                prioritize(
                    plan,
                    [hint, dict(hint, result="lost"), dict(hint, result="rejected")],
                    "2.22.0",
                ),
                plan,
            )
            self.assertEqual(
                prioritize(
                    plan, [hint, dict(hint, rule="other", result="smaller")], "2.22.0"
                ),
                plan[::-1],
            )
            a.clean(0)
            self.assertEqual(list(b.stats()), ["hint"])
            b.clear_hints()
            self.assertFalse(a.stats())
            shared = [public(hint), public(hint), dict(public(hint), result="lost")]
            a.import_hints(shared)
            b.import_hints(shared)
            self.assertCountEqual(a.share(), shared)
            a.db.close()
            b.db.close()

    @unittest.skipUnless(shutil.which("z3"), "requires Z3")
    def test_solver_rejects_mutated_crossing(self):
        f = {
            "file": "x",
            "line": 0,
            "function": "sum",
            "statements": [{}, {}, {"span": [0, 1]}],
        }
        domain = {
            "op": "packed",
            "width": 43,
            "count": 5,
            "word": "v",
            "lo": "i",
            "hi": "j",
            "divisor": "R",
            "mask": "M",
            "mode": "&",
        }
        c = next(packed(f, domain))
        q = obligation(c)
        self.assertEqual(solve(q), "solver-unsat")
        with patch.dict(os.environ, HC_Z3="missing-solver-12345"):
            self.assertEqual(solve(q), "unavailable")
        with patch(
            "semantics.subprocess.run", side_effect=subprocess.TimeoutExpired("z3", 1)
        ):
            self.assertEqual(solve(q), "unavailable")
        edit = c["parts"][0]
        edit["text"] = edit["text"].replace("(v.high & 0x1)", "(v.high & 0x2)")
        self.assertEqual(solve(obligation(c)), "refuted")
        edit["text"] = edit["text"].replace("i <= 1", "i <= 2")
        with self.assertRaises(ValueError):
            obligation(c)


HC = os.getenv("HC", "hc")


@unittest.skipUnless(
    all(shutil.which(tool) for tool in (HC, "scarb", "hc-oracle", "o2-run", "z3")),
    "needs Cairo tools and Z3",
)
class Live(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        campaign_cases.cases(self.root)

    def hc(self, *args, ok=True):
        p = subprocess.run(
            [HC, "campaign", *args],
            cwd=self.root,
            text=True,
            capture_output=True,
            check=False,
        )
        self.assertEqual(p.returncode == 0, ok, p.stderr + p.stdout[:800])
        if ok:
            return json.loads(p.stdout)

    def search(self, name, out, *args, ok=True):
        return self.hc(
            "run",
            name,
            "--class-name",
            name + "_Test",
            "--scenario",
            name + "-train.json",
            "--check",
            name + "-check.json",
            "--cache",
            "shared",
            "--json",
            "-o",
            out,
            *args,
            ok=ok,
        )

    def test_compare_detects_missing_revert_and_persisted_write(self):
        a = self.search("reserve", "strict", "--rule", "adjacent-read")
        old = Path("strict/objects") / a["baseline"]["sha"]
        source = self.root / "reserve/src/lib.cairo"
        source.write_text(source.read_text().replace("assert(false, 'stop');", ""))
        subprocess.run(
            ["scarb", "--release", "build"],
            cwd=self.root / "reserve",
            capture_output=True,
            check=True,
        )
        new = "reserve/target/release/reserve_Test.contract_class.json"
        self.hc(
            "compare",
            old,
            new,
            "--scenario",
            "reserve-check.json",
            "--storage-model",
            "--report",
            "loss.json",
            ok=False,
        )
        loss = json.loads((self.root / "loss.json").read_text())
        self.assertTrue(loss["interface_match"])
        self.assertFalse(loss["effects_and_results_match"])
        failures = loss["behavior_failures"]
        self.assertEqual([x["entry"] for x in failures], ["reject", "read_twice"])
        self.assertIn("changed status", failures[0]["reason"])
        self.assertIn("changed values", failures[1]["reason"])

    def test_compare_incumbent(self):
        a = self.search("lanes43", "first", "--trials", "1", "--require-arithmetic")
        old = Path("first/objects") / a["baseline"]["sha"]
        new = (
            Path("first/frontier")
            / a["choices"]["fastest"]
            / "class.contract_class.json"
        )
        args = ("--scenario", "lanes43-check.json")
        win = self.hc("compare", old, new, *args)
        self.assertTrue(win["passed"])
        self.assertGreater(win["totals"]["cheaper"], 0)
        control = self.hc("compare", old, old, *args, "--gas-boundaries")
        self.assertTrue(control["passed"])
        self.assertGreater(control["boundaries"]["probes"], 0)
        self.hc(
            "compare",
            old,
            new,
            *args,
            "--gas-boundaries",
            "--report",
            "boundary.json",
            ok=False,
        )
        near = json.loads((self.root / "boundary.json").read_text())
        self.assertTrue(near["effects_and_results_match"])
        self.assertGreater(near["boundaries"]["counts"]["gained_success"], 0)
        self.assertFalse(near["passed"])
        self.hc("compare", new, old, *args, "--report", "regressed.json", ok=False)
        loss = json.loads((self.root / "regressed.json").read_text())
        self.assertTrue(loss["effects_and_results_match"])
        self.assertEqual(loss["totals"]["dearer"], win["totals"]["cheaper"])
        self.assertFalse(loss["passed"])

    def test_rebuild_resume_and_refusal(self):
        cfg = ("--trials", "1", "--require-arithmetic")
        a = self.search("lanes43", "first", *cfg)
        self.assertLess(a["frontier"][0]["total"], a["baseline"]["total"])
        recipe = Path("first/frontier") / a["choices"]["fastest"]
        self.assertEqual(
            self.hc("audit", "lanes43", recipe)["arithmetic"], ["solver-unsat"]
        )
        b = self.search(
            "lanes43", "first", "--resume", "--require-arithmetic", "--trials", "2"
        )
        uninterrupted = self.search(
            "lanes43", "cold", "--require-arithmetic", "--trials", "2"
        )
        self.assertEqual(b["resumed"], 1)
        self.assertEqual(b["choices"], uninterrupted["choices"])
        self.assertEqual(uninterrupted["builds"], 0)
        self.search(
            "lanes43",
            "first",
            "--resume",
            "--weight",
            "sum=2",
            "--require-arithmetic",
            ok=False,
        )
        (self.root / recipe / "source.patch").write_bytes(b"changed")
        self.hc("audit", "lanes43", recipe, ok=False)
        checkpoint = self.root / "first/trials/000001.json"
        checkpoint.write_text("{}")
        self.search("lanes43", "first", "--resume", "--require-arithmetic", ok=False)
        self.assertFalse((self.root / "lanes43/target").exists())

    def test_disjoint_panic_and_state(self):
        a = self.search("reserve", "strict", "--rule", "adjacent-read")
        self.assertEqual(a["trials"], 0)
        b = self.search(
            "reserve", "relaxed", "--storage-model", "--rule", "adjacent-read"
        )
        self.assertTrue(b["frontier"][0]["experimental"])
        self.assertEqual(
            b["frontier"][0]["validation"]["entries"]["reject"]["panics"], 1
        )
        self.assertEqual(b["choices"]["fastest"], b["baseline"]["sha"])
        self.assertNotEqual(b["experimental_choices"]["fastest"], b["baseline"]["sha"])
        self.assertTrue(
            any(x.get("across_write") for x in b["validation_storage"]["repeated_keys"])
        )
        self.assertEqual(b["baseline_storage"]["reads"], 2)
        self.assertEqual(b["frontier"][0]["storage"]["reads"], 1)

    def test_interrupted_live_view(self):
        args = [
            "run",
            "fold",
            "--class-name",
            "fold_test_Sum",
            "--scenario",
            "fold-train.json",
            "--check",
            "fold-check.json",
            "--trials",
            "5",
            "--json",
        ]
        proc = subprocess.Popen(
            [HC, "campaign", *args, "-o", "session"],
            cwd=self.root,
            start_new_session=True,
            env=dict(os.environ, TMPDIR=str(self.root)),
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
        )
        try:
            until = time.monotonic() + 60
            while not (self.root / "session/trials/000001.json").exists():
                self.assertIsNone(proc.poll())
                self.assertLess(time.monotonic(), until)
                time.sleep(0.01)
        finally:
            if proc.poll() is None:
                # Background shells can pass an ignored SIGINT to every child.
                # Kill only the isolated process group to test a hard crash.
                os.killpg(proc.pid, signal.SIGKILL)
            proc.wait(timeout=20)
        doc = self.hc("show", "session", "--json")
        self.assertTrue(doc["result"]["pending"])
        self.assertFalse(doc["result"]["choices"])
        recovered = self.hc(*args, "-o", "session", "--resume")
        other = self.hc(*args, "-o", "direct")
        self.assertEqual(recovered["choices"], other["choices"])
        self.assertGreaterEqual(recovered["resumed"], 1)
        self.assertEqual(
            self.hc("show", "session", "--compare", "direct", "--json")["compare"][
                "choices"
            ],
            other["choices"],
        )

    @unittest.skipUnless(shutil.which("hc-check"), "needs Sierra checker")
    def test_multiple_sierra_receipts(self):
        args = ("--trials", "2", "--require-sierra", "--sierra-finalists", "2")
        r = self.search("lanes43", "verified", *args)
        self.assertEqual(
            len(list((self.root / "verified/sierra").glob("*/verify.json"))), 2
        )
        self.assertEqual(
            r["choices"],
            self.search("lanes43", "verified", *args, "--resume")["choices"],
        )
        points = [x for x in r["frontier"] if x.get("verified_from")]
        self.assertTrue(points)
        for row in points:
            self.assertGreater(row["verified_entries"], 0)
            recipe = Path("verified/frontier") / row["sha"]
            self.assertTrue(self.hc("audit", "lanes43", recipe)["sierra"])
        raw = self.root / recipe / "class.contract_class.json"
        raw.write_bytes(raw.read_bytes() + b" ")
        self.hc("audit", "lanes43", recipe, ok=False)

    @unittest.skipUnless(shutil.which("snforge"), "needs Starknet Foundry")
    def test_foundry_control_and_capture(self):
        args = ("workspace", "--member", "vault", "--class-name", "vault_Ledger")
        captured = self.hc("discover", *args, "--control", "-o", "discovery")
        self.assertEqual(captured["control"], {"calls": 6, "delta": 0})
        self.assertFalse(captured["excluded"])
        self.assertEqual(len(captured["scenarios"]), 2)
        result = self.hc(
            "run",
            *args,
            "--discovery",
            "discovery",
            "--quick",
            "--json",
            "-o",
            "vault-search",
        )
        self.assertEqual((result["training_calls"], result["validation_calls"]), (3, 3))
        self.assertFalse((self.root / "workspace/target").exists())
        (self.root / "discovery/train/0000.json").write_text("{}")
        self.hc(
            "run",
            *args,
            "--discovery",
            "discovery",
            "--quick",
            "--json",
            "-o",
            "corrupt",
            ok=False,
        )

    def test_limits_and_heldout_explanation(self):
        self.search("lanes43", "limited", "--max-words", "1", ok=False)
        a = self.search("lanes43", "cap", "--max-words", "606", "--trials", "2")
        self.assertEqual(a["choices"]["fastest"], a["baseline"]["sha"])
        self.assertEqual(a["rejected"], 2)
        view = self.hc("show", "cap", "--json")
        self.assertEqual(view["trials"][0]["reason"], "class size limit")
        self.assertTrue(view["trials"][0]["sites"])
        self.assertIn("--recipe", view["trials"][0]["replay"])

    @unittest.skipUnless(shutil.which(lean_tool()), "requires Lean 4")
    def test_source_kernel_gate(self):
        campaign_proofs.variants(self.root)
        for name in (
            "dispatch",
            "intermediate",
            "qualified",
            "split128",
            "split160",
            "split192",
        ):
            with self.subTest(name=name):
                res = self.search(
                    name, "checked-" + name, "--trials", "3", "--require-lean"
                )
                selected = (
                    Path("checked-" + name) / "frontier" / res["choices"]["fastest"]
                )
                receipt = self.hc("audit", name, selected)
                self.assertIn("original_ir", receipt["lean"])
                self.assertIn("target_ir", receipt["lean"])
                paired = receipt["lean"]["canonical_classes"]
                self.assertEqual(paired["original"]["class"], res["baseline"]["sha"])
                self.assertEqual(paired["candidate"]["class"], receipt["rebuilt"])
                (self.root / selected / "Kernel.lean").write_text(
                    "theorem changed : True := by trivial"
                )
                self.hc("audit", name, selected, ok=False)

    @unittest.skipUnless(shutil.which(lean_tool()), "requires Lean 4")
    def test_state_audit(self):
        res = self.search(
            "reserve", "state", "--storage-model", "--rule", "adjacent-read"
        )
        d = Path("state/frontier") / res["experimental_choices"]["fastest"]
        cmd = [
            "audit",
            "reserve",
            d,
            "--scenario",
            "reserve-train.json",
            "--check",
            "reserve-check.json",
        ]
        record = self.hc(*cmd, "--prove", "receipt")
        self.assertEqual(record["lean"]["removed"], 2)
        self.assertEqual(record["lean"]["trace_theorem"], "directional")
        self.assertEqual(record["lean"]["model_theorem"], "ReadReuse.allPrograms")
        self.assertEqual(record, self.hc(*cmd, "--recheck", "receipt"))
        (self.root / "receipt/Campaign.lean").write_text("invalid")
        self.hc(*cmd, "--recheck", "receipt", ok=False)

    @unittest.skipUnless(shutil.which("snforge"), "requires snforge")
    def test_foundry_native(self):
        args = ("workspace", "--member", "vault", "--class-name", "vault_Ledger")
        d = self.hc("discover", *args, "--foundry", "-o", "native")
        self.assertEqual(d["backend"], "foundry")
        r = self.hc(
            "run",
            *args,
            "--discovery",
            "native",
            "--rule",
            "unknown",
            "--json",
            "-o",
            "foundry-result",
        )
        self.assertEqual(r["backend"], "foundry")
        self.assertEqual((r["training_calls"], r["validation_calls"]), (3, 3))
        self.hc(
            "run",
            *args,
            "--discovery",
            "native",
            "--storage-model",
            "--json",
            "-o",
            "mixed",
            ok=False,
        )

    def test_rounding(self):
        res = self.search("prices", "price", "--trials", "3", "--require-arithmetic")
        self.assertLess(res["frontier"][0]["total"], res["baseline"]["total"])
        rec = Path("price/frontier") / res["choices"]["fastest"]
        self.assertEqual(
            self.hc("audit", "prices", rec)["arithmetic"], ["solver-unsat"]
        )
        # An independent above-bound input pays for the fallback. Never select a regression.
        r = self.hc(
            "run",
            "prices",
            "--class-name",
            "prices_Test",
            "--scenario",
            "prices-train.json",
            "--check",
            "outside-check.json",
            "--recipe",
            rec / "recipe.json",
            "--trials",
            "1",
            "--json",
            "-o",
            "bound",
        )
        self.assertTrue(r["withheld"])
        self.assertIn(
            "regressed", self.hc("show", "bound", "--json")["trials"][0]["reason"]
        )
        self.assertEqual(r["choices"]["fastest"], r["baseline"]["sha"])
        f = self.root / "prices/src/lib.cairo"
        f.write_text(
            f.read_text().replace("(factor * price) / Q", "(factor * price + 1) / Q")
        )
        changed = self.search("prices", "changed", "--rule", "fixed-cold")
        self.assertEqual(changed["trials"], 0)
        self.hc("audit", "prices", rec, ok=False)


if __name__ == "__main__":
    unittest.main()
