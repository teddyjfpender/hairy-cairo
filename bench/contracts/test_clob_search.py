"""Exercise the independent BookManager workload generator without Cairo tooling."""

from __future__ import annotations

import hashlib
import importlib.util
import json
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import clob_search as clob


class BookTests(unittest.TestCase):
    def test_fixture(self):
        scenarios = clob.scenarios()
        self.assertEqual(
            {k: len(v) for k, v in scenarios.items()},
            {"book": 67, "trade": 46, "fifo": 290, "levels": 130, "rollback": 18},
        )
        for calls in scenarios.values():
            self.assertEqual(calls[0]["name"], "constructor")
            self.assertTrue(all("expect" in call for call in calls))
            self.assertTrue(all(call["address"] == 12345 for call in calls))

    def test_extreme_prices_and_reciprocal_rounding(self):
        self.assertEqual(clob.price(0), clob.Q)
        self.assertEqual(clob.price(-524287), 1350587)
        self.assertEqual(
            clob.price(524287), 4647684107270898330752324302845848816923571339324334
        )
        for tick in (1, 7, 255, 256, 1023, 65536, 524287):
            price = clob.price(tick)
            other = clob.price(-tick)
            self.assertLessEqual(price * other, clob.Q**2)
            self.assertGreater((price + 1) * other, clob.Q**2)

    def test_fills_are_a_prefix_with_only_one_partial_order(self):
        calls = clob.queue(69)[len(clob.start()) :]
        reads = [c["expect"] for c in calls if c["name"] == "get_order"]
        self.assertEqual(len(reads), 69)
        self.assertEqual(
            [int(r[0], 16) & ((1 << 40) - 1) for r in reads], list(range(69))
        )
        self.assertTrue(all(r[2] + r[3] == r[4] for r in reads))
        self.assertTrue(all(r[2] == 0 for r in reads[:34]))
        self.assertEqual(reads[34][3], 1)
        self.assertTrue(all(r[3] == 0 for r in reads[35:]))
        payments = sum(
            c["expect"][0] for c in calls if c["name"] in ("cancel", "claim")
        )
        deposits = sum(c["expect"][1] for c in calls if c["name"] == "make")
        self.assertEqual(payments, deposits)
        self.assertEqual(calls[-3]["expect"], [0])
        self.assertEqual(calls[-1]["expect"], [0, 0])

    def test_interleaved_quantities_and_fifo_ids(self):
        calls = clob.interleaved()[len(clob.start()) :]
        orders = [c["expect"] for c in calls if c["name"] == "make"]
        self.assertEqual(
            [int(row[0], 16) & ((1 << 40) - 1) for row in orders], list(range(264))
        )
        # Check quote units independently of any base-side price rounding.
        self.assertEqual(
            sum(int(row[1], 16) for row in orders),
            sum(
                int(c["expect"][0], 16)
                for c in calls
                if c["name"] in ("take", "cancel")
            ),
        )
        self.assertEqual(sum(c["name"] == "is_empty" for c in calls), 3)
        self.assertEqual(calls[-1]["expect"], [0, 0])

    def test_panics_are_followed_by_state_checks(self):
        calls = clob.rollback()
        failures = [i for i, c in enumerate(calls) if c.get("status") == "panic"]
        self.assertEqual(
            [calls[i]["name"] for i in failures], ["make", "make", "cancel"]
        )
        self.assertEqual(calls[failures[-1] + 1]["expect"], [17])
        self.assertEqual(calls[failures[-1] + 2]["expect"][2:5], [17, 0, 17])


class EvidenceTests(unittest.TestCase):
    def setUp(self):
        here = Path(__file__).parent
        self.report = json.loads((here / "clob-explore.json").read_bytes())
        self.patch = (here / "clob-core.patch").read_bytes()

    def test_recipe_matches_patch_and_sierra_receipt(self):
        r = self.report
        digest = hashlib.sha256(self.patch).hexdigest()
        self.assertEqual(r["patch_sha256"], digest)
        self.assertEqual(r["math"]["patch_sha256"], digest)
        self.assertEqual(r["pruning"]["retained_edits"], len(r["recipe"]))
        proof = r["verification"]
        self.assertEqual(proof["class_hash"], r["selected_class_hash"])
        self.assertEqual(proof["class_sha256"], r["selected"]["sha256"])
        self.assertEqual(proof["class_sha256"], r["sierra"]["verified_sha256"])
        self.assertEqual(proof["source_class_sha256"], r["sierra"]["source"]["sha256"])

    def test_workload_digests_and_accounting(self):
        r = self.report
        expected = {
            Path(x["path"]).stem: x["sha256"] for x in r["scenarios"] + r["checks"]
        }
        expected["mixed"] = r["mixed_sha256"]
        cases = {**clob.scenarios(), "mixed": clob.interleaved()}
        self.assertEqual(cases.keys(), expected.keys())
        self.assertEqual(cases.keys(), r["workloads"].keys())
        for key, calls in cases.items():
            data = json.dumps({"calls": calls}, indent=2) + "\n"
            self.assertEqual(
                hashlib.sha256(data.encode()).hexdigest(), expected[key], key
            )
            self.assertEqual(len(calls), r["workloads"][key]["calls"])
        for rows in (r["workloads"], r["groups"]):
            for field in (
                "calls",
                "baseline",
                "source",
                "selected",
                "cheaper",
                "dearer",
            ):
                total = sum(row[field] for name, row in rows.items() if name != "all")
                self.assertEqual(total, r["groups"]["all"][field], field)
        self.assertEqual(r["groups"]["all"]["dearer"], 0)
        self.assertEqual(r["groups"]["selection"]["selected"], r["selected"]["total"])
        self.assertEqual(
            r["groups"]["selection"]["source"], r["sierra"]["source"]["total"]
        )


@unittest.skipUnless(
    importlib.util.find_spec("z3"), "install z3-solver to check the arithmetic"
)
class KernelTests(unittest.TestCase):
    def test_checker_accepts_the_patch_and_rejects_arithmetic_mutations(self):
        from check_clob_math import check

        patch = Path(__file__).with_name("clob-core.patch").read_bytes()
        self.assertEqual(check(patch)["q96_steps"], 18)
        mutations = [
            (b"0x1, 0x2, 0x4,", b"0x1, 0x3, 0x4,"),
            (
                b"(_packed.high & 0x3ffffffffffffff) * 0x10",
                b"(_packed.high & 0x3ffffffffffffff) * 0x11",
            ),
            (b"if s <= 2 && e > 2", b"if s <= 2 && e > 3"),
            (b"hc_high * 0x100000000 +", b"hc_high * 0x100000001 +"),
            (b"R12.low.into()", b"R11.low.into()"),
            (b"hc_new / 0x10", b"hc_new / 0x20"),
        ]
        for before, after in mutations:
            with self.subTest(expression=before):
                self.assertIn(before, patch)
                with self.assertRaises(ValueError):
                    check(patch.replace(before, after, 1))


if __name__ == "__main__":
    unittest.main()
