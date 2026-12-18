"""Check fixture, reference and arithmetic consistency of published contract runs offline.

This catches changed fixtures and stale summaries. Use run.py to replay proofs and VM traces.
"""
from __future__ import annotations

from hashlib import sha256
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
from run import HERE, WORKLOADS, read, replay  # noqa: E402


def reference(call):
    out = {k: v for k, v in call.items() if k != "range_checks"}
    for k in ("steps", "memory_holes"):
        out[k] = out[k][0]
    return out


def fixture(calls):
    raw = json.dumps({"calls": calls}, separators=(",", ":"), sort_keys=True) + "\n"
    return sha256(raw.encode()).hexdigest()


def expected(step):
    return [str(int(x, 0) if isinstance(x, str) else x) for x in step["expect"]]


def rc(call):
    return call.get("range_checks", [call["builtins"].get("range_check_builtin", 0)] * 2)


def totals(rows, key):
    return tuple(map(sum, zip(*(rc(r) if key == "rc" else r[key] for r in rows), strict=True)))


class Reports(unittest.TestCase):
    def setUp(self):
        data = read(HERE / "results.json")
        self.assertEqual((data["format"], data["cairo"]), ("hc-contract-execution/v1", replay.TARGET))
        self.rows = data["contracts"]
        self.previous = read(HERE / "layout.json")["contracts"]
        self.assertEqual(set(self.rows), set(WORKLOADS))
        self.assertEqual(set(self.rows), set(self.previous))

    def test_pins(self):
        _, outputs, pins, _ = replay.load()
        ekubo = read(HERE.parent / "backend/profiles" / replay.TARGET / "ekubo.json")["programs"]
        for name, row in self.rows.items():
            module, calls = WORKLOADS[name]
            self.assertEqual(row["module"], module)
            self.assertEqual(row["fixture_sha256"], fixture(calls))
            if module.startswith("ekubo_"):
                pin = ekubo[module]
            else:
                self.assertEqual({r["id"] for r in outputs if r["profile"] == "release" and r["module"] == module},
                                 {row["class_id"]})
                pin = pins[row["class_id"]]
                self.assertEqual(row["entries_sha256"], pin["entries_sha256"])
                self.assertEqual(row["stock_words"], pin["words"])
            self.assertEqual(row["sierra_sha256"], pin["sierra_sha256"])
            for k in ("module", "fixture_sha256", "class_id", "sierra_sha256", "entries_sha256",
                      "base_receipt", "stock_words"):
                self.assertEqual(row[k], self.previous[name][k])
            base = row["base_receipt"]
            self.assertEqual(base["sierra_sha256"], row["sierra_sha256"])
            self.assertEqual(base["format"], "hc-check/sierra-casm/v1")
            self.assertEqual((base["kernel"], base["scope"], base["mode"]), (True, "complete", "metered"))
            self.assertEqual("products_receipt" in row, "products" in row["rewrites"])
            if "products_receipt" in row:
                short = row["products_receipt"]
                self.assertEqual(short["format"], "hc-check/sierra-casm-products/v1")
                for k in ("costs_sha256", "sierra_sha256", "meta_sha256", "kernel", "scope", "mode"):
                    self.assertEqual(short[k], base[k])
                self.assertNotEqual(short["casm_sha256"], base["casm_sha256"])
            for k in ("manifest_sha256", "output_sha256"):
                self.assertRegex(row[k], "^[0-9a-f]{64}$")

    def test_calls(self):
        for name, row in self.rows.items():
            self.assertLess(row["candidate_words"], row["stock_words"])
            for step, a, b in zip(WORKLOADS[name][1], self.previous[name]["calls"], row["calls"], strict=True):
                self.assertEqual(reference(a), reference(b))
                self.assertEqual((b["name"], b.get("case")), (step["name"], step.get("case")))
                self.assertEqual(b["values"], expected(step))
                self.assertEqual(b["status"], step.get("status", "success"))
                self.assertRegex(b["effects_keccak"], "^[0-9a-f]{64}$")
                self.assertEqual(b["gas_consumed"] + b["gas_counter"], step.get("gas", 1 << 40))
                self.assertGreater(b["steps"][0], b["steps"][1])
                self.assertGreaterEqual(b["memory_holes"][0], b["memory_holes"][1])
                self.assertEqual("range_checks" in b, "products_receipt" in row)
                first, last = rc(b)
                self.assertEqual(first, b["builtins"].get("range_check_builtin", 0))
                self.assertGreaterEqual(first, last)
                self.assertGreaterEqual(last, 0)
                self.assertEqual((first - last) % 3, 0)

    def test_totals(self):
        rows = [c for row in self.rows.values() for c in row["calls"]]
        self.assertEqual((len(rows), sum(r["status"] == "panic" for r in rows)), (281, 14))
        self.assertEqual(totals(rows, "steps"), (302703, 270837))
        self.assertEqual(totals(rows, "memory_holes"), (214386, 185021))
        self.assertEqual(totals(rows, "rc"), (47866, 37741))
        self.assertEqual([sum(c[k] for c in self.rows.values()) for k in ("stock_words", "candidate_words")],
                         [302139, 289385])
        swaps = [c for c in self.rows["ekubo"]["calls"] if c["name"] == "swap" and c["status"] == "success"]
        self.assertEqual(len(swaps), 10)
        self.assertEqual(totals(swaps, "steps"), (118064, 101331))
        self.assertEqual(totals(swaps, "rc"), (21973, 16456))


if __name__ == "__main__":
    unittest.main()
