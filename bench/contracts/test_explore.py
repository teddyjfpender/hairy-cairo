"""Integration tests for hc explore, with Scarb 2.22.0 and the local Hairy-Cairo tools."""

from __future__ import annotations

import json
import os
import shutil
import subprocess
import tempfile
import unittest
from hashlib import sha256
from pathlib import Path

HC = os.environ.get("HC", "hc")
TOOLS = [
    HC,
    os.environ.get("HC_SCARB", "scarb"),
    os.environ.get("HC_ORACLE", "hc-oracle"),
    os.environ.get("O2_RUN", "o2-run"),
]


@unittest.skipUnless(all(shutil.which(t) for t in TOOLS), "needs the local Cairo tools")
class ExploreTest(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        package = self.root / "fold"
        (package / "src").mkdir(parents=True)
        (package / "Scarb.toml").write_text(
            '[package]\nname = "fold_test"\nversion = "0.1.0"\nedition = "2024_07"\n'
            '[dependencies]\nstarknet = "2.22.0"\n[[target.starknet-contract]]\n'
        )
        self.source = package / "src" / "lib.cairo"
        shutil.copyfile(
            Path(__file__).parent / "felt-sum" / "src" / "lib.cairo", self.source
        )
        for n in (0, 257, 287):
            call = {
                "name": "sum",
                "calldata": [n, *range(n)],
                "expect": [sum(range(n))],
                "caller": 11,
                "address": 12345,
            }
            (self.root / f"{n}.json").write_text(json.dumps({"calls": [call]}))

    def search(self, out, *options, success=True):
        result = subprocess.run(
            [
                HC,
                "explore",
                "fold",
                "--class-name",
                "fold_test_Sum",
                "--scenario",
                "257.json",
                "--beam",
                "1",
                "-o",
                out,
                "--json",
                *options,
            ],
            cwd=self.root,
            text=True,
            capture_output=True,
            check=False,
        )
        if not success:
            self.assertNotEqual(result.returncode, 0)
            self.assertFalse((self.root / out / "selected.patch").exists())
            return None
        self.assertEqual(result.returncode, 0, result.stderr + result.stdout)
        report = json.loads(result.stdout)
        self.assertEqual(
            report, json.loads((self.root / out / "selection.json").read_bytes())
        )
        self.assertEqual(
            report["patch_sha256"],
            sha256((self.root / out / "selected.patch").read_bytes()).hexdigest(),
        )
        self.assertEqual(
            report["selected"]["sha256"],
            sha256(
                (self.root / out / "selected.contract_class.json").read_bytes()
            ).hexdigest(),
        )
        return report

    def test_replay_then_withhold(self):
        old = self.source.read_bytes()
        search = self.search("search", "--trials", "5", "--check", "287.json")
        self.assertLess(search["selected"]["total"], search["original"]["total"])
        recipe = ["--recipe", "search/selection.json", "--trials", "1"]
        replay = self.search("replay", *recipe)
        self.assertEqual(search["selected"], replay["selected"])
        reject = self.search("reject", *recipe, "--check", "0.json")
        self.assertIn("regressed", reject["withheld"]["reason"])
        self.assertEqual(reject["selected"], reject["original"])
        self.assertEqual((self.root / "reject" / "selected.patch").read_bytes(), b"")
        self.assertEqual(self.source.read_bytes(), old)
        self.assertFalse((self.root / "fold" / "target").exists())
        search["patch_sha256"] = "0" * 64
        (self.root / "search" / "selection.json").write_text(json.dumps(search))
        self.search("stale", *recipe, success=False)

    @unittest.skipUnless(
        shutil.which(os.environ.get("HC_CHECK", "hc-check")), "needs the Sierra checker"
    )
    def test_sierra_receipt_starts_at_the_rebuilt_source(self):
        r = self.search(
            "proof", "--trials", "5", "--finish-sierra", "all", "--check", "287.json"
        )
        folder = self.root / "proof"
        stage = r["sierra"]
        source = (folder / "source.contract_class.json").read_bytes()
        self.assertEqual(sha256(source).hexdigest(), stage["source"]["sha256"])
        self.assertNotEqual(stage["source"]["sha256"], r["original"]["sha256"])
        receipt = json.loads((folder / "sierra" / "verify.json").read_bytes())
        self.assertEqual(receipt["class"]["file_sha256"], stage["verified_sha256"])
        self.assertEqual(receipt["never_dearer"]["entries"], [0])
        self.assertIsNone(r["withheld"])
        if stage["accepted"]:
            self.assertLess(r["selected"]["total"], stage["source"]["total"])
            self.assertEqual(r["selected"]["sha256"], stage["verified_sha256"])
        else:
            self.assertIn("rejected", stage)
            self.assertEqual(r["selected"], stage["source"])

    def test_new_width_and_cross_limb_lane(self):
        # Five 43-bit lanes instead of the BookManager layout. Lane two
        # straddles the limb boundary with just one bit in the high limb.
        self.source.write_text("""
const BASE: u64 = 0x80000000000;
const DIGIT: u64 = 0x7ffffffffff;
fn subtotal(raw: felt252, lo: u8, hi: u8) -> u64 {
    assert(hi <= 5, 'too many');
    let mut data: u256 = raw.into();
    let mut cursor: u8 = 0;
    let mut total: u64 = 0;
    while cursor < hi {
        if cursor >= lo {
            total += (data & DIGIT.into()).try_into().unwrap();
        }
        data /= BASE.into();
        cursor += 1;
    }
    total
}

#[starknet::contract]
mod Sum {
    #[storage]
    struct Storage {}
    #[external(v0)]
    fn sum(self: @ContractState, raw: felt252, lo: u8, hi: u8) -> u64 {
        super::subtotal(raw, lo, hi)
    }
}
""")
        parts = [3, 57, (1 << 43) - 1, 19, 1 << 42]
        word = sum(part << (43 * i) for i, part in enumerate(parts))
        for start, filename in [(0, "257.json"), (2, "other.json")]:
            call = {
                "name": "sum",
                "calldata": [hex(word), start, 5],
                "expect": [sum(parts[start:])],
                "address": 12345,
                "caller": 11,
            }
            (self.root / filename).write_text(json.dumps({"calls": [call]}))
        result = self.search("fields", "--trials", "1", "--check", "other.json")
        self.assertLess(result["selected"]["total"], result["original"]["total"])
        plan = json.loads((self.root / "fields" / "plan.json").read_bytes())
        self.assertEqual(plan[result["selected"]["changes"][0]]["rule"], "packed-sum")
        self.assertIsNone(result["withheld"])
        self.assertEqual(result["training_totals"]["all"]["calls"], 1)
        self.assertEqual(result["check_totals"]["entries"]["sum"]["cheaper"], 1)

    def test_size_cap_and_missing_entry(self):
        self.search("impossible", "--trials", "1", "--max-words", "1", success=False)
        self.search(
            "missing", "--entry", "no_such_method", "--trials", "1", success=False
        )

    def test_reject_whitespace_copy_of_training_input(self):
        indented = json.dumps(
            json.loads((self.root / "257.json").read_bytes()), indent=2
        )
        (self.root / "copy.json").write_text(indented)
        self.search("overlap", "--check", "copy.json", success=False)


if __name__ == "__main__":
    unittest.main()
