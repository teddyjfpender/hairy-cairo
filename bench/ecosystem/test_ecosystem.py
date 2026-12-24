"""Offline controls over inventory, projection, timing and proof identities."""
from collections import Counter
from copy import deepcopy
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import diff  # noqa: E402
import prepare  # noqa: E402
import replay  # noqa: E402
import report  # noqa: E402


class Corpus(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.sources, cls.outputs, cls.pins, cls.receipts = report.load()
        cls.preflight = report.read_rows(report.HERE / "preflight.jsonl")
        cls.expected = report.representatives(cls.pins, [o for o in cls.outputs if report.pilot(o)])

    def test_populations(self):
        self.assertEqual((len(self.sources["projects"]), len(self.outputs), len(self.pins)), (36, 865, 743))
        self.assertEqual(len(report.representatives(self.pins, self.outputs)), 738)
        self.assertEqual(len(self.expected), 563)
        report.validate_samples(self.preflight, self.pins, self.expected, 1)
        self.assertEqual(sum(report.accepted(p) for p in self.pins.values()), 741)
        self.assertEqual(self.receipts.keys(), {h for h, p in self.pins.items() if report.accepted(p)})
        self.assertEqual(sum(self.pins[h]["statements"] for h in self.receipts), 8263365)
        release = [r for r in self.outputs if r["profile"] == "release"]
        self.assertEqual(len(release), 273)
        self.assertTrue(all(report.accepted(self.pins[r["id"]]) for r in release))

    def test_bad_sample(self):
        for field, value in (("cairo", "2.21.0"), ("pairs_ns", [[3, 0]]),
                             ("pairs_ns", [[True, 1]]), ("pairs_ns", [[4, 1], [5, 2]]),
                             ("statements", 0), ("field_sha256", "0" * 64)):
            with self.subTest(field=field, value=value), self.assertRaises(ValueError):
                report.validate_samples([self.preflight[0] | {field: value}, *self.preflight[1:]],
                                        self.pins, self.expected, 1)
        for rows in (self.preflight[:-1], [*self.preflight, self.preflight[1]]):
            with self.assertRaises(ValueError):
                report.validate_samples(rows, self.pins, self.expected, 1)

    def test_paired_totals(self):
        # Median of complete rounds differs from summing medians here.
        rows = [{"pairs_ns": [[8, 4], [10, 2], [100, 1]]}, {"pairs_ns": [[9, 7], [100, 2], [5, 6]]}]
        stock, local, faster, wins, n = report.totals(rows)
        self.assertEqual((round(stock * 1e6), round(local * 1e6), faster, wins, n), (105, 7, 2, 5, 6))

    def test_receipt(self):
        h, good = next(iter(self.receipts.items()))
        for change in ({"kernel": False}, {"kernel": 1}, {"mode": "unmetered"}, {"scope": "partial"},
                       {"sierra_sha256": "0" * 64}, {"costs_sha256": "invalid"}):
            with self.subTest(change=change), self.assertRaises(ValueError):
                report.validate_receipt(good | change, self.pins[h])

    def test_distinct_entries(self):
        obj = {"sierra_program": [1, 2], "entry_points_by_type": {"x": [1], "y": []}}
        self.assertEqual(replay.identity(obj), replay.identity(obj | {"abi": "changed"}))
        self.assertNotEqual(replay.identity(obj), replay.identity(obj | {"entry_points_by_type": {"x": [2]}}))
        sample = dict(sierra_sha256="same", entries_sha256="a")
        self.assertNotEqual(report.workload(sample), report.workload(sample | {"entries_sha256": "b"}))

    def test_exclusion_and_paths(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            for filename in ("Scarb.lock", "Scarb.toml"):
                f = root / filename
                f.write_text('name = "DoJo_core"')
                with self.assertRaises(ValueError):
                    prepare.check_deps(root)
                f.unlink()
            with self.assertRaises(ValueError):
                replay.flat(root, "../another-file")
        for bad in ("../project", "dojo-contract", "a//b", "/srv/root"):
            test = deepcopy(self.sources)
            first = next(iter(test["projects"]))
            test["projects"][bad] = test["projects"].pop(first)
            with self.assertRaises(ValueError):
                report.validate_sources(test)

    def test_compared_builds(self):
        saved = json.loads((report.HERE / "diff-results.json").read_text())
        pairs = diff.pairs()
        self.assertEqual((saved["pairs"], saved["without_files"]), (len(pairs), 0))
        kinds = Counter(pair[0] for pair in pairs)
        self.assertEqual({kind: count["classes"] for kind, count in saved["groups"].items()}, dict(kinds))
        for kind, count in saved["groups"].items():
            words = sum(n for key, n in count.items() if key.startswith("classes "))
            self.assertEqual(words, count["classes"], kind)

    def test_inventory(self):
        with TemporaryDirectory() as tmp:
            work = Path(tmp)
            dev = work / "runs/current/demo/copy/target/dev"
            dev.mkdir(parents=True)
            obj = {"sierra_program": ["0x1", "0xa", "0x0", "0x2", "0x16", "0x0"],
                   "entry_points_by_type": {"EXTERNAL": []}}
            h = replay.identity(obj)
            file = dev / "Demo.contract_class.json"
            file.write_text(json.dumps(obj))
            item = {"module_path": "demo::Demo", "artifacts": {"sierra": file.name}}
            tab = dev / "Demo.starknet_artifacts.json"
            tab.write_text(json.dumps({"contracts": [item]}))
            row = dict(id=h, project="demo", build="current", profile="dev", file="Demo",
                       module="demo::Demo", entries=0, compiler="2.22.0", sierra="1.10.0")
            self.assertEqual(replay.inventory(work, [row])[0], {h: file})
            for k, v in (("entries", 1), ("id", "different"), ("compiler", "2.21.0")):
                with self.assertRaises(ValueError):
                    replay.inventory(work, [row | {k: v}])
            tab.write_text(json.dumps({"contracts": [item, item]}))
            with self.assertRaises(ValueError):
                replay.inventory(work, [row])


if __name__ == "__main__":
    unittest.main()
