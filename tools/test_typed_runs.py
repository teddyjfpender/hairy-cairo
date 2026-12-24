"""Negative controls for the deterministic execution report boundary."""

from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from unittest import TestCase, main
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import typed_runs as runs  # noqa: E402


class TestTypedRuns(TestCase):
    def setUp(self):
        self.version = "2.22.0"
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.base, self.work = Path(temp.name) / "base", Path(temp.name) / "scratch"
        selected = {"i128_ops": (3, 177, 8, 442), "u512_divmod": (3, 120, 4, 1116)}
        native = {"i128_ops": (3, 179, 8, 442)}
        self.rows, self.reports = [], []
        pins = {self.version: [], "native": []}
        for case, counts in selected.items():
            row = dict(case=case, functions=counts[0], statements=counts[1], status="typed", operations={})
            self.rows.append(row)
            base, work = self.base / case, self.work / case
            base.mkdir(parents=True)
            work.mkdir(parents=True)
            (base / "run.json").write_text(case)
            for route in (["reference", "native"] if case in native else ["reference"]):
                paired = route == "native"
                d = work / "native" if paired else work
                p = d if paired else base
                if paired:
                    d.mkdir()
                e, s, n, steps = native[case] if paired else counts
                files = {"sierra": p / "program.sierra.json", "casm": p / "program.casm.json",
                         "certificate": d / "cert.json", "meta": d / "meta.json", "costs": d / "costs.json"}
                for key, path in files.items():
                    path.write_text(case + route + key)
                hashes = {key: sha256(path.read_bytes()).hexdigest() for key, path in files.items()}
                backend = dict(format="hc-check/sierra-casm/v1", kernel=True, mode="metered", scope="complete")
                backend.update({key + "_sha256": value for key, value in hashes.items()})
                row["operations"][route] = dict(backend=backend)
                (d / "typed-runs.json").write_text(case + route)
                hashes.update(observation=sha256(case.encode()).hexdigest(),
                              trials=sha256((case + route).encode()).hexdigest())
                pins["native" if paired else self.version].append([case, hashes["trials"]])
                lir = None
                if paired:
                    (d / "lir.json").write_text("blocks")
                    (d / "lir-cert.json").write_text("placement")
                    bound = dict(format="hc-check/lir-sierra/v1", upstream="cairo-lang-" + self.version,
                                 sierra_sha256=hashes["sierra"], functions=e, statements=s, metered=True,
                                 lir_sha256=sha256(b"blocks").hexdigest(),
                                 certificate_sha256=sha256(b"placement").hexdigest())
                    (d / "lir-receipt.json").write_text(json.dumps(bound))
                    row["native_lir"] = bound
                    lir = dict(lir=bound["lir_sha256"], certificate=bound["certificate_sha256"],
                               receipt=sha256(json.dumps(bound).encode()).hexdigest(),
                               theorem="HairyCairoChecker.V1.TypedRuns.Batch.native")
                self.reports.append(dict(case=case, profile=self.version, sha256=hashes,
                                         entries=e, statements=s, runs=n, steps=steps, lir=lir,
                                         theorem="HairyCairoChecker.V1.TypedRuns.Realized.total",
                                         coverage="HairyCairoChecker.V1.TypedRuns.Batch.total"))
        digests = {k: sha256(json.dumps(v, separators=(",", ":")).encode()).hexdigest() for k, v in pins.items()}
        for key, value in [("REFERENCE", selected), ("NATIVE", native), ("PINS", digests)]:
            mock = patch.object(runs, key, value)
            mock.start()
            self.addCleanup(mock.stop)

    def attach(self, reports, rows=None, paired=True):
        return runs._attach(self.version, self.base, self.work, rows or self.rows, paired, reports)

    def test_routes_are_independent(self):
        ref = [r for r in self.reports if not r["lir"]]
        summary = self.attach(ref, deepcopy(self.rows), paired=False)
        self.assertEqual(summary, {"reference": dict(programs=2, entries=6, statements=297, runs=12, steps=1558)})
        both = self.attach(self.reports)
        self.assertEqual(both["reference"], summary["reference"])
        self.assertEqual(both["native"], dict(programs=1, entries=3, statements=179, runs=8, steps=442))
        self.assertEqual(set(self.rows[1]["typed_executions"]), {"reference"})
        self.assertEqual(self.rows[0]["typed_executions"]["native"], self.reports[1])
        with self.assertRaises(ValueError):
            self.attach(self.reports)

    def test_no_count_only_or_swapped_evidence(self):
        for reports in (self.reports[:-1], self.reports[::-1], self.reports * 2, [self.reports[0]] * 3):
            with self.assertRaises(ValueError):
                self.attach(reports)
        for i, proof in enumerate(self.reports):
            for key in proof:
                changed = deepcopy(self.reports)
                changed[i][key] = True
                with self.subTest(i=i, field=key), self.assertRaises(ValueError):
                    self.attach(changed)
            for field in ("sha256", "lir"):
                for key in proof[field] or ():
                    changed = deepcopy(self.reports)
                    changed[i][field][key] = "f" * 64
                    with self.subTest(i=i, hash=key), self.assertRaises(ValueError):
                        self.attach(changed)
        self.assertFalse(any("typed_executions" in r for r in self.rows))

    def test_receipt_and_policy_substitution(self):
        for route in ("reference", "native"):
            for key in self.rows[0]["operations"][route]["backend"]:
                changed = deepcopy(self.rows)
                changed[0]["operations"][route]["backend"][key] = 1
                with self.subTest(route=route, field=key), self.assertRaises(ValueError):
                    self.attach(self.reports, changed)
        for key in self.rows[0]["native_lir"]:
            changed = deepcopy(self.rows)
            changed[0]["native_lir"][key] = 1
            with self.subTest(field=key), self.assertRaises(ValueError):
                self.attach(self.reports, changed)
        for rows in [self.rows[:1], self.rows * 2, [self.rows[0], dict(self.rows[1], status="conditional")]]:
            with self.assertRaises(ValueError):
                self.attach(self.reports, rows)

    def test_self_consistent_assignment_change(self):
        path = self.work / "i128_ops" / "native" / "typed-runs.json"
        path.write_bytes(b"other arguments or grouping")
        self.reports[1]["sha256"]["trials"] = sha256(path.read_bytes()).hexdigest()
        with self.assertRaisesRegex(ValueError, "unreviewed typed assignments"):
            self.attach(self.reports)
        self.assertFalse(any("typed_executions" in r for r in self.rows))


if __name__ == "__main__":
    main()
