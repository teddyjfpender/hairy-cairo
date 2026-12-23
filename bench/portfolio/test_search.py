"""Check published results and rejection of altered statements or receipts."""
from importlib.util import module_from_spec, spec_from_file_location
import json
import statistics
from pathlib import Path
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
spec = spec_from_file_location("search", HERE / "search.py")
search = module_from_spec(spec)
spec.loader.exec_module(search)


class Portfolio(unittest.TestCase):
    def test_versions(self):
        with patch("subprocess.check_output") as run:
            run.side_effect = ["o2-run 2.22.0", "cairo-lang 2.22.0"]
            self.assertEqual(search.cairo_target("vm", "oracle"), "2.22.0")
            run.side_effect = ["o2-run 2.22.0", "cairo-lang 2.21.0"]
            self.assertRaises(ValueError, search.cairo_target, "vm", "oracle")
            run.side_effect = ["o2-run 2.22.1"]
            self.assertRaises(ValueError, search.cairo_target, "vm")
            run.side_effect = ["o2-run 2.21.0"]
            self.assertRaises(ValueError, search.cairo_target, "vm")
            run.side_effect = ["o2-run 2.22.0"]
            self.assertEqual(search.cairo_target("vm"), "2.22.0")

    def test_scores(self):
        # Check all committed results against an independent recurrence.
        p = 2**251 + 17 * 2**192 + 1
        for name in ("fib", "felt_loop", "fib_short", "fib_range"):
            report = json.loads((HERE / "results" / (name + ".json")).read_text())
            rows = report["candidates"]
            self.assertEqual(report["objective"], "steps")
            self.assertEqual(search.select(rows, "steps")["stage"], report["winner"])
            inputs = [s["input"] for s in rows[0]["samples"]]
            a, b, acc, expected = 0, 1, 0, {}
            for i in range(max(inputs) + 1):
                if i in inputs:
                    expected[i] = str(acc if name == "felt_loop" else a)
                a, b, acc = b, (a + b) % p, (3 * acc + i) % p
            for row in rows:
                self.assertEqual([s["input"] for s in row["samples"]], inputs)
                for sample in row["samples"]:
                    self.assertEqual(sample["value"], expected[sample["input"]])

    def test_published_proof_totals(self):
        for name in ("fib", "felt_loop", "fib_range"):
            report = json.loads((HERE / "results" / f"proof_{name}.json").read_bytes())
            vm = json.loads((HERE / "results" / f"{name}.json").read_bytes())
            self.assertEqual(report["source_sha256"], vm["source_sha256"])
            self.assertEqual(report["proving"]["driver"], search.DRIVER)
            self.assertEqual(report["proving"]["profile"], search.PROFILE)
            self.assertEqual(len(report["candidates"]), 4)
            self.assertEqual(report["winner"], search.select(report["candidates"], "prove_ns")["stage"])
            for row, original in zip(report["candidates"], vm["candidates"]):
                self.assertEqual(row["ir_sha256"], original["ir_sha256"])
                self.assertEqual([s["input"] for s in row["samples"] if s.get("holdout")], report["holdout_inputs"])
                for sample in row["samples"]:
                    ref = next(r for r in original["samples"] if r["input"] == sample["input"])
                    for key in ("value", "steps", "executable_sha256"):
                        self.assertEqual(sample[key], ref[key])
                    trials = sample["proofs"]
                    self.assertEqual(len(trials), report["proving"]["trials"])
                    self.assertEqual(sample["prove_ns"], statistics.median(t["prove_ns"] for t in trials))
                    self.assertTrue(all(t["proof_bytes"] > 0 and t["verify_ns"] > 0 for t in trials))

    def test_objective(self):
        rows = [{"words": w, "samples": [{"steps": s, "prove_ns": t}]}
                for w, s, t in [(3, 1, 30), (2, 1, 20), (5, 2, 10)]]
        self.assertIs(search.select(rows, "steps"), rows[1])
        self.assertIs(search.select(rows, "prove_ns"), rows[2])

    def test_holdout(self):
        # An overwhelming win on an excluded sample cannot change the selection.
        rows = [{"words": 1, "samples": [{"steps": x}, {"steps": y, "holdout": True}]}
                for x, y in [(20, 1), (10, 1000)]]
        self.assertIs(search.select(rows, "steps"), rows[1])

    def test_receipts(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            script = root / "scripts/cairo/benchmark_cairo.py"
            script.parent.mkdir(parents=True)
            product, oracle, exe = [root / n for n in ("product", "oracle", "exe")]
            for path in (product, oracle, exe, script):
                path.write_text(path.name)
            params = root / "params"
            params.write_bytes(b"fixture")
            args = SimpleNamespace(stwo_zig=root, product=product, verifier=oracle, params=params)
            proof = root / "trial-1.proof.json"
            verdict = root / "trial-1.official.json"
            exe.write_text(json.dumps({"program": {"bytecode": ["0x1", "-0x1"]}}))
            minus_one = [0, 0, 0, 0, 0, 0, 17, 2**27]
            one = [1] + [0] * 7
            memory = {"program": [[0, one], [1, minus_one]], "output": [[0, one]],
                      "public_segments": {"output": {"start_ptr": {"value": 11}, "stop_ptr": {"value": 12}}}}
            claim = {"public_memory": memory, "initial_state": {"pc": 1, "ap": 5, "fp": 5},
                     "final_state": {"pc": 5, "ap": 11, "fp": 5}}
            trial = dict(index=1, phase="complete", status="qualified", backend="cpu", profile="fixture",
                         timing=dict(prove_ns=5), process=dict(wall_ns=8))
            data = dict(schema="stwo-zig-cairo-benchmark-v2", status="qualified", trials=[trial],
                        workload=dict(kind="run-and-prove", sha256=search.digest(exe)),
                        params_sha256=search.digest(params), product_sha256=search.digest(product),
                        oracle_sha256=search.digest(oracle), summary=dict(peak_process_rss_bytes=40))

            def issue():
                proof.write_text(json.dumps({"claim": {"public_data": claim}}))
                trial["proof_sha256"] = search.digest(proof)
                verdict.write_text(json.dumps(dict(verified=True, proof_sha256=trial["proof_sha256"], wall_time_ns=2)))

            def read():
                (root / "results.json").write_text(json.dumps(data))
                return search.qualify(args, root, exe, "1")

            with patch.object(search, "run"), patch.object(search, "DRIVER", search.digest(script)), \
                    patch.object(search, "PROFILE", search.digest(params)):
                issue()
                self.assertEqual(read()["prove_ns"], 5)
                for obj, key, bad in [(data, "status", "failed"), (data, "params_sha256", "wrong"),
                                      (data["workload"], "sha256", "other"),
                                      (trial["timing"], "prove_ns", 0), (trial, "proof_sha256", "other")]:
                    with patch.dict(obj, {key: bad}):
                        self.assertRaises(ValueError, read)
                verdict.write_text(json.dumps({"verified": False, "proof_sha256": search.digest(proof)}))
                self.assertRaises(ValueError, read)
                issue()
                proof.write_text("changed")
                self.assertRaises(ValueError, read)
                # A different verified proof must be rejected even after
                # replacing every recorded digest to match its new bytes.
                for obj, key, bad in [(memory, "output", []), (memory, "output", [[0, minus_one]]),
                                      (memory, "program", [[0, one], [1, one]]),
                                      (memory, "program", [[0, [True] + [0] * 7], [1, minus_one]]),
                                      (memory, "program", [[0, one], [1, [2**32] * 8]]),
                                      (claim["final_state"], "pc", 1), (claim["initial_state"], "ap", 4)]:
                    with patch.dict(obj, {key: bad}):
                        issue()
                        self.assertRaises(ValueError, read)


if __name__ == "__main__":
    unittest.main()
