"""Receipt fixtures model only the harness interface. No real proof is bundled."""
from importlib.util import module_from_spec, spec_from_file_location
import json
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
    def test_scores(self):
        # Check all committed results against an independent recurrence.
        p = 2**251 + 17 * 2**192 + 1
        for name in ("fib", "felt_loop", "fib_short"):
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

    def test_objective(self):
        rows = [{"words": w, "samples": [{"steps": s, "prove_ns": t}]}
                for w, s, t in [(3, 1, 30), (2, 1, 20), (5, 2, 10)]]
        self.assertIs(search.select(rows, "steps"), rows[1])
        self.assertIs(search.select(rows, "prove_ns"), rows[2])

    def test_receipts(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            script = root / "scripts/cairo/benchmark_cairo.py"
            script.parent.mkdir(parents=True)
            product, oracle, exe = [root / n for n in ("product", "oracle", "exe")]
            for path in (product, oracle, exe, script):
                path.write_text(path.name)
            args = SimpleNamespace(stwo_zig=root, product=product, verifier=oracle, trials=3)
            trials = []
            for i, elapsed in enumerate([19, 3, 5], 1):
                proof = root / f"trial-{i}.proof.json"
                proof.write_text(str(i))
                h = search.digest(proof)
                verdict = root / f"trial-{i}.official.json"
                verdict.write_text(json.dumps({"proof_sha256": h, "verified": True}))
                trials.append(dict(index=i, phase="complete", status="qualified", backend="cpu",
                                   timing=dict(prove_ns=elapsed), proof_sha256=h))
            data = dict(schema="stwo-zig-cairo-benchmark-v2", status="qualified", trials=trials,
                        workload=dict(kind="run-and-prove", sha256=search.digest(exe)),
                        product_sha256=search.digest(product), oracle_sha256=search.digest(oracle),
                        summary=dict(peak_process_rss_bytes=40))

            def read():
                (root / "results.json").write_text(json.dumps(data))
                return search.qualify(args, root, exe)

            with patch.object(search, "run"), patch.object(search, "DRIVER", search.digest(script)):
                self.assertEqual(read()["prove_ns"], 5)
                for obj, key, bad in [(data, "status", "failed"), (trials[0], "backend", "metal"),
                                      (data["workload"], "sha256", "other"),
                                      (trials[1]["timing"], "prove_ns", 0),
                                      (trials[0], "proof_sha256", "other")]:
                    with patch.dict(obj, {key: bad}):
                        self.assertRaises(ValueError, read)
                verdict.write_text(json.dumps({"verified": False, "proof_sha256": h}))
                self.assertRaises(ValueError, read)
                verdict.write_text(json.dumps({"verified": True, "proof_sha256": h}))
                proof.write_text("changed")
                self.assertRaises(ValueError, read)


if __name__ == "__main__":
    unittest.main()
