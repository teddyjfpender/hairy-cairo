"""Offline tests for plan, generator and verification boundaries. No VM result is inferred."""
from contextlib import redirect_stderr, redirect_stdout
from io import StringIO
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
from types import SimpleNamespace
from threading import Event, current_thread
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import os_generate as driver  # noqa: E402
import os_snos as snos  # noqa: E402


class Preparation(unittest.TestCase):
    def test_prepared_tree_is_exact_and_not_overwritten(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)/"snos"
            files = {"a/b": (b"contents", True), "Cargo.lock": (b"locked", False)}
            snos.prepare(files, out)
            (out/"target").mkdir()
            (out/"target"/"build").write_bytes(b"generated")
            snos.check(files, out)
            with self.assertRaisesRegex(ValueError, "destination exists"):
                snos.prepare(files, out)
            (out/"a/b").chmod(0o644)
            with self.assertRaisesRegex(ValueError, "changed file"):
                snos.check(files, out)
            (out/"a/b").chmod(0o755)
            (out/"unknown").touch()
            with self.assertRaisesRegex(ValueError, "unexpected file"):
                snos.check(files, out)
            (out/"unknown").unlink()
            (out/"Cargo.lock").write_bytes(b"other")
            with self.assertRaisesRegex(ValueError, "changed file"):
                snos.check(files, out)
            (out/"Cargo.lock").unlink()
            with self.assertRaisesRegex(ValueError, "missing files"):
                snos.check(files, out)

    def test_sierra_adapter_refuses_unknown_source(self):
        with self.assertRaisesRegex(ValueError, "unexpected Sierra compiler source"):
            snos.sierra_110({snos.SIERRA: (b"untrusted", False)})
        code = b"        let extracted_program = cairo_lang_class\n"
        with patch.object(snos, "BEFORE", snos.digest(code)):
            with self.assertRaisesRegex(ValueError, "unexpected compiler adapter"):
                snos.sierra_110({snos.SIERRA: (code, False)})

    def test_wrong_checkout_refused_before_export(self):
        with patch.object(snos.subprocess, "check_output", return_value="other") as git:
            with self.assertRaisesRegex(ValueError, "SNOS tree"):
                snos.sources(Path("."))
            self.assertEqual(git.call_count, 1)


class Generation(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.base = Path(tmp.name)
        pin = self.base / "generator"
        pin.write_bytes(b"unit test digest input")
        self.args = SimpleNamespace(dispatch={}, out=self.base, generator=pin, generator_sha256=driver.evidence.digest(pin),
                                    runner=self.base / "runner", require_complete=False,
                                    starknet="https://example.invalid/rpc/v0_10", eth="https://example.invalid")
        self.row = dict(block=12, before="0x1", after="0x2", rpc_nodes=1)

    def test_independent_ranges(self):
        rows = ["first", "second", "third"]
        self.assertEqual(driver.select(rows, 1, 1), rows[:1])
        self.assertEqual(driver.select(rows, 2, 2), rows[1:])
        self.assertEqual(driver.select(rows, 3, 1), rows[-1:])
        for start, count in [(0, 1), (-1, 1), (1, 0), (1, -1), (2, 3), (4, 1)]:
            with self.assertRaisesRegex(ValueError, "outside plan"):
                driver.select(rows, start, count)

    def test_targeted_inputs_only_from_checked_plan(self):
        rows = [dict(block=n) for n in (8, 4, 6)]
        self.assertEqual(driver.select(rows, blocks=[6, 8]), [rows[2], rows[0]])
        for blocks in ([], [7], [8, 6, 6], [8, 7]):
            with self.assertRaises(driver.DriverError):
                driver.select(rows, blocks=blocks)
        with self.assertRaisesRegex(driver.DriverError, "blocks or a range"):
            driver.select(rows, count=2, blocks=[6])

    def test_plan_checked_before_generation(self):
        c = driver.corpus
        roots, entries = {11: "0x1", 12: "0x2"}, {12: [("0x4",)]}
        path = self.base / "plan"
        plan = dict(profile="RPC candidates only", os=hex(int(json.loads(c.SNAPSHOT.read_text())["os"], 16)),
                    inputs=[self.row])
        with patch.object(c, "inventory", return_value=(json.loads(c.PIN.read_text()), roots, entries)), \
                patch.object(c, "read_classes", return_value={}), patch.object(c, "class_inventory", return_value={}):
            path.write_text(json.dumps(plan))
            self.assertEqual(driver.checked_plan(self.base, path)[0], [self.row])
            for edit in (dict(os="0x123"), dict(inputs=[]), dict(inputs=[dict(self.row, block=13)]),
                         dict(inputs=[dict(self.row, rpc_nodes=True)]), dict(inputs=[dict(self.row, after="0xff")])):
                path.write_text(json.dumps({**plan, **edit}))
                with self.assertRaisesRegex(ValueError, "plan differs"):
                    driver.checked_plan(self.base, path)

    def test_endpoint_policy(self):
        for url in ("https://user:pass@host", "https://host/?key=secret", "http://host", ""):
            with patch.dict(os.environ, SNOS_RPC_URL=url), self.assertRaises(ValueError):
                driver.endpoint("SNOS_RPC_URL")
        with patch.dict(os.environ, SNOS_RPC_URL="http://127.0.0.1:9545"):
            self.assertEqual(driver.endpoint("SNOS_RPC_URL"), "http://127.0.0.1:9545")
            self.assertNotIn("SNOS_RPC_URL", os.environ)

    def test_generator_deadline_never_publishes_partial_output(self):
        self.args.generator_timeout = 17

        def stall(command, **options):
            self.assertEqual(options["timeout"], 17)
            command[-1].write_bytes(b"partial")
            raise subprocess.TimeoutExpired("sensitive upstream command", options["timeout"])

        with patch.object(subprocess, "run", side_effect=stall), patch.object(driver, "verify") as verify:
            with self.assertRaisesRegex(driver.DriverError, "^generator timed out at block 12$"):
                driver.process(self.args, self.row, {}, {}, {})
            verify.assert_not_called()
        self.assertEqual(set(self.base.iterdir()), {self.args.generator})

    def test_generator_deadline_rejected_before_spawn(self):
        with patch.object(subprocess, "run") as run:
            for timeout in (0, -1):
                self.args.generator_timeout = timeout
                with self.assertRaisesRegex(driver.DriverError, "timeout must be positive"):
                    driver.generate(self.args, 12, self.base / "pie.zip")
            run.assert_not_called()

    def test_digest_flags_and_missing_output(self):
        path = self.base / "pie.zip"
        with patch.object(subprocess, "run", return_value=SimpleNamespace(returncode=0)) as run, \
                patch.dict(os.environ, SNOS_IS_L3="true", HC_ETH_RPC_URL="secret"):
            with self.assertRaisesRegex(ValueError, "no archive"):
                driver.generate(self.args, 12, path)
            self.assertEqual(run.call_args.args[0], [self.args.generator, "--chain", "mainnet", "--blocks",
                                                      "12", "--layout", "all_cairo", "--output", path])
            kwargs = run.call_args.kwargs
            self.assertEqual(kwargs["env"]["SNOS_RPC_URL"], self.args.starknet)
            self.assertFalse({"HC_ETH_RPC_URL", "SNOS_IS_L3"} & kwargs["env"].keys())
            self.assertEqual((kwargs["stdout"], kwargs["stderr"]), (subprocess.DEVNULL, subprocess.DEVNULL))
            self.args.generator.write_bytes(b"changed")
            with self.assertRaisesRegex(ValueError, "generator digest"):
                driver.generate(self.args, 12, path)
            run.assert_called_once()

    def test_network_route_without_proxy_credentials(self):
        proxy = "http://127.0.0.1:3128"
        route = {"HTTPS_PROXY": proxy, "no_proxy": "localhost",
                 "ALL_PROXY": "socks5h://localhost:1080", "SNOS_IS_L3": "true"}
        with patch.dict(os.environ, route, clear=True), \
                patch.object(subprocess, "run", return_value=SimpleNamespace(returncode=1)) as run:
            with self.assertRaisesRegex(driver.DriverError, "generator failed"):
                driver.generate(self.args, 12, self.base/"pie.zip")
            env = run.call_args.kwargs["env"]
            self.assertEqual(env["HTTPS_PROXY"], proxy)
            self.assertEqual(env["ALL_PROXY"], "socks5h://localhost:1080")
            self.assertEqual(env["no_proxy"], "localhost")
            self.assertNotIn("SNOS_IS_L3", env)
            for bad in ("http://user:password@host", "https://host/token", "https://host?key=value"):
                os.environ["https_proxy"] = bad
                with self.assertRaisesRegex(driver.DriverError, "credential-free proxy"):
                    driver.generate(self.args, 12, self.base/"pie.zip")
            run.assert_called_once()

    def test_oracle_is_explicit_and_rechecked(self):
        path = self.base / "pie.zip"
        oracle = self.base / "oracle"
        oracle.write_bytes(b"expected oracle")
        with patch.object(subprocess, "run", return_value=SimpleNamespace(returncode=0)) as run, \
                patch.dict(os.environ, HC_SNOS_ORACLE="untrusted"):
            with self.assertRaisesRegex(ValueError, "no archive"):
                driver.generate(self.args, 12, path)
            self.assertNotIn("HC_SNOS_ORACLE", run.call_args.kwargs["env"])
            self.args.oracle, self.args.oracle_sha256 = oracle, driver.evidence.digest(oracle)

            def changed(*args, **kwargs):
                self.assertEqual(kwargs["env"]["HC_SNOS_ORACLE"], str(oracle))
                path.write_bytes(b"PIE")
                oracle.write_bytes(b"other")
                return SimpleNamespace(returncode=0)

            run.side_effect = changed
            with self.assertRaisesRegex(ValueError, "hc-oracle changed"):
                driver.generate(self.args, 12, path)
            with self.assertRaisesRegex(ValueError, "hc-oracle digest"):
                driver.generate(self.args, 12, path)
            self.assertEqual(run.call_count, 2)

    def test_wrong_block_or_missing_callback_is_rejected(self):
        def mismatch(run, check):
            self.assertTrue(run.lean and run.action == "verify" and not run.historical)
            check({"blocks": [12, 13]}, [])

        for fn, reason in [(mismatch, "wrong singleton"), (lambda *_: {}, "missing execution")]:
            with patch.object(driver.evidence, "run", side_effect=fn), self.assertRaisesRegex(ValueError, reason):
                driver.verify(self.args, self.row, self.base / "pie.zip", {}, {}, {})

    def run_plan(self, jobs, blocks, write, verify, keep=False):
        self.args.jobs, self.args.keep_going = jobs, keep
        rows = [dict(self.row, block=n) for n in blocks]
        self.output, self.errors = StringIO(), StringIO()
        with redirect_stdout(self.output), redirect_stderr(self.errors), \
                patch.object(driver, "generate", side_effect=write), patch.object(driver, "verify", side_effect=verify):
            driver.execute(self.args, rows, {}, {}, {})

    def test_concurrent_generators_publish_only_verified_rows_in_order(self):
        second, order, caller = Event(), [], current_thread()

        def write(args, block, path):
            if block == 12:
                self.assertTrue(second.wait(10))
            path.write_bytes(bytes([block]))
            if block == 13:
                second.set()

        def verify(args, row, path, *_):
            self.assertIs(current_thread(), caller)
            self.assertEqual(path.read_bytes(), bytes([row["block"]]))
            order.append(row["block"])
            return dict(archive=dict(sha256=driver.evidence.digest(path)), replay=dict(calls=1))

        self.run_plan(2, [12, 13, 14], write, verify)
        self.assertEqual(order, [12, 13, 14])
        self.assertFalse(list(self.base.glob(".pending-*")))
        order.clear()
        self.run_plan(3, [14, 12, 13], lambda *_: self.fail("reran generator"), verify)
        self.assertEqual(order, [14, 12, 13])

    def test_keep_going_remembers_generation_and_replay_errors(self):
        def write(args, block, path):
            path.write_bytes(bytes([block]))
            if block == 12:
                raise RuntimeError("private endpoint")

        def verify(args, row, path, *_):
            if row["block"] == 13:
                raise ValueError("private verifier detail")
            return dict(archive=dict(sha256=driver.evidence.digest(path)), replay=dict(calls=1))

        with self.assertRaisesRegex(RuntimeError, "private endpoint"):
            self.run_plan(2, [12, 14], write, verify)
        self.assertFalse((self.base/"14").exists())
        self.assertFalse(list(self.base.glob(".pending-*")))
        with self.assertRaisesRegex(driver.DriverError, "Unverified blocks: 12, 13"):
            self.run_plan(2, [12, 13, 14], write, verify, True)
        self.assertNotIn("private", self.errors.getvalue() + self.output.getvalue())
        self.assertFalse((self.base/"12").exists() or (self.base/"13").exists())
        self.assertTrue((self.base/"14"/"evidence.json").is_file())
        self.assertFalse(list(self.base.glob(".pending-*")))

    def test_invalid_work_and_generation_race(self):
        def race(args, block, path):
            (self.base / str(block)).mkdir()
            path.write_bytes(b"staged")

        with self.assertRaisesRegex(driver.DriverError, "duplicate"):
            self.run_plan(2, [12, 12], race, None)
        with self.assertRaisesRegex(driver.DriverError, "positive"):
            self.run_plan(0, [12], race, None)
        with self.assertRaisesRegex(driver.DriverError, "appeared during generation"):
            self.run_plan(2, [12], race, None)
        self.assertFalse(list((self.base / "12").iterdir()))
        self.assertFalse(list(self.base.glob(".pending-*")))

    def test_staging_and_reverification(self):
        target = self.base / "12"
        pie = target / "pie.zip"

        def write(args, block, path):
            path.write_bytes(b"staging sentinel")

        def accepted(args, row, path, *_):
            return {"archive": {"sha256": driver.evidence.digest(path)}}

        with patch.object(driver, "generate", side_effect=write) as generate, patch.object(driver, "verify") as verify:
            verify.side_effect = ValueError("validation failed")
            with self.assertRaisesRegex(ValueError, "validation failed"):
                driver.process(self.args, self.row, {}, {}, {})
            self.assertFalse(target.exists())
            self.assertFalse(list(self.base.glob(".pending-*")))
            verify.side_effect = accepted
            driver.process(self.args, self.row, {}, {}, {})
            self.assertTrue(pie.is_file())
            self.assertNotIn(self.args.starknet, (target / "evidence.json").read_text())
            driver.process(self.args, self.row, {}, {}, {})
            verify.side_effect = lambda *args: dict(accepted(*args), extra="new field")
            with self.assertRaisesRegex(ValueError, "fresh evidence"):
                driver.process(self.args, self.row, {}, {}, {})
            verify.side_effect = ValueError("resume checked")
            with self.assertRaisesRegex(ValueError, "resume checked"):
                driver.process(self.args, self.row, {}, {}, {})
            with patch.object(self.args, "require_complete", True), self.assertRaisesRegex(ValueError, "binding"):
                driver.process(self.args, self.row, {}, {}, {})
            pie.write_bytes(b"modified")
            with self.assertRaisesRegex(ValueError, "binding differs"):
                driver.process(self.args, self.row, {}, {}, {})
            self.assertEqual((generate.call_count, verify.call_count), (2, 5))


if __name__ == "__main__":
    unittest.main()
