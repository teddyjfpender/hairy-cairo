"""Offline tests of the December qualification flow. Mock replays give no VM evidence."""
import contextlib
import io
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import os_qualify as qualify  # noqa: E402


class Qualification(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.cache = Path(tmp.name)
        for folder in ("proofs", "sierra", "address-proofs", "updates", "trie"):
            (self.cache / folder).mkdir()
        for name in ("oracle", "runner", "pie.zip", "0x4.json.gz"):
            (self.cache / name).write_text(name)
        for version in qualify.state.ARCHIVED:
            (self.cache / ("starknet-sierra-compile-" + version)).write_text(version)
        self.base = ["--cache", tmp.name, "--oracle", str(self.cache / "oracle"), "--archived-compilers", tmp.name]
        self.live = ["--runner", str(self.cache / "runner"), "--eth", "https://eth.invalid",
                     "--starknet", "https://rpc.invalid", "--pie", str(self.cache / "pie.zip")]
        self.classes = {"0x4": (False, qualify.corpus.Code("digest", 2, ()), {(0, "0x8"): (0, ())})}
        self.entries = {12: [("0x4", 0, "0x8", "execute_invocation", "CALL", 0, False, "0x5")]}
        self.checked = (12, self.classes, self.entries)
        self.roots = {11: dict(state=1, block_hash="0x3"), 12: dict(state=2, block_hash="0x4")}
        config = int(json.loads(qualify.corpus.BINDING.read_bytes())["output"][7], 16)
        self.header = [1, 2, 11, 12, 3, 4, 0, config, 0, 1]
        self.contexts = {12: [qualify.dispatch.Call(9, 0, 5, (0, "args"), (0, "results"))]}

    def test_modes_cannot_be_mixed_or_inferred(self):
        for flags in ([], ["--checkpoint", "--bracket-route"], ["--checkpoint", *self.live], ["--checkpoint", "--eth", "url"],
                      ["--checkpoint", "--require-complete"], ["--pie", "pie.zip"], self.live[2:]):
            with self.subTest(flags=flags), contextlib.redirect_stderr(io.StringIO()), self.assertRaises(SystemExit):
                qualify.parse(self.base + flags)
        self.assertTrue(qualify.parse(self.base + ["--checkpoint"]).checkpoint)
        self.assertFalse(qualify.parse(self.base + self.live).checkpoint)

    def test_changed_inputs_and_new_files(self):
        args = qualify.parse(self.base + self.live)
        for name in ("runner", "oracle", "0x4.json.gz", "pie.zip", "starknet-sierra-compile-2.6.0"):
            frozen = qualify.Inputs(args)
            path = self.cache / name
            path.write_bytes(b"x" * path.stat().st_size)
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "input"):
                frozen.check(rehash=True)
        frozen = qualify.Inputs(args)
        (args.updates / "header-1.json").touch()
        with self.assertRaisesRegex(ValueError, "input set"):
            frozen.check()

    def test_reject_links_and_aliased_caches(self):
        args = qualify.parse(self.base + ["--checkpoint"])
        args.sierra = args.cache
        with self.assertRaisesRegex(ValueError, "reused"):
            qualify.Inputs(args)
        args.sierra = args.cache / "sierra"
        (args.sierra / "0x1.json.gz").symlink_to(args.cache / "0x4.json.gz")
        with self.assertRaisesRegex(ValueError, "regular"):
            qualify.Inputs(args)

    def test_matching_state_removes_only_disputed_head(self):
        original = dict(self.classes)
        original["s"] = False, qualify.corpus.Code("digest", 2, ((0, 2, 1),)), {}
        original["m"] = False, qualify.corpus.Code("digest", 2, ((0, 1, 1), (1, 1, 2))), {}
        original["old"] = True, qualify.corpus.Code("digest", 3, ()), {}
        selected = {k: dict(representation="inventory") for k in ("0x4", "s", "m")}
        with self.assertRaisesRegex(ValueError, "segmentation"):
            qualify.vm_classes(original, selected)
        selected["s"]["representation"] = "rebuilt_leaf"
        out = qualify.vm_classes(original, selected)
        self.assertEqual((out["s"][1].heads, original["s"][1].heads), ((), ((0, 2, 1),)))
        for k in ("0x4", "old", "m"):
            self.assertEqual(out[k], original[k])
        del selected["s"]
        with self.assertRaisesRegex(ValueError, "class set"):
            qualify.vm_classes(original, selected)

    def test_fresh_identity_and_rebuild_share_the_same_source(self):
        args = qualify.parse(self.base + ["--checkpoint"])
        args.archived_compilers, args.addresses, args.rebuild_all = None, None, True
        state, identity = qualify.state, qualify.identity
        roots = {11: {}, 12: dict(classes_tree_root="0x5")}
        casm, source = {"compiler_version": "2.6.0"}, {"abi": "[]"}
        data = dict(class_hash="0x4", compiled={"blake2s": "0x7"}, entries={}, casm_words=2, sierra_words=3)
        digest = identity.summarize(self.classes, self.entries, {"0x4": data})["results_sha256"]
        with contextlib.ExitStack() as stack:
            cairo = json.loads(qualify.corpus.SNAPSHOT.read_text())["cairo_lang"]
            stack.enter_context(patch.object(state, "version", return_value=cairo))
            stack.enter_context(patch.object(state.subprocess, "check_output", return_value=identity.VERSION))
            stack.enter_context(patch.object(state, "class_leaves", return_value={"0x4": 9}))
            stack.enter_context(patch.object(state, "choose", return_value=dict(representation="inventory")))
            stack.enter_context(patch.object(identity, "read", side_effect=[casm, source, casm, source]))
            stack.enter_context(patch.object(identity, "RESULTS_SHA256", digest))
            checked = stack.enter_context(patch.object(identity, "check", return_value=data))
            compiled = stack.enter_context(patch.object(state, "recompile"))
            result = state.verify_classes(args, self.checked, roots)
            self.assertEqual(result["inventory"]["results_sha256"], digest)
            self.assertIs(checked.call_args.args[2], source)
            self.assertIs(compiled.call_args.args[1], source)
            checked.return_value = dict(data, sierra_words=4)
            with self.assertRaisesRegex(ValueError, "identity digest"):
                state.verify_classes(args, self.checked, roots)

    def public_stages(self):
        stack = contextlib.ExitStack()
        self.addCleanup(stack.close)
        self.inventory = stack.enter_context(patch.object(qualify.identity, "checked_inventory", return_value=self.checked))
        stack.enter_context(patch.object(qualify.dispatch, "inventory", return_value=self.contexts))
        stack.enter_context(patch.object(qualify.state, "boundaries", return_value=self.roots))
        stack.enter_context(patch.object(qualify.state, "global_root", side_effect=lambda x: x["state"]))
        self.blocks = stack.enter_context(patch.object(qualify.blocks, "verify", return_value={"blocks": 1}))
        self.compress = stack.enter_context(patch.object(qualify.updates, "pedersen"))
        self.transition = stack.enter_context(patch.object(qualify.updates, "transition", return_value={"blocks": 1}))
        result = dict(summary={}, inventory={}, classes={"0x4": dict(representation="inventory")})
        self.classes_check = stack.enter_context(patch.object(qualify.state, "verify_classes", return_value=result))
        self.legacy = stack.enter_context(patch.object(qualify.state, "verify_legacy", return_value=0))
        self.addresses = stack.enter_context(patch.object(qualify.state, "verify_addresses", return_value={}))
        self.replay = stack.enter_context(patch.object(qualify.evidence, "run"))

    def test_checkpoint_reuses_inventory_and_reads_no_saved_report(self):
        self.public_stages()
        (self.cache / "proofs" / "identity.json").write_text("invalid")
        report = self.cache / "result.json"
        with contextlib.redirect_stdout(io.StringIO()):
            self.assertEqual(qualify.main(self.base + ["--checkpoint", "--report", str(report)]), 0)
        data = json.loads(report.read_text())
        self.assertEqual(data["status"], "public_checkpoint")
        self.assertFalse(data["vm_qualified"])
        self.assertEqual(data["owner_review"], "open")
        self.assertEqual(data["modular_contract_coverage"], "excluded")
        for gate in ("verified_pies", "volume", "branches"):
            self.assertEqual(data["gates"][gate], "not_run")
        self.inventory.assert_called_once_with(self.cache)
        self.assertIs(self.blocks.call_args.kwargs["checked"], self.checked)
        args, checked, roots = self.classes_check.call_args.args
        self.assertIs(checked, self.checked)
        self.assertIs(roots, self.roots)
        self.assertTrue(args.rebuild_all and args.archived_compilers)
        self.assertIsNone(args.starknet)
        self.addresses.assert_called_once_with(self.cache/"address-proofs", self.entries, self.classes,
                                               self.roots, None, compress=self.compress.return_value)
        self.assertIsNone(self.blocks.call_args.kwargs["txs_out"])
        self.assertIs(self.blocks.call_args.kwargs["diffs_out"], self.transition.call_args.args[2])
        self.assertIs(self.transition.call_args.args[1], self.roots)
        self.legacy.assert_called_once_with(self.cache, self.classes)
        self.replay.assert_not_called()
        with contextlib.redirect_stderr(io.StringIO()), self.assertRaises(SystemExit):
            qualify.parse(self.base + ["--checkpoint", "--report", str(report)])

    def test_input_change_during_public_stage_stops_before_vm(self):
        self.public_stages()
        self.blocks.side_effect = lambda *a, **kw: (self.cache/"0x4.json.gz").write_bytes(b"changed")
        data = qualify.run(qualify.parse(self.base + self.live))
        self.assertEqual(data["gates"]["commitments"], "failed")
        self.assertEqual(data["gates"]["unchanged"], "failed")
        self.assertEqual(data["error"]["kind"], "InputsChanged")
        self.assertFalse(data["vm_qualified"])
        self.classes_check.assert_not_called()
        self.replay.assert_not_called()

    def test_invalid_state_transition_fails_both_modes(self):
        self.public_stages()
        self.transition.side_effect = ValueError("incorrect contracts root")
        for mode in (["--checkpoint"], self.live):
            data = qualify.run(qualify.parse(self.base + mode))
            self.assertEqual(data["gates"]["state_updates"], "failed")
            self.assertFalse(data["vm_qualified"])
        self.classes_check.assert_not_called()
        self.replay.assert_not_called()

    def test_failure_is_json_without_endpoint_error(self):
        self.public_stages()
        self.addresses.side_effect = ValueError("https://endpoint.invalid/private")
        with contextlib.redirect_stdout(io.StringIO()) as out:
            self.assertEqual(qualify.main(self.base + self.live), 1)
        self.assertNotIn("endpoint", out.getvalue())
        self.assertEqual(json.loads(out.getvalue())["error"], dict(stage="addresses", kind="ValueError"))
        self.replay.assert_not_called()

    def test_direct_output_checks_each_boundary_and_config(self):
        with patch.object(qualify.state, "global_root", side_effect=lambda x: x["state"]):
            result = qualify.checked_header(self.header, [12, 12], self.roots)
            self.assertEqual(result, {11: "0x1", 12: "0x2"})
            for i in range(10):
                changed = self.header.copy()
                changed[i] += 2
                with self.subTest(index=i), self.assertRaises(ValueError):
                    qualify.checked_header(changed, [12, 12], self.roots)

    def simulated(self, job, callback, bracket=False):
        self.assertTrue(job.action == "verify" and job.lean and not job.historical)
        self.assertEqual(job.finalized, not bracket)
        self.assertEqual(job.eth, [] if bracket else ["https://eth.invalid"])
        self.assertEqual(job.starknet, "https://rpc.invalid")
        observer = job.observe_class
        self.assertIs(observer.transactions, self.blocks.call_args.kwargs["txs_out"])
        self.assertIs(observer.entries, self.entries)
        observer.header = self.header
        observer.bounds = [(0, 0, 1)]
        observer.calls = 1
        observer.tx_info_frames = 1
        observer.actual = self.contexts[12]
        snapshot = json.loads(qualify.corpus.SNAPSHOT.read_text())
        summary = dict(steps=10, lean_steps=10, blocks=[12, 12], initial_root="0x1", final_root="0x2",
                       calls=1, checks=len(qualify.corpus.replay.WIDTH), outcomes={"returned": 1},
                       contract_syscalls=0, library_syscalls=0, deployments=0, replacements=0, program_hash=snapshot["os"])
        callback(summary, [((4, 0, 8, 0), "returned", (), ())])
        return dict(replay=summary, snapshot=snapshot, archive=dict(sha256=qualify.evidence.digest(job.pie)),
                    runner_sha256=qualify.evidence.digest(job.runner))

    def bracket(self, height=14, old_hash=None, fail=False):
        events = []
        first = "0x" + "a" * 64
        last = "0x" + "b" * 64

        def execute(job, callback=None):
            events.append(job.action)
            if callback:
                return self.simulated(job, callback, bracket=True)
            self.assertTrue(job.finalized and job.pie is None)
            self.assertEqual(job.eth, ["https://eth.invalid"])
            if len(events) == 1:
                head = dict(height=13, hash=first)
            elif fail:
                raise ValueError("private endpoint")
            else:
                head = dict(height=height, hash=last)
            row = dict(archive={}, finalized=head, route=dict(head=head))
            return dict(snapshot=json.loads(qualify.corpus.SNAPSHOT.read_text()), core_checks=[row])

        self.replay.side_effect = execute
        past = dict(number="0xd", hash=old_hash or first)
        with patch.object(qualify.evidence.snapshot, "rpc", return_value=past) as rpc:
            data = qualify.run(qualify.parse(self.base + ["--bracket-route"] + self.live))
            self.assertEqual(events, ["inspect", "verify", "inspect"])
            if height > 13 and not fail:
                rpc.assert_called_with("https://eth.invalid", "eth_getBlockByNumber", ["0xd", False])
        return data

    def test_bracket_checks_canonical_opening_and_closing_heads(self):
        self.public_stages()
        data = self.bracket()
        self.assertEqual(data["gates"]["verified_pies"], "passed")
        self.assertEqual(data["route"]["after"][0]["route"]["head"]["height"], 14)
        self.assertEqual(data["gates"]["volume"], "failed")

    def test_invalid_closing_route_cannot_qualify(self):
        self.public_stages()
        for options in (dict(height=12), dict(height=13), dict(old_hash="0x" + "0"*64), dict(fail=True)):
            with self.subTest(options=options):
                data = self.bracket(**options)
                self.assertEqual(data["gates"]["verified_pies"], "failed")
                self.assertFalse(data["vm_qualified"])
                self.assertNotIn("vm", data)
                self.assertNotIn("after", data["route"])
                self.assertNotIn("private endpoint", json.dumps(data))

    def test_one_fresh_replay_does_not_meet_either_threshold(self):
        self.public_stages()
        self.replay.side_effect = self.simulated
        data = qualify.run(qualify.parse(self.base + self.live))
        self.assertEqual(data["gates"]["verified_pies"], "passed")
        self.assertEqual(data["gates"]["branches"], "failed")
        self.assertEqual(data["gates"]["volume"], "failed")
        self.assertEqual(data["status"], "failed")
        self.assertEqual(data["vm"]["totals"]["calls"], 1)
        self.assertEqual(data["vm"]["totals"]["tx_info_frames"], 1)
        self.assertEqual(data["evidence"][0]["replay"]["dispatch"]["calls"], 1)
        self.replay.assert_called_once()

    def test_overlap_missing_callback_or_replaced_archive(self):
        self.public_stages()
        self.replay.side_effect = self.simulated
        data = qualify.run(qualify.parse(self.base + self.live + [self.live[-1]]))
        self.assertEqual(data["gates"]["verified_pies"], "failed")
        self.assertNotIn("vm", data)

        def wrong(job, callback):
            row = self.simulated(job, callback)
            row["archive"]["sha256"] = "replacement"
            return row

        def missing_frame(job, callback):
            row = self.simulated(job, callback)
            job.observe_class.tx_info_frames = 0
            return row

        for implementation in (wrong, missing_frame, lambda *_: {"replay": {}}):
            self.replay.side_effect = implementation
            data = qualify.run(qualify.parse(self.base + self.live))
            self.assertEqual(data["gates"]["verified_pies"], "failed")
            self.assertEqual(data["gates"]["volume"], "not_run")

    def test_branch_and_volume_are_independent(self):
        row = dict(calls=10_000, steps=25_000, checks=100_000, contract_syscalls=1, library_syscalls=1,
                   deployments=1, replacements=1, outcomes=dict(returned=1, failed=1, legacy=1, no_slots=1))
        for blocks, calls, replacements, volume, branches in ((99, 10_000, 1, False, True),
                                                               (100, 9999, 1, False, True),
                                                               (100, 10_000, 0, True, False),
                                                               (100, 10_000, 1, True, True)):
            sample = dict(row, calls=calls, tx_info_frames=calls, replacements=replacements)
            data = qualify.measure([dict(replay=sample)], set(range(blocks)))
            self.assertEqual((data["volume"], data["branches"]), (volume, branches))
            self.assertEqual(data["remaining"], dict(blocks=100-blocks, calls=10_000-calls,
                                                     cases=[] if branches else ["replacements"]))

    def test_reported_deficits_are_independent_and_never_negative(self):
        row = dict(calls=11_000, tx_info_frames=11_000, steps=500_000, checks=110_000,
                   contract_syscalls=2, library_syscalls=1, deployments=1, replacements=0,
                   outcomes=dict(returned=10_997, legacy=3, no_slots=0))
        need = qualify.measure([dict(replay=row)], set(range(150)))["remaining"]
        self.assertEqual(need, dict(blocks=0, calls=0, cases=["failed", "no_slots", "replacements"]))
        empty = qualify.measure([], set())["remaining"]
        self.assertEqual((empty["blocks"], empty["calls"]), (100, 10_000))
        self.assertEqual(len(empty["cases"]), 8)


if __name__ == "__main__":
    unittest.main()
