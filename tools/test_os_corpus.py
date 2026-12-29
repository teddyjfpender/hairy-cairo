"""Offline checks on receipt coverage, legacy classes and the independent PIE comparison."""
import base64
import gzip
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import os_corpus as corpus  # noqa: E402


def event(children=None):
    return dict(entry_point_type="EXTERNAL", call_type="CALL", class_hash="0x11", entry_point_selector="0x21",
                contract_address="0x41", calls=children or [], is_reverted=False)


def run(block, trace):
    return corpus.block_observations(block, trace, 5, "0x12", set())


class Corpus(unittest.TestCase):
    def setUp(self):
        self.receipt = dict(transaction_hash="0x19", type="INVOKE", finality_status="ACCEPTED_ON_L1",
                            execution_status="SUCCEEDED")
        pair = dict(transaction=dict(type="INVOKE"), receipt=self.receipt)
        self.block = dict(parent_hash="0x12", block_number=5, starknet_version="0.14.4", transactions=[pair],
                          status="ACCEPTED_ON_L1", transaction_count=1)
        self.body = dict(type="INVOKE", execute_invocation=event([event()]), state_diff=dict(replaced_classes=[]))
        self.trace = [dict(transaction_hash="0x19", trace_root=self.body)]

    def test_pinned_to_core_output(self):
        pin = json.loads(corpus.PIN.read_bytes())
        header = [int(x, 16) for x in json.loads(corpus.BINDING.read_bytes())["output"][:7]]
        self.assertEqual(pin["core_output"], [hex(x) for x in header])
        self.assertEqual((pin["first"], pin["last"]), (header[2]+1, header[3]))
        self.assertEqual(header[6], int(json.loads(corpus.SNAPSHOT.read_bytes())["os"], 16))
        totals = pin["rpc_totals"]
        self.assertEqual(totals["blocks"], header[3] - header[2])
        self.assertEqual(totals["SUCCEEDED"] + totals["REVERTED"], totals["transactions"])
        classes = pin["rpc_classes"]
        self.assertEqual(classes["matched_legacy_nodes"] + classes["matched_casm_nodes"], totals["invocations"])
        self.assertNotIn("vm", pin)

    def test_reverts_do_not_inflate_executions(self):
        totals, _ = run(self.block, self.trace)
        self.assertEqual((totals["invocations"], totals["nested"]), (2, 1))
        self.body["execute_invocation"] = dict(revert_reason="reverted")
        with self.assertRaisesRegex(ValueError, "successful"):
            run(self.block, self.trace)
        self.receipt["execution_status"] = "REVERTED"
        totals, rows = run(self.block, self.trace)
        self.assertEqual((totals["revert_only"], totals["invocations"]), (1, 0))
        self.assertFalse(rows[0][-1])
        self.body["execute_invocation"].update(event())
        with self.assertRaisesRegex(ValueError, "revert-only"):
            run(self.block, self.trace)

    def test_block_and_receipt_binding(self):
        for key, value in [("parent_hash", "0x13"), ("block_number", 7), ("transaction_count", 0),
                           ("status", "PENDING"), ("starknet_version", "0.14.3")]:
            with self.assertRaises(ValueError):
                run({**self.block, key: value}, self.trace)
        for trace in [[], [{**self.trace[0], "transaction_hash": "0x77"}]]:
            with self.assertRaises(ValueError):
                run(self.block, trace)
        with self.assertRaisesRegex(ValueError, "repeated"):
            corpus.block_observations(self.block, self.trace, 5, "0x12", {"0x19"})

    def test_legacy_and_fallback(self):
        program = dict(data=["0x1", "0x2"], builtins=["pedersen"])
        wrapped = base64.b64encode(gzip.compress(corpus.canonical(program)))
        cases = dict(EXTERNAL=[dict(selector="0x0", offset="0x1")], L1_HANDLER=[], CONSTRUCTOR=[])
        legacy = dict(program=wrapped, entry_points_by_type=cases)
        old, _, table = corpus.class_table(dict(legacy=legacy))
        self.assertEqual(corpus.entry(table, old, 0, "0x9"), (1, ("pedersen",)))
        with self.assertRaisesRegex(ValueError, "missing"):
            corpus.entry(table, False, 0, "0x9")
        with self.assertRaisesRegex(ValueError, "fallback"):
            corpus.entry({(0, "0x2"): 1, **table}, True, 0, "0x9")

    def test_word_and_slot_binding(self):
        cases = dict(EXTERNAL=[dict(selector="0x21", offset=1, builtins=["pedersen", "poseidon"])],
                     L1_HANDLER=[], CONSTRUCTOR=[])
        casm = dict(bytecode=["0x17", "0x18"], entry_points_by_type=cases)
        classes = {"0x11": corpus.class_table(casm)}
        args = [{10: 23, 11: 24}, 17, False, 0, 33, 1, ("pedersen", "poseidon"), 10, 2]
        observer = corpus.CheckClass(classes)
        observer(*args)
        self.assertEqual(observer.calls, 1)
        for i, changed in [(0, {10: 23, 11: 25}), (1, 16), (2, True), (3, 2), (4, 31), (5, 0),
                           (6, ("poseidon", "pedersen")), (8, 1)]:
            with self.assertRaises(ValueError):
                corpus.CheckClass(classes)(*args[:i], changed, *args[i+1:])
        cases["EXTERNAL"].append(cases["EXTERNAL"][0])
        with self.assertRaisesRegex(ValueError, "duplicate"):
            corpus.class_table(casm)

    def test_input_plan_breaks_ties_by_height(self):
        entries = {6: [1, 2], 5: [1, 2], 7: [1, 2, 3]}
        roots = {4: "0xa", 5: "0xb", 6: "0xc", 7: "0xd"}
        self.assertEqual(corpus.bake_plan(entries, roots, 2), [
            dict(block=7, before="0xc", after="0xd", rpc_nodes=3),
            dict(block=5, before="0xa", after="0xb", rpc_nodes=2)])

    def test_deduplication_and_order(self):
        summary = dict(blocks=[5, 6], initial_root="0xa", final_root="0xc", calls=2, checks=20)
        identity = [((i, 0, 33, 1), "returned", (), ()) for i in (17, 18)]
        entries = {5: [("0x11", 0, "0x21")], 6: [("0x12", 0, "0x21")]}
        roots = {4: "0xa", 5: "0xb", 6: "0xc"}
        covered = set()
        corpus.account(summary, identity, roots, entries, covered)
        self.assertEqual(covered, {5, 6})
        with self.assertRaisesRegex(ValueError, "overlapping"):
            corpus.account(summary, identity, roots, entries, covered)
        with self.assertRaisesRegex(ValueError, "invocation"):
            corpus.account(summary, identity[::-1], roots, entries, set())
        with self.assertRaisesRegex(ValueError, "root"):
            corpus.account(dict(summary, final_root="0xb"), identity, roots, entries, set())


if __name__ == "__main__":
    unittest.main()
