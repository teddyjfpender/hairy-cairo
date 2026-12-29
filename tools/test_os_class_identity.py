"""Offline tests of the Sierra-to-CASM inventory. Add --oracle PATH for ABI text controls."""
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import os_class_identity as identity  # noqa: E402


def groups(row):
    return dict(EXTERNAL=[row], CONSTRUCTOR=[], L1_HANDLER=[])


def example():
    return dict(abi='[ {"name": "test"} ]', sierra_program=["0x1"], contract_class_version="0.1.0",
                entry_points_by_type=groups(dict(selector="0x011", function_idx=2)))


class Identity(unittest.TestCase):
    def setUp(self):
        self.source = example()
        self.casm = dict(bytecode=["0x3"], bytecode_segment_lengths=[0],
                         entry_points_by_type=groups(dict(selector="0x11", offset=0, builtins=[])))
        self.pinned = identity.corpus.class_table(self.casm)

    def test_fetch_at_height_preserves_abi(self):
        with tempfile.TemporaryDirectory() as tmp, patch.object(identity.corpus, "rpc", return_value=self.source) as rpc:
            for url in ("https://example.invalid", None):
                source = identity.get_source(Path(tmp), "0x4", 12, url)
                self.assertEqual(source["abi"].encode(), self.source["abi"].encode())
            rpc.assert_called_once_with("https://example.invalid", "starknet_getClass", [{"block_number": 12}, "0x4"])
        for invalid in ([], {}, None):
            with self.assertRaisesRegex(ValueError, "ABI text"):
                identity.selectors(dict(self.source, abi=invalid))

    def test_typed_entries(self):
        groups = self.source["entry_points_by_type"]
        self.assertEqual(identity.selectors(self.source), {(0, "0x11")})
        groups["EXTERNAL"].append(dict(selector="0x11", function_idx=5))
        with self.assertRaisesRegex(ValueError, "duplicate"):
            identity.selectors(self.source)
        groups["CONSTRUCTOR"].append(groups["EXTERNAL"].pop())
        with self.assertRaisesRegex(ValueError, "selector sets"):
            identity.check(None, "0x4", self.source, self.casm, self.pinned)
        groups["EXTERNAL"][0]["function_idx"] = True
        with self.assertRaisesRegex(ValueError, "function index"):
            identity.selectors(self.source)

    def test_digest_and_casm_binding(self):
        with patch.object(identity, "query", return_value="0x5") as query:
            with self.assertRaisesRegex(ValueError, "Sierra hash"):
                identity.check(None, "0x4", self.source, self.casm, self.pinned)
            query.assert_called_once_with(None, "class-hash", self.source)
        with self.assertRaisesRegex(ValueError, "CASM differs"):
            identity.check(None, "0x4", self.source, dict(self.casm, bytecode=["0x2"]), self.pinned)
        with patch.object(identity, "query", side_effect=["0x4", json.dumps({"poseidon": "0x2"})]):
            with self.assertRaisesRegex(ValueError, "missing compiled"):
                identity.check(None, "0x4", self.source, self.casm, self.pinned)

    def test_zero_segment_policy(self):
        self.assertNotIn("bytecode_segment_lengths", identity.compiled_input(self.casm))
        self.assertEqual(self.casm["bytecode_segment_lengths"], [0])
        self.casm["bytecode_segment_lengths"] = [1]
        self.assertEqual(identity.compiled_input(self.casm), self.casm)
        for lengths in ([0, 1], [2], [False]):
            with self.assertRaises(ValueError):
                identity.check(None, "0x4", self.source, dict(self.casm, bytecode_segment_lengths=lengths), self.pinned)

    def test_inventory_coverage(self):
        classes = {"0x4": self.pinned, "0x6": (True, None, {})}
        events = {1: [("0x4", 0, "0x11"), ("0x4", 0, "0x11"), ("0x6", 0, "0x1")]}
        results = {"0x4": dict(class_hash="0x4", entries={"EXTERNAL": 1}, sierra_words=1, casm_words=1)}
        summary = identity.summarize(classes, events, results)
        self.assertEqual(summary["matched_casm_nodes"], 2)
        self.assertEqual(summary["excluded_legacy_nodes"], 1)
        self.assertEqual(summary["distinct_rpc_entries"], 1)
        with self.assertRaisesRegex(ValueError, "incomplete"):
            identity.summarize(classes, events, {})


if "--oracle" in sys.argv:
    pos = sys.argv.index("--oracle")
    oracle = Path(sys.argv.pop(pos+1))
    sys.argv.pop(pos)

    class Native(unittest.TestCase):
        def test_abi_spaces_affect_hash(self):
            source = example()
            before = identity.query(oracle, "class-hash", source)
            source["abi"] = '[{"name":"test"}]'
            self.assertNotEqual(before, identity.query(oracle, "class-hash", source))


if __name__ == "__main__":
    unittest.main()
