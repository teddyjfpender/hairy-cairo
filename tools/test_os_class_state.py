"""Offline checks for the December class proof. Real hashes use the pinned OS environment."""
import base64
import gzip
from importlib.util import find_spec
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import os_class_state as state  # noqa: E402


def mock_hash(x, y):
    # Fixed labels, only for the synthetic two-path tree.
    return {(1, 3): 20, (2, 7): 25, (270, 275): 42}.get((x, y), 0)


class Paths(unittest.TestCase):
    def setUp(self):
        self.left, self.right = "0x3", hex((1 << 250) + 7)
        self.nodes = [
            dict(node_hash=hex(270), node=dict(length=250, child="0x1", path="0x3")),
            dict(node_hash=hex(42), node=dict(left=hex(270), right=hex(275))),
            dict(node_hash=hex(275), node=dict(length=250, child="0x2", path="0x7")),
        ]

    def test_directions_prefix_and_absence(self):
        keys = [self.right, self.left, "0x4"]
        self.assertEqual(state.paths(self.nodes, 42, keys, mock_hash),
                         {self.left: 1, self.right: 2, "0x4": None})

    def test_fail_closed(self):
        keys = [self.left, self.right]
        for records, root, query, reason in [
                (self.nodes[1:], 42, keys, "incomplete"),
                (self.nodes, 41, keys, "incomplete"),
                (self.nodes * 2, 42, keys, "duplicate"),
                (self.nodes, 42, keys * 2, "duplicate"),
                (self.nodes, 42, keys[:1], "unused"),
                (self.nodes, 42, [hex(1 << 251)], "u251")]:
            with self.subTest(reason=reason), self.assertRaisesRegex(ValueError, reason):
                state.paths(records, root, query, mock_hash)

    def test_invalid_edge(self):
        for field, value in [("length", False), ("length", 0), ("length", 252),
                             ("path", hex(1 << 250)), ("child", "0x0"), ("child", "0x5")]:
            node = dict(self.nodes[0]["node"], **{field: value})
            records = [dict(self.nodes[0], node=node)] + self.nodes[1:]
            with self.subTest(field=field, value=value), self.assertRaisesRegex(ValueError, "Patricia"):
                state.paths(records, 42, [self.left, self.right], mock_hash)
        self.nodes[0]["node"]["length"] = 251
        self.nodes[0]["node_hash"] = hex(271)
        self.nodes[1]["node"]["left"] = hex(271)
        with self.assertRaisesRegex(ValueError, "remaining"):
            state.paths(self.nodes, 42, [self.left], lambda x, y: 42 if x == 271 else mock_hash(x, y))

    def test_address_membership_and_absence(self):
        roots = dict(contracts_tree_root=hex(42))
        deployed = dict(class_hash="0x8", storage_root="0x5", nonce="0x6")
        empty = dict(class_hash="0x0", storage_root="0x0", nonce="0x0")
        contracts = dict(nodes=self.nodes, contract_leaves_data=[deployed, empty])
        proof = dict(global_roots=roots, contracts_proof=contracts)
        missing = hex((1 << 250) + 8)

        def check():
            pairs = {(8, 5): 43, (43, 6): 48, (48, 0): 1}
            return state.address_leaves(roots, proof, [self.left, missing],
                                        lambda x, y: pairs.get((x, y), mock_hash(x, y)))

        self.assertEqual(check(), {self.left: "0x8", missing: None})
        for field in deployed:
            old = deployed[field]
            deployed[field] = "0x7"
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, "contract leaf"):
                check()
            deployed[field] = old
        empty["nonce"] = "0x1"
        with self.assertRaisesRegex(ValueError, "absent"):
            check()
        contracts["contract_leaves_data"].pop()
        with self.assertRaisesRegex(ValueError, "incomplete"):
            check()

    def test_pre_and_post_class_selection(self):
        rows = {10: [("0x7", 0, 0, 0, "CALL", 0, False, "0x1"),
                     ("0xb", 2, 0, 0, "CALL", 0, False, "0x2"),
                     ("0x8", 0, 0, 0, "DELEGATE", 1, False, "0x1")],
                11: [("0x7", 0, 0, 0, "CALL", 0, False, "0x1")]}
        classes = {"0x7": (False,), "0x8": (False,), "0xb": (True,)}
        self.assertEqual(list(state.address_jobs(rows)), [
            (9, 0, ["0x1", "0x2"]), (10, 0, ["0x1", "0x2"]), (11, 0, ["0x1"])])
        mapping = {9: {"0x1": "0x7", "0x2": None}, 10: {"0x1": "0x7", "0x2": "0xb"}, 11: {"0x1": "0x7"}}
        self.assertEqual(state.count_links(rows, classes, mapping), dict(
            addresses=2, address_blocks=3, new_addresses=1, new_constructors=1, sierra_stable=2,
            legacy_new=1, sierra_delegate_excluded=1))
        for n, reason in [(9, "pre-block"), (10, "post-block"), (11, "post-block")]:
            with self.subTest(n=n), self.assertRaisesRegex(ValueError, reason):
                state.count_links(rows, classes, {**mapping, n: {**mapping[n], "0x1": "0x8"}})

    def test_modular_declarations_keep_unobserved_entries(self):
        table = {(0, "0x1"): (4, ("add_mod", "mul_mod")), (1, "0x1"): (2, ("mul_mod",)),
                 (0, "0x3"): (6, ("range_check",))}
        classes = {"0x2": (False, None, table), "0x3": (True, None, table)}
        rows = {5: [("0x2", 0, "0x3", 0, "CALL", 0, False, "0x4"),
                    ("0x2", 0, "0x1", 0, "CALL", 0, False, "0x5")]}
        a, b = state.modular_entries(classes, rows)
        self.assertEqual((a["offset"], a["builtins"]), (4, ("add_mod", "mul_mod")))
        self.assertEqual(a["rpc_nodes"], [dict(block=5, index=1, call_type="CALL", address="0x5")])
        self.assertEqual((b["kind"], b["rpc_nodes"]), ("L1_HANDLER", []))

    def test_archived_compiler_verification_precedes_execution(self):
        with tempfile.TemporaryDirectory() as tmp, patch.object(state.subprocess, "check_output") as run:
            directory = Path(tmp)
            binary = directory / "starknet-sierra-compile-2.6.0"
            binary.write_bytes(b"test bytes")
            with self.assertRaisesRegex(ValueError, "compiler 2.6.0"):
                state.archived_compiler(directory, "2.6.0")
            run.assert_not_called()
            digest = state.hashlib.sha256(binary.read_bytes()).hexdigest()
            with patch.dict(state.ARCHIVED, {"2.6.0": digest}):
                run.return_value = "starknet-sierra-compile 2.7.0"
                with self.assertRaisesRegex(ValueError, "version"):
                    state.archived_compiler(directory, "2.6.0")
                run.return_value = "starknet-sierra-compile 2.6.0"
                self.assertEqual(state.archived_compiler(directory, "2.6.0"), binary)

    def test_invalid_felts(self):
        for x in ("-0x1", "0x+1", "0x", "0x_1", "0x 1", hex(state.corpus.PRIME), 1):
            with self.subTest(x=x), self.assertRaisesRegex(ValueError, "felt|field"):
                state.word(x)

    def test_fetch_resumes_missing_boundaries_only(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "3.json").write_text("{}")
            with self.assertRaisesRegex(ValueError, "missing roots"):
                state.fetch_roots(root, 2, 4, None)
            replies = [{"global_roots": {"height": n}} for n in [2, 4]]
            with patch.object(state.corpus, "batch", return_value=replies) as rpc:
                state.fetch_roots(root, 2, 4, "example")
                state.fetch_roots(root, 2, 4, None)
            rpc.assert_called_once_with("example", [
                ("starknet_getStorageProof", dict(block_id={"block_number": n}, class_hashes=[])) for n in [2, 4]])
            self.assertEqual(json.loads((root / "4.json").read_text()), {"height": 4})


@unittest.skipUnless(find_spec("starkware"), "requires the pinned OS environment")
class DecemberProof(unittest.TestCase):
    def setUp(self):
        self.fixture = json.loads(state.corpus.PIN.with_name("os-class-proof.json").read_text())
        self.output = list(map(state.word, json.loads(state.corpus.BINDING.read_text())["output"][:7]))
        self.roots = self.fixture["global_roots"]
        self.nodes = self.fixture["classes_proof"]
        self.keys = list(self.fixture["candidates"])

    def test_final_header(self):
        header = self.fixture["header"]
        self.assertEqual(header["block_number"], self.output[3])
        self.assertEqual(state.block_hash(header), self.output[5])
        self.assertEqual(state.word(self.roots["block_hash"]), self.output[5])
        self.assertEqual(state.word(header["new_root"]), self.output[1])
        self.assertEqual(state.global_root(self.roots), self.output[1])
        self.assertNotEqual(state.global_root(dict(self.roots, contracts_tree_root="0x1")), self.output[1])
        for field in ("timestamp", "event_count", "transaction_count", "state_diff_length"):
            self.assertNotEqual(state.block_hash(dict(header, **{field: header[field] + 1})), self.output[5])
        for field in ("state_diff_commitment", "transaction_commitment", "event_commitment", "receipt_commitment",
                      "new_root", "parent_hash", "sequencer_address"):
            self.assertNotEqual(state.block_hash(dict(header, **{field: "0x1"})), self.output[5])
        header["l2_gas_price"]["price_in_fri"] = "0x1"
        self.assertNotEqual(state.block_hash(header), self.output[5])

    def test_legacy_hash_inputs(self):
        program = dict(prime=hex(state.corpus.PRIME), data=["0x1", "0x2"], builtins=["range_check"],
                       hints={}, main_scope="__main__", identifiers={}, reference_manager={"references": []},
                       attributes=[], debug_info=None)

        def encode(p):
            return base64.b64encode(gzip.compress(state.canonical(p))).decode()

        point = dict(selector="0x1", offset="0x0")
        table = dict(EXTERNAL=[point], CONSTRUCTOR=[], L1_HANDLER=[])
        source = dict(program=encode(program), abi=[], entry_points_by_type=table)
        expected = "0x43c5d0d1fccc896a1a3f7bcbe3e8ee45997783e56cbc8b88242c97726be3811"
        self.assertEqual(state.legacy_hash(source), expected)
        self.assertNotEqual(state.legacy_hash(dict(source, abi=[{}])), expected)
        for name, value in [("data", ["0x1", "0x3"]), ("builtins", ["bitwise"])]:
            self.assertNotEqual(state.legacy_hash(dict(source, program=encode(dict(program, **{name: value})))), expected)
        point["offset"] = "0x1"
        self.assertNotEqual(state.legacy_hash(source), expected)

    def test_deployed_address_and_disputed_class(self):
        from starkware.crypto.signature.fast_pedersen_hash import pedersen_hash
        addr = self.fixture["address"]
        found = state.address_leaves(self.roots, self.fixture, [addr], pedersen_hash)
        self.assertIn(found[addr], self.keys)
        self.assertTrue(found[addr].startswith("0x1c72693d"))
        row = self.fixture["contracts_proof"]["contract_leaves_data"][0]
        row["class_hash"] = self.keys[-1]
        with self.assertRaisesRegex(ValueError, "contract leaf"):
            state.address_leaves(self.roots, self.fixture, [addr], pedersen_hash)

    def test_singleton_candidates(self):
        root = state.word(self.roots["classes_tree_root"])
        leaves = state.paths(self.nodes, root, self.keys, state.poseidon_hash)
        self.assertEqual(len(leaves), 4)
        for key, leaf in leaves.items():
            hashes = self.fixture["candidates"][key]
            choice = state.choose(key, leaf, hashes)
            self.assertEqual((choice["representation"], choice["method"]), ("rebuilt_leaf", "blake2s"))
            for wrong in (dict(inventory=hashes["inventory"]), dict(hashes, duplicate=hashes["rebuilt_leaf"])):
                with self.assertRaisesRegex(ValueError, "unique"):
                    state.choose(key, leaf, wrong)
            other = hashes["rebuilt_leaf"]["poseidon"]
            other_leaf = state.poseidon_hash(state.tag("CONTRACT_CLASS_LEAF_V0"), state.word(other))
            with self.assertRaisesRegex(ValueError, "version"):
                state.choose(key, other_leaf, hashes)
        self.nodes[-1]["node_hash"] = "0x1"
        with self.assertRaisesRegex(ValueError, "Patricia node"):
            state.paths(self.nodes, root, self.keys, state.poseidon_hash)


if __name__ == "__main__":
    unittest.main()
