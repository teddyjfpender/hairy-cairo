"""Exercise Patricia updates offline, including a complete December block in the OS environment."""
import gzip
import hashlib
from importlib.util import find_spec
import json
from pathlib import Path
import random
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import os_state_updates as updates  # noqa: E402


def pair(a, b):
    # Stand-in for small tree shape tests only.
    return int.from_bytes(hashlib.sha256(updates.canonical([a, b])).digest(), "big") % updates.corpus.PRIME


def rebuild(entries, height):
    """Recompute a small full tree from all its leaves after every change."""
    if not entries:
        return 0
    if not height:
        return entries[0]
    suffix = (min(entries) ^ max(entries)).bit_length()
    if suffix < height:
        prefix = min(entries) >> suffix
        subtree = rebuild({k % (1 << suffix): v for k, v in entries.items()}, suffix)
        return (pair(subtree, prefix) + height - suffix) % updates.corpus.PRIME
    bit = 1 << (height - 1)
    return pair(rebuild({k: v for k, v in entries.items() if k < bit}, height - 1),
                rebuild({k - bit: v for k, v in entries.items() if k >= bit}, height - 1))


class SparseUpdates(unittest.TestCase):
    def test_insert_replace_and_clear(self):
        rng = random.Random(28)
        tree = updates.Tree(None, pair, height=6)
        entries = {}
        for _ in range(240):
            k = rng.randrange(64)
            if k in entries and rng.randrange(2):
                del entries[k]
            else:
                entries[k] = rng.randrange(1, 1000)
            tree.update(k, entries.get(k, 0))
            self.assertEqual(tree.digest(), rebuild(entries, 6))
        for k in sorted(entries):
            del entries[k]
            tree.update(k, 0)
            self.assertEqual(tree.digest(), rebuild(entries, 6))
        self.assertEqual(tree.digest(), 0)

    def test_deletion_requires_a_matching_sibling(self):
        tree = updates.Tree(None, pair, height=6)
        tree.update(2, 5)
        tree.update(47, 11)
        left, right = tree.root.shape
        tree.root = updates.Node(tree.digest(), left, updates.Node(right.digest))
        with self.assertRaisesRegex(ValueError, "missing sibling"):
            tree.update(2, 0)
        tree.witness = lambda *_: left
        with self.assertRaisesRegex(ValueError, "invalid sibling"):
            tree.update(2, 0)
        tree.witness = lambda *_: right
        tree.update(2, 0)
        self.assertEqual(tree.digest(), rebuild({47: 11}, 6))

    def test_bounds_and_empty_tree(self):
        tree = updates.Tree(None, pair)
        for k, v in ((-1, 1), (2**251, 1), (1, True), (1, -1), (1, updates.corpus.PRIME)):
            with self.subTest(k=k, v=v), self.assertRaises(ValueError):
                tree.update(k, v)
        self.assertEqual(updates.paths({}, [], 0, ["0x5"], pair), {"0x5": 0})
        with self.assertRaisesRegex(ValueError, "empty tree"):
            updates.paths({}, [1], 0, ["0x5"], pair)
        with self.assertRaisesRegex(ValueError, "update heights"):
            updates.transition(Path("."), {1: {}, 3: {}}, {3: ({}, {}, {})}, pair, None)

    def test_deployments_and_storage_keys_are_deduplicated(self):
        changes = {12: ({4: 18}, {5: 1}, {4: {1: 2}, 6: {2: 3}}), 13: ({}, {}, {6: {2: 4, 3: 2}})}
        expected = [dict(contract_addresses=["0x2", "0x4", "0x5", "0x6"]),
                    dict(contracts_storage_keys=[dict(contract_address="0x6", storage_keys=["0x2", "0x3"])]),
                    dict(contracts_storage_keys=[dict(contract_address="0x2", storage_keys=["0x0"])])]
        self.assertEqual(list(updates.proof_jobs(changes)), expected)

    def test_alias_order_reuse_and_counter(self):
        initial = {0: 208, 130: 0, 158: 205, 200: 0, 203: 0}
        changes = {6: ({}, {200: 1}, {15: {250: 1}, 200: {158: 1, 130: 1, 1: 1},
                                       2: {130: 208, 200: 209, 0: 210}}),
                   7: ({203: 1}, {}, {203: {130: 1}, 2: {0: 211, 203: 210}})}
        got = updates.alias_allocations(initial, changes)
        self.assertEqual(got, dict(aliases_existing=1, aliases_created=3, alias_counter_before=208,
                                   alias_counter_after=211))
        with self.assertRaisesRegex(ValueError, "initial aliases"):
            updates.alias_allocations(initial | {200: 205}, changes)
        changes[6][2][2].update({130: 209, 200: 208})
        with self.assertRaisesRegex(ValueError, "alias changes"):
            updates.alias_allocations(initial, changes)

    def test_unpinned_binary_is_never_loaded(self):
        with tempfile.TemporaryDirectory() as tmp, patch("ctypes.CDLL") as load:
            path = Path(tmp) / "library.so"
            path.write_bytes(b"incorrect library")
            with self.assertRaisesRegex(ValueError, "Pedersen library"):
                updates.cpp_pedersen(path)
            load.assert_not_called()


@unittest.skipUnless(find_spec("starkware"), "requires the pinned OS environment")
class LastBlock(unittest.TestCase):
    def test_state_diff_produces_final_core_root(self):
        def load(name):
            return json.loads(updates.corpus.PIN.with_name(name + ".json").read_bytes())

        row, final = load("os-state-update"), load("os-class-proof")
        pin = load("os-binding")["output"]
        state, word = updates.state, updates.word
        n = word(pin[3])
        old, new = row["header"], final["header"]
        self.assertEqual([old["block_number"], new["block_number"]], [n - 1, n])
        self.assertEqual(state.block_hash(old), word(new["parent_hash"]))
        self.assertEqual(state.block_hash(new), word(pin[5]))
        roots = {n - 1: row["roots"], n: final["global_roots"]}
        self.assertEqual(row["roots"]["classes_tree_root"], final["global_roots"]["classes_tree_root"])
        for height, header in ((n-1, old), (n, new)):
            self.assertEqual(state.global_root(roots[height]), word(header["new_root"]))
            self.assertEqual(word(roots[height]["block_hash"]), state.block_hash(header))
        self.assertEqual(state.global_root(roots[n]), word(pin[1]))
        diff = updates.blocks.state_changes(load("os-block-commitments")["state_diff"])
        self.assertEqual(updates.blocks.state_commitment(*diff),
                         (word(new["state_diff_commitment"]), new["state_diff_length"]))
        with tempfile.TemporaryDirectory() as tmp:
            folder = Path(tmp)
            for name, proof in row["initial"].items():
                self.assertRegex(name, "^[0-9a-f]{64}$")
                (folder / f"{name}.json.gz").write_bytes(gzip.compress(updates.canonical(proof)))
            compress = updates.pedersen(None)
            result = updates.transition(folder, roots, {n: diff}, compress, None)
            self.assertEqual((result["created"], result["changed"], result["cleared"]), (1, 5, 1))
            self.assertEqual((result["nonce_updates"], result["sibling_proofs"]), (2, 1))
            self.assertEqual((result["aliases_existing"], result["aliases_created"]), (10, 0))
            self.assertEqual(result["initial_multiproofs"] + result["sibling_proofs"], len(row["initial"]))
            # Change a new value without changing the old proofs.
            slot, = diff[2][1]
            diff[2][1][slot] += 1
            with self.assertRaisesRegex(ValueError, "contracts root"):
                updates.transition(folder, roots, {n: diff}, compress, None)


if __name__ == "__main__":
    unittest.main()
