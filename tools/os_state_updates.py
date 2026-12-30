"""Reconstruct the December contract and storage roots from the authenticated initial Patricia paths."""
import argparse
from collections import defaultdict
import gzip
import hashlib
from importlib.metadata import version
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import os_block_commitments as blocks  # noqa: E402
import os_class_identity as identity  # noqa: E402
import os_class_state as state  # noqa: E402
import os_corpus as corpus  # noqa: E402
from os_class_state import word  # noqa: E402
from os_corpus import canonical, require, same  # noqa: E402


def alias_keys(deployed, nonces, storage):
    """aliases.cairo visits sorted storage keys before each contract address."""
    for address in sorted(deployed.keys() | nonces.keys() | storage.keys()):
        if address > 15:
            yield from (key for key in sorted(storage.get(address, {})) if key >= 128)
            if address >= 128:
                yield address


def alias_allocations(values, changes):
    """Use authenticated old aliases for all eligible keys, including unchanged ones."""
    current = values.copy()
    start = counter = current.pop(0)
    require(counter >= 128, "invalid initial alias counter")
    existing = [v for v in current.values() if v]
    require(all(128 <= v < counter for v in existing) and len(set(existing)) == len(existing),
            "invalid initial aliases")
    for n, diff in changes.items():
        expected = {}
        for key in alias_keys(*diff):
            if not current[key]:
                current[key] = expected[key] = counter
                counter += 1
        if expected:
            expected[0] = counter
        same(f"alias changes at {n}", diff[2].get(2, {}), expected)
    return dict(aliases_existing=len(existing), aliases_created=counter-start,
                alias_counter_before=start, alias_counter_after=counter)


def proof_jobs(changes):
    """Collect one initial path for each touched contract and pre-existing storage key."""
    addresses, new, keys = {2}, set(), defaultdict(set)
    for deployed, nonces, storage in changes.values():
        new.update(deployed)
        addresses.update(deployed.keys() | nonces.keys() | storage.keys())
        for address, writes in storage.items():
            keys[address].update(writes)
    ordered = sorted(addresses)
    for start in range(0, len(ordered), 32):
        yield dict(contract_addresses=[hex(a) for a in ordered[start:start+32]])
    pairs = [(a, key) for a in sorted(keys.keys() - new) for key in sorted(keys[a])]
    for start in range(0, len(pairs), 32):
        grouped = defaultdict(list)
        for address, key in pairs[start:start+32]:
            grouped[hex(address)].append(hex(key))
        yield dict(contracts_storage_keys=[dict(contract_address=a, storage_keys=k) for a, k in grouped.items()])
    # The reported changes alone cannot show which untouched keys already had aliases.
    lookup = {key for diff in changes.values() for key in alias_keys(*diff)} | {0}
    extra = sorted(lookup - keys[2])
    for start in range(0, len(extra), 32):
        yield dict(contracts_storage_keys=[dict(contract_address="0x2",
                                                storage_keys=list(map(hex, extra[start:start+32])))])


def capture(directory, height, jobs, url):
    """Request only the old boundary. A digest of the exact request identifies each file."""
    directory.mkdir(exist_ok=True, parents=True)
    queries = []
    for job in jobs:
        params = dict(block_id=dict(block_number=height), **job)
        key = hashlib.sha256(canonical(params)).hexdigest()
        path = directory / f"{key}.json.gz"
        if not path.exists():
            queries.append((path, ("starknet_getStorageProof", params)))
    require(url or not queries, "missing initial paths, use --starknet")
    for i in range(0, len(queries), 6):
        files, requests = zip(*queries[i:i+6], strict=True)
        for path, proof in zip(files, corpus.batch(url, requests), strict=True):
            path.write_bytes(gzip.compress(canonical(proof), mtime=0))


def read_proof(directory, height, job, roots):
    key = hashlib.sha256(canonical(dict(block_id=dict(block_number=height), **job))).hexdigest()
    row = identity.read(directory, key)
    same("initial proof roots", row["global_roots"], roots)
    return row


def paths(database, records, root, keys, compress):
    """Authenticate each response first, then combine the materialized branches."""
    if root == 0:
        same("empty tree proof", records, [])
        return dict.fromkeys(keys, 0)
    leaves = state.paths(records, root, keys, compress)
    for record in records:
        h, node = word(record["node_hash"]), record["node"]
        if "left" in node:
            row = word(node["left"]), word(node["right"])
        else:
            row = word(node["child"]), word(node["path"]), node["length"]
        same("repeated initial node", database.setdefault(h, row), row)
    return {k: v or 0 for k, v in leaves.items()}


class Node:
    """A None child is empty. A nonempty node without a shape is an opaque hash or a leaf."""

    __slots__ = ("digest", "shape")

    def __init__(self, digest, *shape):
        self.digest, self.shape = digest, shape


def materialize(root, database, height=251):
    if not root:
        return None
    row = database.get(root) if height else None
    if row is None:
        return Node(root)
    if len(row) == 2:
        return Node(root, *(materialize(child, database, height - 1) for child in row))
    child, path, length = row
    require(length <= height, "edge past leaf")
    return Node(root, materialize(child, database, height - length), path, length)


class Tree:
    """Persist untouched siblings, including their shape when removing a child."""

    def __init__(self, root, compress, witness=None, height=251):
        self.root, self.compress, self.witness, self.height = root, compress, witness, height

    def digest(self):
        return self.root.digest if self.root is not None else 0

    def edge(self, child, path, length):
        if child is None or not length:
            return child
        if len(child.shape) == 3:
            child, suffix, n = child.shape
            path, length = path << n | suffix, length + n
        return Node((self.compress(child.digest, path) + length) % corpus.PRIME, child, path, length)

    def branch(self, left, right):
        return Node(self.compress(left.digest, right.digest), left, right)

    def edit(self, node, height, key, value):
        if not height or node is None:
            if not value:
                return None
            return self.edge(Node(value), key % (1 << height), height)
        require(node.shape, "missing modified subtree")
        if len(node.shape) == 2:
            children = list(node.shape)
            bit = 1 << (height - 1)
            i = int(bool(key & bit))
            children[i] = self.edit(children[i], height - 1, key, value)
            if children[i] is not None:
                return self.branch(*children)
            sibling = children[1-i]
            if height > 1 and not sibling.shape:
                # A hidden sibling could itself be a compressed edge. Ask for its top node.
                require(self.witness, "missing sibling after deletion")
                known = self.witness(sibling.digest, key ^ bit, height - 1)
                require(known and known.digest == sibling.digest and known.shape, "invalid sibling witness")
                sibling = known
            return self.edge(sibling, 1-i, 1)
        child, path, length = node.shape
        require(length <= height, "edge past leaf")
        diff = ((key % (1 << height)) >> (height - length)) ^ path
        if not diff:
            return self.edge(self.edit(child, height - length, key, value), path, length)
        require(value, "delete outside tree")
        suffix = diff.bit_length() - 1
        common = length - suffix - 1
        remaining = height - common - 1
        old = self.edge(child, path % (1 << suffix), suffix)
        new = self.edge(Node(value), key % (1 << remaining), remaining)
        branch = self.branch(new, old) if (path >> suffix) & 1 else self.branch(old, new)
        return self.edge(branch, path >> (suffix + 1), common)

    def update(self, key, value):
        state.uint(key, self.height)
        require(type(value) is int and 0 <= value < corpus.PRIME, "invalid leaf value")
        self.root = self.edit(self.root, self.height, key, value)


def contract_leaf(key, storage, nonce, compress):
    return compress(compress(compress(key, storage), nonce), 0)


def initial(directory, height, roots, jobs, compress):
    database, states, by_contract = {}, {}, defaultdict(list)
    root = word(roots["contracts_tree_root"])
    for job in jobs:
        if "contracts_storage_keys" in job:
            for i, item in enumerate(job["contracts_storage_keys"]):
                by_contract[word(item["contract_address"])].append((job, i))
            continue
        row = read_proof(directory, height, job, roots)["contracts_proof"]
        keys = job["contract_addresses"]
        leaves = paths(database, row["nodes"], root, keys, compress)
        for address, data in zip(keys, row["contract_leaves_data"], strict=True):
            addr = word(address)
            require(addr not in states, "duplicate contract data")
            key, storage, nonce = (word(data[k]) for k in ("class_hash", "storage_root", "nonce"))
            if leaves[address]:
                if addr in (1, 2):
                    require(not key and not nonce and storage, "invalid system leaf")
                else:
                    require(key, "missing contract class")
                same("contract leaf", contract_leaf(key, storage, nonce, compress), leaves[address])
            else:
                require(not (key or storage or nonce), "nonempty data for absent contract")
            states[addr] = key, storage, nonce
    return Tree(materialize(root, database), compress), states, by_contract


def storage_updates(directory, height, roots, addr, root, jobs, writes, compress, url, totals, diffs):
    database, values = {}, {}
    for job, i in jobs:
        row = read_proof(directory, height, job, roots)
        items = job["contracts_storage_keys"]
        same("storage proof count", len(row["contracts_storage_proofs"]), len(items))
        keys = items[i]["storage_keys"]
        found = paths(database, row["contracts_storage_proofs"][i], root, keys, compress)
        values.update({word(k): v for k, v in found.items()})

    def witness(digest, key, h):
        item = dict(contract_address=hex(addr), storage_keys=[hex(key)])
        job = dict(contracts_storage_keys=[item])
        capture(directory, height, [job], url)
        nodes, = read_proof(directory, height, job, roots)["contracts_storage_proofs"]
        paths(database, nodes, root, [hex(key)], compress)
        totals["sibling_proofs"] += 1
        return materialize(digest, database, h)

    if addr == 2:
        totals.update(alias_allocations(values, diffs))
    tree = Tree(materialize(root, database), compress, witness)
    out = {}
    for n, changes in writes:
        for key, value in sorted(changes.items()):
            before = values.get(key, 0) if not root else values[key]
            require(before != value, f"unchanged storage at {n} {addr:#x} {key:#x}")
            if addr == 2:
                if key:
                    require(not before, "reallocated alias")
                else:
                    same("alias counter", value, before + len(changes) - 1)
            tree.update(key, value)
            totals["created" if not before else "cleared" if not value else "changed"] += 1
            values[key] = value
        out[n] = tree.digest()
    return out


def transition(directory, roots, changes, compress, url):
    from functools import lru_cache
    compress = lru_cache(maxsize=8192)(compress)
    height = min(roots)
    same("update heights", list(changes), list(range(height + 1, max(roots) + 1)))
    same("root coverage", set(roots), set(changes) | {height})
    jobs = list(proof_jobs(changes))
    capture(directory, height, jobs, url)
    initial_roots = roots[height]
    contracts, states, index = initial(directory, height, initial_roots, jobs, compress)
    writes = defaultdict(list)
    for n, (_, _, updates) in changes.items():
        for addr, values in updates.items():
            writes[addr].append((n, values))
    totals = dict.fromkeys(("created", "cleared", "changed", "sibling_proofs", "deployments", "nonce_updates"), 0)
    storage = {}
    writes.setdefault(2, [])
    for i, addr in enumerate(sorted(writes), 1):
        storage[addr] = storage_updates(directory, height, initial_roots, addr, states[addr][1], index[addr],
                                        writes[addr], compress, url, totals, changes)
        if i % 25 == 0:
            print(f"rehashed {i}/{len(writes)} storage trees", file=sys.stderr, flush=True)
    digest = hashlib.sha256()
    for n, (deployed, nonces, updates) in changes.items():
        for addr in sorted(deployed.keys() | nonces.keys() | updates.keys()):
            key, root, nonce = states[addr]
            if addr in deployed:
                require(not (key or root or nonce) and deployed[addr], "expected new contract")
                key = deployed[addr]
                totals["deployments"] += 1
            require(key or addr in (1, 2), "missing class at changed address")
            if addr in nonces:
                require(nonces[addr] > nonce, "nonce did not advance")
                nonce = nonces[addr]
                totals["nonce_updates"] += 1
            if addr in updates:
                root = storage[addr][n]
            states[addr] = key, root, nonce
            contracts.update(addr, contract_leaf(key, root, nonce, compress))
        same(f"contracts root at {n}", contracts.digest(), word(roots[n]["contracts_tree_root"]))
        digest.update(canonical([n, hex(contracts.digest())]) + b"\n")
        if (n-height) % 100 == 0:
            print(f"reconstructed through {n}", file=sys.stderr, flush=True)
    return dict(blocks=len(changes), initial_multiproofs=len(jobs), contracts=len(states), storage_trees=len(storage),
                contracts_roots_sha256=digest.hexdigest(), **totals)


def cpp_pedersen(library):
    """Optional Hash ABI from crypto-cpp-py 2.0.0, CPython 3.12 manylinux x86-64."""
    import ctypes
    expected = "5d99ad814f6728ebc316974fb88a321414d4d9b8908ee906e1b75c075785750f"
    require(library.is_file() and not library.is_symlink(), "expected a regular Pedersen library")
    with library.open("rb") as stream:
        same("Pedersen library", hashlib.file_digest(stream, "sha256").hexdigest(), expected)
    hash_pair = ctypes.CDLL(str(library.resolve(strict=True))).Hash
    hash_pair.argtypes = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p]
    hash_pair.restype = ctypes.c_int

    def compress(left, right):
        output = ctypes.create_string_buffer(1024)
        require(hash_pair(left.to_bytes(32, "little"), right.to_bytes(32, "little"), output) == 0,
                "native Pedersen hash failed")
        return int.from_bytes(output.raw[:32], "little")

    return compress


def pedersen(library):
    from starkware.crypto.signature.fast_pedersen_hash import pedersen_hash
    if not library:
        return pedersen_hash
    compress = cpp_pedersen(library)
    for x, y in ((0, 0), (1, 2), (corpus.PRIME-1, 2**250)):
        same("Pedersen cross-check", compress(x, y), pedersen_hash(x, y))
    return compress


def check(args):
    same("cairo-lang", version("cairo-lang"), json.loads(corpus.SNAPSHOT.read_text())["cairo_lang"])
    compress = pedersen(args.pedersen_library)
    roots = state.boundaries(args.cache, args.proofs, args.starknet)
    changes = {}
    for n in range(min(roots)+1, max(roots)+1):
        block = json.loads((args.cache / f"{n}-{corpus.METHODS[0]}.json").read_bytes())
        update = identity.read(args.updates, n)
        same("bound header", state.block_hash(block), word(roots[n]["block_hash"]))
        same("update block", update["block_hash"], roots[n]["block_hash"])
        same("old root", word(update["old_root"]), state.global_root(roots[n-1]))
        same("new root", word(update["new_root"]), state.global_root(roots[n]))
        changes[n] = blocks.state_changes(update["state_diff"])
        same("state diff", blocks.state_commitment(*changes[n]),
             (word(block["state_diff_commitment"]), block["state_diff_length"]))
    return transition(args.trie, roots, changes, compress, args.starknet)


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    for key in ("cache", "updates", "proofs", "trie"):
        parser.add_argument("--" + key, required=True, type=Path)
    parser.add_argument("--starknet", help="Starknet RPC 0.10 endpoint to fetch missing initial paths")
    parser.add_argument("--pedersen-library", type=Path, help="optional pinned native Pedersen library")
    args = parser.parse_args()
    print(json.dumps(check(args), sort_keys=True))
    print("State diffs only. Execution, transaction authorization and proof correspondence remain open.")


if __name__ == "__main__":
    main()
