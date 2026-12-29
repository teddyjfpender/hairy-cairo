"""Check December class commitments at each block boundary against the pinned Core output."""
import argparse
from collections import Counter
import hashlib
from importlib.metadata import version
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
import os_class_identity as identity  # noqa: E402
import os_class_rebuild as rebuild  # noqa: E402
import os_corpus as corpus  # noqa: E402
from os_corpus import canonical, require, same  # noqa: E402


def poseidon_hash(x, y):
    from starkware.cairo.common.poseidon_hash import poseidon_hash as hash2
    return hash2(x, y)


def poseidon_hash_many(values):
    from starkware.cairo.common.poseidon_hash import poseidon_hash_many as hash_many
    return hash_many(values)


def word(value):
    require(isinstance(value, str) and re.fullmatch(r"0x[0-9a-fA-F]{1,64}", value), "invalid felt")
    return int(corpus.felt(value), 16)


def tag(name):
    return int.from_bytes(name.encode("ascii"), "big")


def uint(n, bits):
    require(type(n) is int and 0 <= n < 1 << bits, f"invalid u{bits}")
    return n


def block_hash(b):
    """Starknet 0.14.4, block_hash.cairo and starknet_api's block_hash_calculator.rs."""
    same("Starknet version", b["starknet_version"], "0.14.4")
    require(b["l1_da_mode"] in ("BLOB", "CALLDATA"), "invalid DA mode")
    packed = (uint(b["transaction_count"], 64) << 192 | uint(b["event_count"], 64) << 128 |
              uint(b["state_diff_length"], 64) << 64 | int(b["l1_da_mode"] == "BLOB") << 63)
    require(packed < corpus.PRIME, "packed lengths outside Cairo field")
    prices = [uint(word(b[k][unit]), 128) for k in ("l1_gas_price", "l1_data_gas_price", "l2_gas_price")
              for unit in ("price_in_wei", "price_in_fri")]
    gas = poseidon_hash_many([tag("STARKNET_GAS_PRICES0"), *prices])
    return poseidon_hash_many([
        tag("STARKNET_BLOCK_HASH1"), uint(b["block_number"], 64), word(b["new_root"]),
        word(b["sequencer_address"]), uint(b["timestamp"], 64), packed,
        word(b["state_diff_commitment"]), word(b["transaction_commitment"]), word(b["event_commitment"]),
        word(b["receipt_commitment"]), gas, tag(b["starknet_version"]), 0, word(b["parent_hash"]),
    ])


def global_root(roots):
    contracts, classes = (word(roots[k]) for k in ("contracts_tree_root", "classes_tree_root"))
    require(contracts and classes, "expected nonempty December trees")
    return poseidon_hash_many([tag("STARKNET_STATE_V0"), contracts, classes])


def fetch_roots(directory, parent, last, url):
    """Only fetch the two subtree roots. The class tree must stay constant in this profile."""
    directory.mkdir(exist_ok=True, parents=True)
    for start in range(parent, last + 1, 20):
        missing = [n for n in range(start, min(start + 20, last + 1)) if not (directory / f"{n}.json").exists()]
        if not missing:
            continue
        require(url, f"missing roots for block {missing[0]}, use --starknet")
        requests = [("starknet_getStorageProof", dict(block_id={"block_number": n}, class_hashes=[]))
                    for n in missing]
        for n, proof in zip(missing, corpus.batch(url, requests), strict=True):
            (directory / f"{n}.json").write_bytes(canonical(proof["global_roots"]))


def boundaries(cache, directory, url):
    before, after, parent, last, old, new = (word(s) for s in json.loads(corpus.BINDING.read_text())["output"][:6])
    fetch_roots(directory, parent, last, url)
    roots, previous = {}, old
    for n in range(parent, last + 1):
        row = json.loads((directory / f"{n}.json").read_bytes())
        actual = global_root(row)
        if n == parent:
            same("initial state", actual, before)
        else:
            block = json.loads((cache / f"{n}-{corpus.METHODS[0]}.json").read_bytes())
            same("height", block["block_number"], n)
            same(f"parent at {n}", word(block["parent_hash"]), previous)
            same(f"state at {n}", actual, word(block["new_root"]))
            previous = block_hash(block)
            same(f"header at {n}", previous, word(block["block_hash"]))
            same(f"classes at {n}", word(row["classes_tree_root"]), word(roots[parent]["classes_tree_root"]))
        same(f"proof block at {n}", word(row["block_hash"]), previous)
        roots[n] = row
    same("final state", global_root(roots[last]), after)
    same("final block", previous, new)
    return roots


def paths(records, root, keys, compress):
    """Check a 251-bit Patricia multiproof, returning None only for a diverging edge."""
    nodes, used = {}, set()
    for record in records:
        h, node = word(record["node_hash"]), record["node"]
        require(h and h not in nodes, "zero or duplicate proof node")
        if set(node) == {"left", "right"}:
            left, right = word(node["left"]), word(node["right"])
            require(left and right, "empty binary child")
            actual = compress(left, right)
            nodes[h] = (left, right)
        else:
            require(set(node) == {"child", "path", "length"}, "invalid Patricia node")
            child, path, length = word(node["child"]), word(node["path"]), node["length"]
            require(child and type(length) is int and 1 <= length <= 251 and path < 1 << length,
                    "invalid Patricia edge")
            actual = (compress(child, path) + length) % corpus.PRIME
            nodes[h] = (child, path, length)
        same("Patricia node", actual, h)
    leaves = {}
    for key in keys:
        k, remaining, h = uint(word(key), 251), 251, root
        require(key not in leaves, "duplicate requested key")
        while remaining:
            require(h in nodes, f"incomplete proof for {key}")
            used.add(h)
            node = nodes[h]
            if len(node) == 2:
                remaining -= 1
                h = node[(k >> remaining) & 1]
            else:
                child, path, length = node
                require(length <= remaining, "edge exceeds remaining height")
                remaining -= length
                if ((k >> remaining) & ((1 << length) - 1)) != path:
                    h = None
                    break
                h = child
        leaves[key] = h
    require(used == set(nodes), "unused proof nodes")
    return leaves


def class_leaves(directory, height, roots, keys, url):
    leaves = {}
    for start in range(0, len(keys), 32):
        chunk = keys[start:start + 32]
        path = directory / f"proof-{height}-{start}.json"
        if not path.exists():
            require(url, "missing class proof, use --starknet")
            params = dict(block_id={"block_number": height}, class_hashes=chunk)
            path.write_bytes(canonical(corpus.rpc(url, "starknet_getStorageProof", params)))
        proof = json.loads(path.read_bytes())
        same("class proof roots", proof["global_roots"], roots)
        leaves.update(paths(proof["classes_proof"], word(roots["classes_tree_root"]), chunk, poseidon_hash))
    require(set(leaves) == set(keys) and all(leaves.values()), "missing class at December root")
    return leaves


def choose(key, leaf, candidates):
    matches = [(name, method, value) for name, hashes in candidates.items() for method, value in hashes.items()
               if poseidon_hash(tag("CONTRACT_CLASS_LEAF_V0"), word(value)) == leaf]
    require(len(matches) == 1, f"expected a unique compiled hash for {key}, got {len(matches)}")
    name, method, value = matches[0]
    same("December compiled hash version", method, "blake2s")
    return dict(representation=name, method=method, compiled_hash=hex(word(value)), leaf=hex(leaf))


def recompile(args, key, casm, singleton):
    source = identity.read(args.sierra, key)
    expected = identity.compiled_input(casm).copy()
    if singleton:
        same("singleton length", expected.pop("bytecode_segment_lengths"), [len(expected["bytecode"])])
    table = corpus.class_table(expected)
    same("source selectors", identity.selectors(source), set(table[2]))
    same("Sierra hash", word(identity.query(args.oracle, "class-hash", source)), word(key))
    with tempfile.TemporaryDirectory() as directory:
        src, out = (Path(directory) / name for name in ("source.json", "compiled.json"))
        src.write_bytes(canonical(dict(source, abi=json.loads(source["abi"]))))
        subprocess.run([args.oracle, "class-casm", src, "-o", out], check=True)
        compiled = json.loads(out.read_bytes())
    rebuild.compare(table, compiled)
    if singleton:
        require(compiled.get("bytecode_segment_lengths") is None, "expected an unsegmented rebuild")
        sierra = [word(x) for x in source["sierra_program"][:3]]
        require(len(sierra) == 3 and sierra < [1, 5, 0], "unexpected Sierra version for singleton")
        hashes = json.loads(identity.query(args.oracle, "compiled-class-hash", compiled))
        same("rebuilt methods", set(hashes), {"blake2s", "poseidon"})
        return hashes, ".".join(map(str, sierra))


def verify(args):
    same("cairo-lang", version("cairo-lang"), json.loads(corpus.SNAPSHOT.read_text())["cairo_lang"])
    same("oracle", subprocess.check_output([args.oracle, "version"], text=True).strip(), identity.VERSION)
    height, classes, entries = identity.checked_inventory(args.cache)
    report = json.loads(args.identity.read_bytes())
    same("identity height", report["height"], height)
    same("identity oracle", report["oracle"], identity.VERSION)
    data = report["classes"]
    inventory = identity.summarize(classes, entries, data)
    same("identity digest", inventory["results_sha256"], identity.RESULTS_SHA256)
    roots = boundaries(args.cache, args.proofs, args.starknet)
    same("root heights", set(roots), set(entries) | {min(entries) - 1})
    leaves = class_leaves(args.proofs, height, roots[height], sorted(data), args.starknet)
    calls = Counter(row[0] for rows in entries.values() for row in rows)
    selected, disputed = {}, {}
    for key in sorted(data):
        singleton = len(classes[key][1].heads) == 1
        candidates = {"inventory": data[key]["compiled"]}
        if singleton or args.rebuild_all:
            casm = identity.read(args.cache, key)
            rebuilt = recompile(args, key, casm, singleton)
            if singleton:
                candidates["rebuilt_leaf"], sierra = rebuilt
                disputed[key] = dict(sierra=sierra, rpc_compiler=casm["compiler_version"],
                                     words=len(casm["bytecode"]), nodes=calls[key], candidates=candidates)
        selected[key] = choose(key, leaves[key], candidates)
        same("class representation", selected[key]["representation"], "rebuilt_leaf" if singleton else "inventory")
    summary = dict(first=min(entries), last=height, headers=len(entries), boundaries=len(roots),
                   classes_tree_root=roots[height]["classes_tree_root"], classes=len(selected),
                   rebuilt=len(data) if args.rebuild_all else len(disputed),
                   singleton_differences=len(disputed), singleton_nodes=sum(calls[k] for k in disputed),
                   rpc_nodes=inventory["matched_casm_nodes"], excluded_legacy_nodes=inventory["excluded_legacy_nodes"],
                   selected_sha256=hashlib.sha256(canonical(selected)).hexdigest())
    return dict(summary=summary, classes=selected, disputed=disputed, execution_correspondence="unchecked")


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    for name in ("cache", "proofs", "sierra", "identity", "oracle"):
        parser.add_argument("--" + name, required=True, type=Path)
    parser.add_argument("--starknet", help="Starknet RPC 0.10 endpoint for missing proofs")
    parser.add_argument("--report", type=Path, help="new local file for accepted leaves and disputed hashes")
    parser.add_argument("--rebuild-all", action="store_true", help="also rebuild the other Sierra classes")
    args = parser.parse_args()
    result = verify(args)
    if args.report:
        with args.report.open("x", encoding="utf-8") as out:
            json.dump(result, out, sort_keys=True, indent=2)
            out.write("\n")
    print(json.dumps(result["summary"], sort_keys=True))
    print("Class commitments at block boundaries only. Execution correspondence remains open.")


if __name__ == "__main__":
    main()
