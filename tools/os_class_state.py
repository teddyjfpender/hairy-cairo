"""Check December class commitments at each block boundary against the pinned Core output."""
import argparse
import base64
from collections import Counter
import gzip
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


# ELF executables bundled in cairo-lang 0.13.1 and 0.13.2. Never download or install them here.
ARCHIVED = {
    "2.6.0": "af3fa943a49d7e2bb42eb769c06f08655f05d6d71204799b745d5a2a9427d743",
    "2.7.0": "7d79f2736f2ce7fb5f8fba35bde0dd6438fe193d95b729b837222393950ea2f0",
}


def archived_compiler(directory, release):
    binary = directory / f"starknet-sierra-compile-{release}"
    with binary.open("rb") as stream:
        same(f"compiler {release}", hashlib.file_digest(stream, "sha256").hexdigest(), ARCHIVED[release])
    actual = subprocess.check_output([binary, "--version"], text=True).strip()
    same("archived compiler version", actual, f"starknet-sierra-compile {release}")
    return binary


def recompile(args, source, casm, singleton, compiler=None):
    """Compile the same Sierra object whose hash was just checked."""
    expected = identity.compiled_input(casm).copy()
    if singleton:
        same("singleton length", expected.pop("bytecode_segment_lengths"), [len(expected["bytecode"])])
    table = corpus.class_table(expected)
    same("source selectors", identity.selectors(source), set(table[2]))
    with tempfile.TemporaryDirectory() as directory:
        src, out = (Path(directory) / name for name in ("source.json", "compiled.json"))
        src.write_bytes(canonical(dict(source, abi=json.loads(source["abi"]))))
        if compiler is None:
            subprocess.run([args.oracle, "class-casm", src, "-o", out], check=True)
        else:
            subprocess.run([compiler, src, out], check=True)
        compiled = json.loads(out.read_bytes())
    rebuild.compare(table, compiled)
    if compiler is not None:
        same("historical compiler field", compiled["compiler_version"], casm["compiler_version"])
    if singleton:
        require(compiled.get("bytecode_segment_lengths") is None, "expected an unsegmented rebuild")
    if singleton or compiler is not None:
        sierra = [word(x) for x in source["sierra_program"][:3]]
        require(len(sierra) == 3 and (not singleton or sierra < [1, 5, 0]), "unexpected Sierra version")
        hashes = json.loads(identity.query(args.oracle, "compiled-class-hash", compiled))
        same("rebuilt methods", set(hashes), {"blake2s", "poseidon"})
        return hashes, ".".join(map(str, sierra))


def legacy_hash(source):
    """Use the Cairo 0 program serializer, including its pre-0.10 tuple formatting."""
    from Crypto.Hash import keccak
    from starkware.cairo.common.hash_state import compute_hash_on_elements as fold
    from starkware.cairo.lang.compiler.ast.cairo_types import add_backward_compatibility_space
    from starkware.cairo.lang.compiler.program import Program
    raw = json.loads(gzip.decompress(base64.b64decode(source["program"], validate=True)))
    with add_backward_compatibility_space(value=raw.get("compiler_version") is None):
        program = Program.Schema().load(raw).dump()
    same("legacy prime", int(program["prime"], 16), corpus.PRIME)
    same("legacy bytecode", list(map(word, program["data"])), list(map(word, raw["data"])))
    same("legacy builtins", program["builtins"], raw["builtins"])
    program["debug_info"] = None
    if not program.get("attributes"):
        program.pop("attributes", None)
    for attr in program.get("attributes", []):
        if not attr["accessible_scopes"]:
            del attr["accessible_scopes"]
        if attr["flow_tracking_data"] is None:
            del attr["flow_tracking_data"]
    # The historical hinted hash needs Python JSON spaces and numeric hint key ordering.
    encoded = json.dumps(dict(abi=source["abi"], program=program), sort_keys=True).encode()
    hinted = int.from_bytes(keccak.new(data=encoded, digest_bits=256).digest(), "big") & ((1 << 250) - 1)
    table = source["entry_points_by_type"]
    same("legacy groups", set(table), set(corpus.KINDS))
    groups = [fold([word(pt[k]) for pt in table[kind] for k in ("selector", "offset")]) for kind in corpus.KINDS]
    builtins = fold(list(map(tag, program["builtins"])))
    body = fold(list(map(word, program["data"])))
    return hex(fold([0, *groups, builtins, hinted, body]))


def modular_entries(classes, entries):
    """Locate signatures that require separate batch evidence, whether called or not."""
    rows = {}
    for key, (legacy, _, table) in sorted(classes.items()):
        if legacy:
            continue
        for (kind, selector), (offset, builtins) in table.items():
            if {"add_mod", "mul_mod"}.intersection(builtins):
                rows[key, kind, selector] = dict(class_hash=key, kind=corpus.KINDS[kind], selector=selector,
                                                 offset=offset, builtins=builtins, rpc_nodes=[])
    for n, calls in entries.items():
        for i, call in enumerate(calls):
            if call[:3] in rows:
                rows[call[:3]]["rpc_nodes"].append(dict(block=n, index=i, call_type=call[4], address=call[7]))
    return list(rows.values())


def address_jobs(entries):
    calls = {n: {r[7] for r in rows if r[4] == "CALL"} for n, rows in entries.items()}
    for n in range(min(entries) - 1, max(entries) + 1):
        addresses = sorted(calls.get(n, set()) | calls.get(n + 1, set()))
        for start in range(0, len(addresses), 32):
            yield n, start, addresses[start:start + 32]


def fetch_addresses(directory, jobs, url):
    directory.mkdir(parents=True, exist_ok=True)
    missing = [(n, start, addresses) for n, start, addresses in jobs
               if not (directory / f"{n}-{start}.json.gz").exists()]
    require(url or not missing, "missing address proofs, use --starknet")
    for i in range(0, len(missing), 8):
        chunk = missing[i:i + 8]
        requests = [("starknet_getStorageProof", dict(block_id={"block_number": n}, contract_addresses=addresses))
                    for n, _, addresses in chunk]
        for (n, start, _), proof in zip(chunk, corpus.batch(url, requests), strict=True):
            path = directory / f"{n}-{start}.json.gz"
            path.write_bytes(gzip.compress(canonical(proof), mtime=0))


def address_leaves(roots, proof, addresses, pedersen):
    same("address proof roots", proof["global_roots"], roots)
    contracts = proof["contracts_proof"]
    records = contracts["contract_leaves_data"]
    require(len(records) == len(addresses), "incomplete contract leaf data")
    leaves = paths(contracts["nodes"], word(roots["contracts_tree_root"]), addresses, pedersen)
    classes = {}
    for address, row in zip(addresses, records, strict=True):
        key = word(row["class_hash"])
        nonce = word(row["nonce"])
        storage = word(row["storage_root"])
        if leaves[address] is None:
            require(key == nonce == storage == 0, f"nonempty data for absent address {address}")
            classes[address] = None
        else:
            require(key, "expected a deployed class")
            actual = pedersen(pedersen(pedersen(key, storage), nonce), 0)
            same(f"contract leaf for {address}", actual, leaves[address])
            classes[address] = hex(key)
    return classes


def count_links(entries, classes, addresses):
    counts = Counter()
    unique, births, blocks = set(), set(), set()
    for n, rows in entries.items():
        for key, mode, _, _, kind, _, _, addr in rows:
            prefix = "legacy" if classes[key][0] else "sierra"
            if kind == "DELEGATE":
                counts[prefix + "_delegate_excluded"] += 1
                continue
            same("direct invocation", kind, "CALL")
            old, new = addresses[n - 1][addr], addresses[n][addr]
            same(f"post-block class for {addr} at {n}", new, key)
            if old is None:
                births.add(addr)
                counts[prefix + "_new"] += 1
                counts["new_constructors"] += int(mode == corpus.KINDS.index("CONSTRUCTOR"))
            else:
                same(f"pre-block class for {addr} at {n}", old, key)
                counts[prefix + "_stable"] += 1
            unique.add(addr)
            blocks.add((addr, n))
    return dict(addresses=len(unique), address_blocks=len(blocks), new_addresses=len(births), **counts)


def verify_addresses(directory, entries, classes, roots, url, *, compress=None):
    from functools import lru_cache
    if compress is None:
        from starkware.crypto.signature.fast_pedersen_hash import pedersen_hash
        compress = pedersen_hash
    pedersen = lru_cache(maxsize=32768)(compress)
    jobs = list(address_jobs(entries))
    fetch_addresses(directory, jobs, url)
    addresses = {}
    for i, (n, start, keys) in enumerate(jobs, 1):
        proof = identity.read(directory, f"{n}-{start}")
        found = address_leaves(roots[n], proof, keys, pedersen)
        addresses.setdefault(n, {}).update(found)
        if i % 100 == 0:
            print(f"Verified {i}/{len(jobs)} address multiproofs", file=sys.stderr)
    return dict(boundary_keys=sum(map(len, addresses.values())),
                links_sha256=hashlib.sha256(canonical(addresses)).hexdigest(),
                **count_links(entries, classes, addresses))


def verify_legacy(cache, classes):
    legacy = [key for key, (old, _, _) in sorted(classes.items()) if old]
    for key in legacy:
        same("legacy class", legacy_hash(identity.read(cache, key)["legacy"]), key)
    return len(legacy)


def verify_classes(args, checked, roots, report=None):
    """Recompute the entire identity inventory when the caller supplies no standalone report."""
    same("cairo-lang", version("cairo-lang"), json.loads(corpus.SNAPSHOT.read_text())["cairo_lang"])
    same("oracle", subprocess.check_output([args.oracle, "version"], text=True).strip(), identity.VERSION)
    height, classes, entries = checked
    keys = sorted(k for k, (old, _, _) in classes.items() if not old)
    data = {}
    if report is not None:
        same("identity height", report["height"], height)
        same("identity oracle", report["oracle"], identity.VERSION)
        data = report["classes"]
        same("identity digest", identity.summarize(classes, entries, data)["results_sha256"], identity.RESULTS_SHA256)
    same("root heights", set(roots), set(entries) | {min(entries) - 1})
    leaves = class_leaves(args.proofs, height, roots[height], keys, args.starknet)
    calls = Counter(row[0] for rows in entries.values() for row in rows)
    selected, disputed, historical = {}, {}, {}
    compilers = {v: archived_compiler(args.archived_compilers, v) for v in ARCHIVED} if args.archived_compilers else {}
    for i, key in enumerate(keys, 1):
        singleton = len(classes[key][1].heads) == 1
        casm = identity.read(args.cache, key)
        archived = compilers.get(casm["compiler_version"]) if compilers else None
        if report is None or singleton or args.rebuild_all or archived:
            source = identity.read(args.sierra, key)
            if report is None:
                data[key] = identity.check(args.oracle, key, source, casm, classes[key])
            else:
                same("Sierra hash", word(identity.query(args.oracle, "class-hash", source)), word(key))
        candidates = {"inventory": data[key]["compiled"]}
        if singleton or args.rebuild_all:
            rebuilt = recompile(args, source, casm, singleton)
            if singleton:
                candidates["rebuilt_leaf"], sierra = rebuilt
                disputed[key] = dict(sierra=sierra, rpc_compiler=casm["compiler_version"],
                                     words=len(casm["bytecode"]), nodes=calls[key], candidates=candidates)
        selected[key] = choose(key, leaves[key], candidates)
        same("class representation", selected[key]["representation"], "rebuilt_leaf" if singleton else "inventory")
        if archived:
            release = casm["compiler_version"]
            hashes, sierra = recompile(args, source, casm, singleton, archived)
            choice = choose(key, leaves[key], {"archived": hashes})
            same("archived compiler hash", choice["compiled_hash"], selected[key]["compiled_hash"])
            historical[key] = dict(compiler=release, sierra=sierra, nodes=calls[key], words=len(casm["bytecode"]))
        if i % 10 == 0 and (args.rebuild_all or report is None):
            print(f"Verified {i}/{len(keys)} Sierra classes", file=sys.stderr)
    inventory = identity.summarize(classes, entries, data)
    same("identity digest", inventory["results_sha256"], identity.RESULTS_SHA256)
    summary = dict(first=min(entries), last=height, headers=len(entries), boundaries=len(roots),
                   classes_tree_root=roots[height]["classes_tree_root"], classes=len(selected),
                   rebuilt=len(data) if args.rebuild_all else len(disputed),
                   singleton_differences=len(disputed), singleton_nodes=sum(calls[k] for k in disputed),
                   rpc_nodes=inventory["matched_casm_nodes"], excluded_legacy_nodes=inventory.get("excluded_legacy_nodes", 0),
                   selected_sha256=hashlib.sha256(canonical(selected)).hexdigest())
    modular = modular_entries(classes, entries)
    summary.update(modular_declarations=len(modular), modular_nodes=sum(len(row["rpc_nodes"]) for row in modular))
    if compilers:
        by_version = Counter(row["compiler"] for row in historical.values())
        same("historical compiler counts", dict(by_version), {"2.6.0": 7, "2.7.0": 3})
        require(disputed.keys() <= historical.keys(), "historical rebuild missed a disputed class")
        summary.update(archived_compilers=dict(by_version), archived_nodes=sum(r["nodes"] for r in historical.values()))
    if args.addresses:
        summary["legacy_identifiers"] = verify_legacy(args.cache, classes)
        summary["direct_addresses"] = verify_addresses(args.addresses, entries, classes, roots, args.starknet)
    return dict(summary=summary, classes=selected, disputed=disputed, modular=modular, historical=historical,
                inventory=inventory, execution_correspondence="unchecked")


def verify(args):
    checked = identity.checked_inventory(args.cache)
    report = json.loads(args.identity.read_bytes())
    roots = boundaries(args.cache, args.proofs, args.starknet)
    return verify_classes(args, checked, roots, report)


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    for name in ("cache", "proofs", "sierra", "identity", "oracle"):
        parser.add_argument("--" + name, required=True, type=Path)
    parser.add_argument("--archived-compilers", type=Path, help="also check pinned 2.6.0 and 2.7.0 binaries")
    parser.add_argument("--addresses", type=Path, help="also check Cairo 0 hashes and CALL proofs in this cache")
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
