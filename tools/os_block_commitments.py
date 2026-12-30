"""Recompute December V3 payload hashes and transaction, receipt, event and state diff commitments."""
import argparse
from collections import Counter
from functools import lru_cache
import gzip
import hashlib
from importlib.metadata import version
import json
from pathlib import Path
import sys
import urllib.request

sys.path.insert(0, str(Path(__file__).resolve().parent))
import os_class_identity as identity  # noqa: E402
import os_corpus as corpus  # noqa: E402
from os_class_state import (address_leaves, block_hash, global_root, paths, poseidon_hash,  # noqa: E402
                            poseidon_hash_many, tag, uint, word)
from os_corpus import canonical, require, same  # noqa: E402


def words(values):
    require(isinstance(values, list), "expected a felt array")
    return list(map(word, values))


def indexed_root(leaves, height=64):
    """The 64-bit Patricia keys are consecutive, so each compressed edge contains only zeros."""
    if not leaves:
        return 0
    bits = (len(leaves) - 1).bit_length()
    if bits < height:
        return (poseidon_hash(indexed_root(leaves, bits), 0) + height - bits) % corpus.PRIME
    if height == 0:
        return leaves[0]
    mid = 1 << (height - 1)
    return poseidon_hash(indexed_root(leaves[:mid], height - 1), indexed_root(leaves[mid:], height - 1))


@lru_cache(maxsize=64)
def starknet_keccak(text):
    from Crypto.Hash import keccak
    digest = keccak.new(data=text.encode(), digest_bits=256).digest()
    return int.from_bytes(digest, "big") & ((1 << 250) - 1)


# Second allowed virtual OS hash in the pinned sequencer's constants.cairo.
VIRTUAL_PROGRAM = 0x1C7BE3225DFB33359B3BA9FFBE1542B7DA27879B6D89F47B967E512463FD324


@lru_cache(maxsize=8)
def config_hash(token):
    from starkware.cairo.common.cairo_blake2s.blake2s_utils import calculate_blake2s_hash_from_felt252s
    return calculate_blake2s_hash_from_felt252s(
        [tag("StarknetOsConfig4"), tag("SN_MAIN"), token], encode=True, little_endian=False)


def check_facts(values, n, history, config):
    # This December sample uses Proof2, one virtual message hash, and just one allowed program.
    data = words(values)
    same("virtual proof fact length", len(data), 9)
    same("virtual OS tags", data[:4], [tag("PROOF2"), tag("VIRTUAL_SNOS"), VIRTUAL_PROGRAM, tag("VIRTUAL_SNOS0")])
    base = uint(data[4], 64)
    require(base <= n - 10 and base in history and data[5], "invalid virtual base block")
    same("virtual base hash", data[5], history[base][0])
    same("virtual OS configuration", data[6], config)
    same("virtual message count", data[7], 1)


def bounds_hash(tx):
    bounds = tx["resource_bounds"]
    resources = {"l1_gas": "L1_GAS", "l2_gas": "L2_GAS", "l1_data_gas": "L1_DATA"}
    same("V3 resource names", set(bounds), set(resources))
    packed = [uint(word(tx["tip"]), 64)]
    for name, label in resources.items():
        amount = uint(word(bounds[name]["max_amount"]), 64)
        price = uint(word(bounds[name]["max_price_per_unit"]), 128)
        packed.append(tag(label) << 192 | amount << 128 | price)
    return poseidon_hash_many(packed)


def transaction_hash(tx):
    """Only account transactions and the resources present in this 0.14.4 interval."""
    kind = tx["type"]
    require(kind in ("INVOKE", "DEPLOY_ACCOUNT"), "unsupported transaction")
    same("V3 version", word(tx["version"]), 3)
    if kind == "INVOKE":
        account = uint(word(tx["sender_address"]), 251)
        suffix = [poseidon_hash_many(words(tx[k])) for k in ("account_deployment_data", "calldata")]
        facts = words(tx.get("proof_facts", []))
        if facts:
            suffix.append(poseidon_hash_many(facts))
    else:
        require("proof_facts" not in tx, "unexpected deployment proof facts")
        from starkware.cairo.common.hash_state import compute_hash_on_elements as fold
        salt, key = word(tx["contract_address_salt"]), word(tx["class_hash"])
        data = words(tx["constructor_calldata"])
        account = fold([tag("STARKNET_CONTRACT_ADDRESS"), 0, salt, key, fold(data)]) % (2**251 - 256)
        suffix = [poseidon_hash_many(data), key, salt]
    nonce, fee = (tx[k + "_data_availability_mode"] for k in ("nonce", "fee"))
    require(nonce in ("L1", "L2") and fee in ("L1", "L2"), "unknown data availability mode")
    modes = int(nonce == "L2") << 32 | int(fee == "L2")
    digest = poseidon_hash_many([tag(kind.lower()), 3, account, bounds_hash(tx),
                                 poseidon_hash_many(words(tx["paymaster_data"])), tag("SN_MAIN"),
                                 word(tx["nonce"]), modes, *suffix])
    return digest, account


def complete_facts(tx, digest, n, expected_block, directory, feeder):
    """Recover omitted Invoke V3 proof_facts from the public sequencer record, never guess them."""
    require(tx["type"] == "INVOKE" and "proof_facts" not in tx, "payload hash differs")
    path = directory / f"facts-{n}-{hex(digest)}.json"
    cached = path.exists()
    if cached:
        record = json.loads(path.read_bytes())
    else:
        require(feeder, f"missing Invoke V3 facts at {n}, use --feeder")
        query = f"{feeder.rstrip('/')}/feeder_gateway/get_state_update?blockNumber={n}&includeBlock=true"
        req = urllib.request.Request(query, headers={"User-Agent": "hairy-cairo-os-check/1"})
        with urllib.request.urlopen(req, timeout=60) as res:
            block = json.load(res)["block"]
        same("feeder height", block["block_number"], n)
        matches = [row for row in block["transactions"] if word(row["transaction_hash"]) == digest]
        require(len(matches) == 1, "expected one matching feeder transaction")
        record = dict(block_hash=block["block_hash"], transaction=matches[0])
    same("feeder block", word(record["block_hash"]), expected_block)
    original = record["transaction"].copy()
    same("feeder transaction", word(original.pop("transaction_hash")), digest)
    same("feeder transaction type", original["type"], "INVOKE_FUNCTION")
    original["type"] = "INVOKE"
    original["resource_bounds"] = {k.lower(): v for k, v in original["resource_bounds"].items()}
    for mode in ("fee_data_availability_mode", "nonce_data_availability_mode"):
        original[mode] = ("L1", "L2")[uint(original[mode], 1)]
    supplied = original.pop("proof_facts")
    require(words(supplied), "missing feeder proof facts")
    same("feeder and RPC payload", original, tx)
    completed = dict(tx, proof_facts=supplied)
    same("transaction including supplied facts", transaction_hash(completed)[0], digest)
    if not cached:
        path.write_bytes(canonical(record))
    return completed


def receipt_leaf(tx_hash, receipt):
    """The protocol reserves a zero slot here even for receipts reporting nonzero L2 gas."""
    same("fee denomination", receipt["actual_fee"]["unit"], "FRI")
    amount = uint(word(receipt["actual_fee"]["amount"]), 128)
    same("L1 messages in December", receipt["messages_sent"], [])
    status = receipt["execution_status"]
    require(status in ("SUCCEEDED", "REVERTED"), "unknown receipt status")
    same("revert reason presence", "revert_reason" in receipt, status == "REVERTED")
    reason = starknet_keccak(receipt["revert_reason"]) if status == "REVERTED" else 0
    gas = receipt["execution_resources"]
    return poseidon_hash_many([tx_hash, amount, poseidon_hash_many([0]), reason, 0,
                               uint(gas["l1_gas"], 64), uint(gas["l1_data_gas"], 64)])


def event_leaf(tx_hash, event):
    keys, data = words(event["keys"]), words(event["data"])
    return poseidon_hash_many([word(event["from_address"]), tx_hash, len(keys), *keys, len(data), *data])


def pairs(rows, key, value):
    result = {word(r[key]): word(r[value]) for r in rows}
    require(len(result) == len(rows), "duplicate state key")
    return result


def state_changes(diff):
    for name in ("declared_classes", "deprecated_declared_classes", "replaced_classes", "migrated_compiled_classes"):
        same(name, diff[name], [])
    updates = diff["storage_diffs"]
    storage = {word(item["address"]): pairs(item["storage_entries"], "key", "value") for item in updates}
    require(len(storage) == len(updates) and all(storage.values()), "duplicate or empty storage diff")
    return (pairs(diff["deployed_contracts"], "address", "class_hash"),
            pairs(diff["nonces"], "contract_address", "nonce"), storage)


def state_commitment(deployed, nonces, storage):
    def packed(items):
        return [len(items), *(x for key in sorted(items) for x in (key, items[key]))]
    # Zero Sierra and legacy declarations. The following two words are protocol constants.
    data = [tag("STARKNET_STATE_DIFF0"), *packed(deployed), 0, 0, 1, 0, len(storage)]
    for address in sorted(storage):
        data.extend([address, *packed(storage[address])])
    data.extend(packed(nonces))
    length = len(deployed) + len(nonces) + sum(map(len, storage.values()))
    return poseidon_hash_many(data), length


def invocation(node, address, caller, name, calldata):
    same("account phase type", node["entry_point_type"], "CONSTRUCTOR" if name == "constructor" else "EXTERNAL")
    same("direct account phase", node["call_type"], "CALL")
    same("phase contract", word(node["contract_address"]), address)
    same("phase caller", word(node["caller_address"]), caller)
    same("phase selector", word(node["entry_point_selector"]), starknet_keccak(name))
    same("phase calldata", words(node["calldata"]), calldata)


def collect(node, events, deployments):
    address = word(node["contract_address"])
    if node["entry_point_type"] == "CONSTRUCTOR":
        require(address not in deployments, "duplicate constructor")
        deployments[address] = word(node["class_hash"])
    for event in node["events"]:
        index = uint(event["order"], 64)
        require(index not in events, "duplicate event order")
        events[index] = dict(from_address=address, keys=words(event["keys"]), data=words(event["data"]))
    for child in node["calls"]:
        collect(child, events, deployments)


def trace_projection(tx, receipt, root, account, sequencer):
    """Cross-check the account, fee and event fields visible in both views."""
    validation, fee = root["validate_invocation"], root["fee_transfer_invocation"]
    if tx["type"] == "INVOKE":
        data = words(tx["calldata"])
        invocation(validation, account, 0, "__validate__", data)
        execution = root["execute_invocation"]
        if receipt["execution_status"] == "REVERTED":
            same("reverted subtree", execution, {"revert_reason": receipt["revert_reason"]})
            phases = [validation, fee]
        else:
            invocation(execution, account, 0, "__execute__", data)
            phases = [validation, execution, fee]
    else:
        same("deployment address", word(receipt["contract_address"]), account)
        ctor = root["constructor_invocation"]
        data = words(tx["constructor_calldata"])
        invocation(ctor, account, 0, "constructor", data)
        key = word(tx["class_hash"])
        same("deployed class", word(ctor["class_hash"]), key)
        same("validation class", word(validation["class_hash"]), key)
        invocation(validation, account, 0, "__validate_deploy__", [key, word(tx["contract_address_salt"]), *data])
        phases = [ctor, validation, fee]
    transfer = receipt["events"][-1]
    same("fee event count", len(fee["events"]), 1)
    same("transfer keys", words(transfer["keys"]), [starknet_keccak("Transfer"), account, sequencer])
    amount = [word(receipt["actual_fee"]["amount"]), 0]
    same("transfer amount", words(transfer["data"]), amount)
    invocation(fee, word(transfer["from_address"]), account, "transfer", [sequencer, *amount])
    events, deployments = [], {}
    for node in phases:
        by_order = {}
        collect(node, by_order, deployments)
        require(set(by_order) == set(range(len(by_order))), "event order gap")
        events.extend(by_order[i] for i in range(len(by_order)))
    reported = [dict(from_address=word(e["from_address"]), keys=words(e["keys"]), data=words(e["data"]))
                for e in receipt["events"]]
    same("ordered events", events, reported)
    changes = state_changes(root["state_diff"])
    same("constructor and trace deployments", deployments, changes[0])
    same("sender nonce", changes[1][account], word(tx["nonce"]) + 1)
    return changes


def check_slot(updates, url, n, header, address, key, value):
    """Show an apparent extra write ends with the same value at both boundaries."""
    from starkware.crypto.signature.fast_pedersen_hash import pedersen_hash
    address, key = hex(address), hex(key)
    name = f"slot-{n}-{address}-{key}"
    path = updates / f"{name}.json.gz"
    if not path.exists():
        require(url, "missing proof of unchanged storage, use --starknet")
        params = dict(block_id={"block_number": n}, contract_addresses=[address],
                      contracts_storage_keys=[dict(contract_address=address, storage_keys=[key])])
        result = corpus.rpc(url, "starknet_getStorageProof", params)
        path.write_bytes(gzip.compress(canonical(result), mtime=0))
    proof = identity.read(updates, name)
    roots = proof["global_roots"]
    same("storage proof header", (word(roots["block_hash"]), global_root(roots)), header)
    require(address_leaves(roots, proof, [address], pedersen_hash)[address], "missing contract")
    root = word(proof["contracts_proof"]["contract_leaves_data"][0]["storage_root"])
    nodes, = proof["contracts_storage_proofs"]
    same("unchanged storage", paths(nodes, root, [key], pedersen_hash)[key], value)


def alias_changes(deployed, nonces, storage, previous):
    if 2 not in storage:
        return previous
    aliases = storage[2].copy()
    stop = aliases.pop(0)
    start = stop - len(aliases)
    require(aliases and start >= 128, "invalid alias counter")
    if previous is not None:
        same("alias counter", start, previous)
    same("alias sequence", sorted(aliases.values()), list(range(start, stop)))
    possible = set(deployed) | set(nonces) | set(storage)
    for addr, data in storage.items():
        if addr > 15:
            possible.update(data)
    require(set(aliases) <= possible and min(aliases) >= 128, "alias of unrelated key")
    return stop


def compare_storage(reported, storage, history, n, updates, url):
    same("stored block hash", storage[1], {n - 10: history[n - 10][0]})
    require(not {1, 2}.intersection(reported), "unexpected system write in transaction")
    for address, writes in storage.items():
        if address in (1, 2):
            continue
        for key, value in writes.items():
            same("net storage change", reported[address][key], value)
    unchanged = 0
    for address, writes in reported.items():
        for key, value in writes.items():
            if key not in storage.get(address, {}):
                for height in (n - 1, n):
                    check_slot(updates, url, height, history[height], address, key, value)
                unchanged += 1
    return unchanged


def check_block(block, traces, update, history, previous_alias, updates, url, feeder, config, *, txs_out=None):
    n = block["block_number"]
    same(f"state block at {n}", word(update["block_hash"]), word(block["block_hash"]))
    same(f"state root at {n}", word(update["new_root"]), word(block["new_root"]))
    deployed, nonces, storage = state_changes(update["state_diff"])
    state_hash, length = state_commitment(deployed, nonces, storage)
    same(f"state diff length at {n}", length, block["state_diff_length"])
    same(f"state diff at {n}", state_hash, word(block["state_diff_commitment"]))
    next_alias = alias_changes(deployed, nonces, storage, previous_alias)
    transactions, receipts, events = [], [], []
    payloads = {}
    constructors, seen_nonces, writes = {}, {}, {}
    count = Counter(nonces=len(nonces), storage_writes=sum(map(len, storage.values())), deployments=len(deployed))
    for pair, trace in zip(block["transactions"], traces, strict=True):
        tx, receipt, root = pair["transaction"], pair["receipt"], trace["trace_root"]
        digest, account = transaction_hash(tx)
        expected = word(receipt["transaction_hash"])
        if digest != expected:
            tx = complete_facts(tx, expected, n, word(block["block_hash"]), updates, feeder)
            digest, account = transaction_hash(tx)
        same(f"transaction hash at {n}", digest, expected)
        require(digest not in payloads, f"duplicate transaction at {n}")
        payloads[digest] = tx, account
        same("fee token configuration", config_hash(word(receipt["events"][-1]["from_address"])), config)
        if tx.get("proof_facts"):
            check_facts(tx["proof_facts"], n, history, config)
            count["proof_fact_transactions"] += 1
            count["proof_fact_words"] += len(tx["proof_facts"])
        same(f"trace transaction at {n}", digest, word(trace["transaction_hash"]))
        signature = words(tx["signature"])
        transactions.append(poseidon_hash_many([digest, *signature]))
        receipts.append(receipt_leaf(digest, receipt))
        events.extend(event_leaf(digest, event) for event in receipt["events"])
        made, changed, slots = trace_projection(tx, receipt, root, account, word(block["sequencer_address"]))
        seen_nonces.update(changed)
        for address, values in slots.items():
            writes.setdefault(address, {}).update(values)
        require(not constructors.keys() & made.keys(), "repeated deployment")
        constructors.update(made)
        count[tx["type"]] += 1
        count[receipt["execution_status"]] += 1
    same(f"deployed classes at {n}", constructors, deployed)
    same(f"nonce updates at {n}", seen_nonces, nonces)
    count["net_unchanged"] = compare_storage(writes, storage, history, n, updates, url)
    count["aliases"] = len(storage[2]) - 1 if 2 in storage else 0
    count["alias_blocks"] = int(2 in storage)
    same(f"transactions at {n}", len(transactions), block["transaction_count"])
    same(f"events at {n}", len(events), block["event_count"])
    for name, leaves in (("transaction", transactions), ("receipt", receipts), ("event", events)):
        same(f"{name} commitment at {n}", indexed_root(leaves), word(block[name + "_commitment"]))
        count[name + "s"] = len(leaves)
    if txs_out is not None:
        require(txs_out.keys().isdisjoint(payloads), f"duplicate transaction across blocks at {n}")
        txs_out.update(payloads)
    return count, next_alias, (deployed, nonces, storage)


def fetch_updates(directory, first, last, url):
    directory.mkdir(exist_ok=True, parents=True)
    for start in range(first, last + 1, 20):
        missing = [n for n in range(start, min(start + 20, last + 1)) if not (directory / f"{n}.json.gz").exists()]
        if not missing:
            continue
        require(url, "missing state updates, use --starknet")
        queries = [("starknet_getStateUpdate", [{"block_number": n}]) for n in missing]
        for n, row in zip(missing, corpus.batch(url, queries), strict=True):
            (directory / f"{n}.json.gz").write_bytes(gzip.compress(canonical(row), mtime=0))


def previous_headers(cache, updates, url, parent, old_hash):
    # The block-hash contract writes n - 10. Check earlier headers back from the pinned parent.
    numbers = [n for n in range(parent - 9, parent) if not (updates / f"header-{n}.json").exists()]
    if numbers:
        require(url, "missing block hash history, use --starknet")
        queries = [("starknet_getBlockWithTxHashes", [{"block_number": n}]) for n in numbers]
        for n, block in zip(numbers, corpus.batch(url, queries), strict=True):
            (updates / f"header-{n}.json").write_bytes(canonical(block))
    history = {}
    expected = old_hash
    for n in range(parent, parent - 10, -1):
        path = cache / f"{parent}-starknet_getBlockWithTxHashes.json" if n == parent else updates / f"header-{n}.json"
        block = json.loads(path.read_bytes())
        same("previous height", block["block_number"], n)
        same("previous hash", word(block["block_hash"]), expected)
        same("previous header", block_hash(block), expected)
        history[n] = expected, word(block["new_root"])
        expected = word(block["parent_hash"])
    return history


def verify(cache, updates, url, feeder, *, checked=None, diffs_out=None, txs_out=None):
    same("cairo-lang", version("cairo-lang"), json.loads(corpus.SNAPSHOT.read_text())["cairo_lang"])
    output = json.loads(corpus.BINDING.read_text())["output"]
    before, after, parent, last, old, new = map(word, output[:6])
    config = word(output[7])
    height, _, entries = identity.checked_inventory(cache) if checked is None else checked
    same("last height", height, last)
    fetch_updates(updates, parent + 1, last, url)
    history = previous_headers(cache, updates, url, parent, old)
    same("parent root", history[parent][1], before)
    previous_hash, previous_root, alias_counter = old, before, None
    counts, digest = Counter(blocks=0), hashlib.sha256()
    # Keep completed payloads private until the entire header chain reaches the pinned Core output.
    payloads = {} if txs_out is not None else None
    for n in range(parent + 1, last + 1):
        block, traces = [json.loads((cache / f"{n}-{method}.json").read_bytes()) for method in corpus.METHODS]
        update = identity.read(updates, n)
        same("height", block["block_number"], n)
        same(f"parent at {n}", word(block["parent_hash"]), previous_hash)
        same(f"old state at {n}", word(update["old_root"]), previous_root)
        previous_hash, previous_root = block_hash(block), word(block["new_root"])
        same(f"header at {n}", previous_hash, word(block["block_hash"]))
        history[n] = previous_hash, previous_root
        row, alias_counter, diff = check_block(block, traces, update, history, alias_counter, updates, url,
                                               feeder, config, txs_out=payloads)
        if diffs_out is not None:
            diffs_out[n] = diff
        digest.update(canonical([n, hex(previous_hash), row]) + b"\n")
        counts.update(row)
        counts["blocks"] += 1
        if counts["blocks"] % 100 == 0:
            print(f"checked through {n}", file=sys.stderr, flush=True)
    same("Core final state", previous_root, after)
    same("Core final hash", previous_hash, new)
    same("inventory blocks", counts["blocks"], len(entries))
    if txs_out is not None:
        same("transaction coverage", len(payloads), counts["transactions"])
        require(txs_out.keys().isdisjoint(payloads), "duplicate transaction in output")
        txs_out.update(payloads)
    return dict(first=parent + 1, last=last, **counts, observations_sha256=digest.hexdigest())


def main():
    p = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    p.add_argument("--cache", type=Path, required=True, help="December corpus cache")
    p.add_argument("--updates", type=Path, required=True, help="separate cache for state updates")
    p.add_argument("--starknet", help="Starknet RPC 0.10 endpoint for missing state updates")
    p.add_argument("--feeder", help="sequencer base URL for missing Invoke V3 facts")
    args = p.parse_args()
    print(json.dumps(verify(args.cache, args.updates, args.starknet, args.feeder), sort_keys=True))
    print("Block commitments checked. No signature or proof verification, state transition replay or OS execution check.")


if __name__ == "__main__":
    main()
