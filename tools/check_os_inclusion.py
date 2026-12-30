"""Check the pinned Ethereum header chain and account/storage proofs for the outer registration.

The trusted inputs are the block hashes in os-binding.json and os-snapshot.json.
No Ethereum consensus, execution or STARK verification. Reproduction uses read-only RPC.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import sys

import rlp
from eth_hash.auto import keccak
from trie import HexaryTrie

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_os_binding as binding  # noqa: E402
from check_os_binding import (  # noqa: E402
    CALL_PROXY, CORE_TAGS, CPU_SLOTS, EARLIER, IMPLEMENTATION, OFFSET, PAGES, require, rpc, same,
)

WITNESS = binding.BINDING.with_name("os-inclusion.json")
# Header through EIP-7685 at these blocks. Integer fields have no leading zero bytes.
FIELDS = ("parentHash sha3Uncles miner stateRoot transactionsRoot receiptsRoot logsBloom difficulty "
          "number gasLimit gasUsed timestamp extraData mixHash nonce baseFeePerGas withdrawalsRoot "
          "blobGasUsed excessBlobGas parentBeaconBlockRoot requestsHash").split()
QUANTITIES = set("difficulty number gasLimit gasUsed timestamp baseFeePerGas blobGasUsed excessBlobGas".split())


def raw(text):
    require(text.startswith("0x"), "expected hex bytes")
    return bytes.fromhex(text[2:])


def integer(data):
    return int.from_bytes(data, "big")


def header(block):
    return rlp.encode([int(block[key], 16) if key in QUANTITIES else raw(block[key]) for key in FIELDS])


def height(stamp):
    return int(stamp["blockNumber"], 16)


def stamps(pin):
    return [PAGES, pin["registration"], *EARLIER.values(), pin["update"]]


def heights(pin, core):
    return [*range(height(PAGES), height(pin["update"])+1), core["block"]]


def headers(pin, core, encoded):
    """Authenticate all three trie roots, including those in the unpinned intervening headers."""
    chain = {height(row): row["blockHash"] for row in stamps(pin)}
    same("checkpoint", pin["checkpoint"], core["block_hash"])
    chain[core["block"]] = core["block_hash"]
    previous = None
    result = {}
    for number, text in zip(heights(pin, core), encoded, strict=True):
        data = bytes.fromhex(text)
        fields = rlp.decode(data)
        same("header length", len(fields), len(FIELDS))
        h = dict(zip(FIELDS, fields, strict=True))
        same("header height", h["number"], rlp.sedes.big_endian_int.serialize(number))
        if number in chain:
            same("block hash", keccak(data), raw(chain[number]))
        if previous is not None and number != core["block"]:
            same("parent hash", h["parentHash"], previous)
        previous = keccak(data)
        result[number] = h
    return result


def named(tag):
    return integer(keccak(CORE_TAGS[tag].encode()))


def fact_slot(fact):
    # FactRegistry.verifiedFact is the mapping at slot zero in GPS and the page registry.
    return integer(keccak(binding.packed([fact, 0])))


def regular_page(aux):
    """Fact preimage from the signed CPU input. Rebuilding these cells is a separate check."""
    size, page_hash = aux[OFFSET+1:OFFSET+3]
    product = aux[OFFSET+3*aux[OFFSET]]
    fact = integer(keccak(binding.packed([0, binding.P, size, *aux[-2:], product, page_hash, 0])))
    return [fact, page_hash, product]


def claims(pin, core, calls):
    """Expected code hashes and named storage values, indexed by block and contract."""
    keys, aux, outputs, pages = calls
    addresses = pin["addresses"]
    same("Core address", addresses["core"], core["proxy"])
    same("Core implementation", addresses["impl"], core["implementation"])
    same("CPU selector", pin["cpu_index"], 7)
    registration = height(pin["registration"])
    cpu = pin["cpu_contracts"]
    facts = [fact_slot(int(key, 16)) for key in keys.values()]
    continuous = {fact_slot(row[0]): 1 for row in pages}
    result = {}

    def put(block, key, slots):
        if key in addresses:
            address, code = addresses[key], pin["keccak_runtime"][key]
        else:
            address, code = cpu[key]["address"], cpu[key]["keccak_runtime"]
        require((block, address) not in result, "duplicate account claim")
        result[block, address] = (key, raw(code), slots)

    put(height(PAGES), "page", continuous)
    put(height(PAGES), "gps", dict.fromkeys(facts, 0))
    put(registration, "gps", {
        3: int(addresses["boot"], 16),
        4: int(addresses["page"], 16),
        5: 8,
        integer(keccak(binding.packed([5]))) + pin["cpu_index"]: int(addresses["cpu"], 16),
        **dict.fromkeys(facts, 1),
    })
    put(registration, "page", {**continuous, fact_slot(regular_page(aux)[0]): 1})
    put(registration, "cpu", {i: int(cpu[name]["address"], 16) for i, name in enumerate(CPU_SLOTS)})
    same("CPU memory registry", cpu["memoryPageFactRegistry"]["address"].lower(), addresses["page"].lower())
    same("registry code", cpu["memoryPageFactRegistry"]["keccak_runtime"], pin["keccak_runtime"]["page"])
    for key in CPU_SLOTS:
        if key != "memoryPageFactRegistry":
            put(registration, key, {})
    for key in ("impl", "callproxy", "boot"):
        put(registration, key, {})

    def route(block):
        put(block, "proxy", {IMPLEMENTATION: int(addresses["callproxy"], 16),
                             CALL_PROXY: int(addresses["gps"], 16)})

    def starknet(block, state):
        start = named("STATE_STRUCT_TAG")
        put(block, "core", {
            IMPLEMENTATION: int(addresses["impl"], 16),
            named("VERIFIER_ADDRESS_TAG"): int(addresses["proxy"], 16),
            named("PROGRAM_HASH_TAG"): int(core["os"], 16),
            named("AGGREGATOR_PROGRAM_HASH_TAG"): int(core["aggregator_with_prefix"], 16),
            named("CONFIG_HASH_TAG"): int(pin["core_config"], 16),
            **{start+i: value for i, value in enumerate(state)},
        })

    route(registration)
    starknet(registration, binding.boundary(outputs[2], 0))
    for i, stamp in {**EARLIER, 5: pin["update"]}.items():
        block = height(stamp)
        starknet(block-1, binding.boundary(outputs[i], 0))
        starknet(block, binding.boundary(outputs[i], 1))
        route(block)
    route(core["block"])
    starknet(core["block"], binding.boundary(outputs[5], 1))
    return result


class Nodes(dict):
    """Only a node whose Keccak matches the requested reference can be read."""
    def __init__(self, encoded):
        items = [bytes.fromhex(x) for x in encoded]
        super().__init__((keccak(item), item) for item in items)
        same("unique witness nodes", len(self), len(items))
        self.used = set()

    def __getitem__(self, key):
        require(key in self, "missing trie proof node " + key.hex())
        self.used.add(key)
        return super().__getitem__(key)


def storage(wanted, blocks, db):
    total = 0
    for (block, address), (label, code, slots) in wanted.items():
        state = HexaryTrie(db, root_hash=blocks[block]["stateRoot"])
        account = state[keccak(raw(address))]
        require(account, f"missing {label} account")
        _, _, root, deployed = rlp.decode(account)
        same(label + " code", deployed, code)
        tree = HexaryTrie(db, root_hash=root)
        for position, value in slots.items():
            encoded = tree[keccak(position.to_bytes(32, "big"))]
            same(f"{label} at {block} slot {hex(position)}", encoded, rlp.encode(value) if value else b"")
            total += 1
    return total


def archive(pin, core, wanted, url):
    """Export unique proof nodes. Claimed values in eth_getProof responses are ignored."""
    def read_header(number):
        block = rpc(url, "eth_getBlockByNumber", [hex(number), False])
        return header(block).hex()

    def read_account(key):
        block, address = key
        slots = [hex(i) for i in wanted[key][2]]
        reply = rpc(url, "eth_getProof", [address, slots, hex(block)])
        nodes = reply["accountProof"] + [node for item in reply["storageProof"] for node in item["proof"]]
        return [raw(node).hex() for node in nodes if len(raw(node)) >= 32]

    with ThreadPoolExecutor(3) as pool:
        records = list(pool.map(read_header, heights(pin, core)))
        headers(pin, core, records)
        nodes = {node for group in pool.map(read_account, wanted) for node in group}
    return {"headers": records, "nodes": sorted(nodes)}


def verify(pin, core, wanted, witness):
    blocks = headers(pin, core, witness["headers"])
    db = Nodes(witness["nodes"])
    count = storage(wanted, blocks, db)
    require(db.used == db.keys(), "unused trie proof nodes")
    return len(blocks), len(wanted), count


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rpc", help="rebuild from a historical eth_getProof provider")
    parser.add_argument("--write", type=Path, help="write a freshly verified witness")
    args = parser.parse_args()
    if args.write and not args.rpc:
        parser.error("--write requires --rpc")
    pin = json.loads(binding.BINDING.read_text())
    core = json.loads(binding.SNAPSHOT.read_text())
    calls = binding.check_calls(pin, core, *binding.call_preimages(pin))
    wanted = claims(pin, core, calls)
    witness = archive(pin, core, wanted, args.rpc) if args.rpc else json.loads(WITNESS.read_text())
    blocks, accounts, slots = verify(pin, core, wanted, witness)
    print(f"Verified {blocks} headers, {accounts} account proofs and {slots} storage values.")
    if args.write:
        args.write.write_text(json.dumps(witness, indent=2) + "\n")


if __name__ == "__main__":
    main()
