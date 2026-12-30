"""Authenticate historical page, registration and Core receipts against the pinned headers."""
import argparse
import json
from pathlib import Path
import sys

import rlp
from eth_hash.auto import keccak
from trie import HexaryTrie

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_os_binding as binding  # noqa: E402
import check_os_inclusion as proofs  # noqa: E402
from check_os_binding import require, rpc, same  # noqa: E402
from check_os_inclusion import height, raw  # noqa: E402

WITNESS = binding.BINDING.with_name("os-receipts.json")


def envelope(tx):
    """Canonical block encoding for the transaction types in the five historical blocks."""
    kind = int(tx["type"], 16)
    require(0 <= kind <= 4, "unknown transaction type")
    nonce, gas, value = (int(tx[k], 16) for k in ("nonce", "gas", "value"))
    price = ([int(tx["gasPrice"], 16)] if kind < 2 else
             [int(tx[k], 16) for k in ("maxPriorityFeePerGas", "maxFeePerGas")])
    body = [nonce, *price, gas, raw(tx["to"]) if tx["to"] else b"", value, raw(tx["input"])]
    if kind:
        body.insert(0, int(tx["chainId"], 16))
        body.append([[raw(x["address"]), list(map(raw, x["storageKeys"]))] for x in tx["accessList"]])
    if kind == 3:
        body += [int(tx["maxFeePerBlobGas"], 16), list(map(raw, tx["blobVersionedHashes"]))]
    if kind == 4:
        body.append([[int(x["chainId"], 16), raw(x["address"])] +
                     [int(x[k], 16) for k in ("nonce", "yParity", "r", "s")]
                     for x in tx["authorizationList"]])
    body += [int(tx[k], 16) for k in ("v", "r", "s")]
    return (bytes([kind]) if kind else b"") + rlp.encode(body)


def receipt(row):
    kind = int(row["type"], 16)
    logs = [[raw(x["address"]), list(map(raw, x["topics"])), raw(x["data"])] for x in row["logs"]]
    data = [int(row["status"], 16), int(row["cumulativeGasUsed"], 16), raw(row["logsBloom"]), logs]
    return (bytes([kind]) if kind else b"") + rlp.encode(data)


def build_block(url, stamp, header):
    """Rebuild each complete trie, then retain only the selected paths."""
    block = rpc(url, "eth_getBlockByNumber", [stamp["blockNumber"], True])
    same("full block", block["hash"], stamp["blockHash"])
    receipts = rpc(url, "eth_getBlockReceipts", [stamp["blockNumber"]])
    txs, results = HexaryTrie({}), HexaryTrie({})
    selected = []
    for i, (tx, row) in enumerate(zip(block["transactions"], receipts, strict=True)):
        same("transaction index", int(tx["transactionIndex"], 16), i)
        same("receipt index", int(row["transactionIndex"], 16), i)
        same("receipt identifier", row["transactionHash"], tx["hash"])
        same("receipt envelope", row["type"], tx["type"])
        tx_bytes = envelope(tx)
        same("transaction identifier", keccak(tx_bytes), raw(tx["hash"]))
        if tx["hash"] == stamp["hash"]:
            selected.append(i)
        txs[rlp.encode(i)] = tx_bytes
        results[rlp.encode(i)] = receipt(row)
    index, = selected
    same("transactions root", txs.root_hash, header["transactionsRoot"])
    same("receipts root", results.root_hash, header["receiptsRoot"])
    key = rlp.encode(index)
    *branches, (path, value) = txs.get_proof(key)
    same("leaf transaction", keccak(value), raw(stamp["hash"]))
    # The leaf value already exists as an exact signed transaction in os-binding.json.
    nodes = [rlp.encode(x).hex() for x in [*branches, *results.get_proof(key)]]
    print(f'Block {height(stamp)} matched both roots for {len(receipts)} transactions, index {index}.',
          flush=True)
    return dict(index=index, path=path.hex(), nodes=nodes)


def build(pin, blocks, url):
    return [build_block(url, stamp, blocks[height(stamp)]) for stamp in proofs.stamps(pin)]


def read(stamp, header, tx, witness):
    """Read the same RLP index under both roots. Hash all trie nodes before using them."""
    value = envelope(tx)
    same("signed input", keccak(value), raw(stamp["hash"]))
    leaf = rlp.encode([bytes.fromhex(witness["path"]), value])
    db = proofs.Nodes(witness["nodes"] + [leaf.hex()])
    key = rlp.encode(witness["index"])
    included = HexaryTrie(db, root_hash=header["transactionsRoot"])[key]
    require(included == value, "transaction leaf")
    result = HexaryTrie(db, root_hash=header["receiptsRoot"])[key]
    require(db.used == db.keys(), "unused path nodes")
    require(result and result[0] == value[0] and result[0] in (2, 3), "receipt type")
    status, _, _, logs = rlp.decode(result[1:])
    same("transaction success", status, b"\x01")
    return [{"address": "0x"+address.hex(), "topics": ["0x"+x.hex() for x in topics],
             "data": "0x"+data.hex()} for address, topics, data in logs]


def verify(pin, core, blocks, rows):
    batch, registration, updates = binding.call_preimages(pin)
    calls = binding.check_calls(pin, core, batch, registration, updates)
    keys = ["pages", "registration", 2, 3, 5]
    txs = [batch, registration, *(updates[i] for i in keys[2:])]
    logs = {}
    for key, stamp, tx, row in zip(keys, proofs.stamps(pin), txs, rows, strict=True):
        logs[key] = read(stamp, blocks[height(stamp)], tx, row)
    binding.check_events(pin, calls, logs, proofs.regular_page(calls[1]))
    return sum(len(x) for x in logs.values())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rpc", help="rebuild both tries from full blocks and eth_getBlockReceipts")
    parser.add_argument("--write", type=Path, help="write fresh paths after verifying the events")
    args = parser.parse_args()
    if args.write and not args.rpc:
        parser.error("--write requires --rpc")
    pin = json.loads(binding.BINDING.read_text())
    core = json.loads(binding.SNAPSHOT.read_text())
    headers = json.loads(proofs.WITNESS.read_text())["headers"]
    blocks = proofs.headers(pin, core, headers)
    rows = build(pin, blocks, args.rpc) if args.rpc else json.loads(WITNESS.read_text())
    count = verify(pin, core, blocks, rows)
    print(f"Verified 5 transaction and receipt pairs containing {count} logs.")
    if args.write:
        args.write.write_text(json.dumps(rows, indent=2) + "\n")


if __name__ == "__main__":
    main()
