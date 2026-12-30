"""Reproduce the five published pages, one proof registration and three Core updates.

Use the cairo-lang environment of check_os_snapshot.py. The RPCs are read-only.
Only the observed layout, one-page tasks and KZG update are supported. No proof verification.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
from importlib.metadata import version
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tarfile
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_os_snapshot import MAIN_BUILTINS, SNAPSHOT, lean_words, rpc, same  # noqa: E402

BINDING = SNAPSHOT.with_name("os-binding.json")
P = 2**251 + 17 * 2**192 + 1
# CPU layout 7 (recursive_large_output), in GPS slot order. None marks an inactive slot.
WIDTHS = [1, 3, 1, 2, 5, 7, 16, 6, 1, 7, 7]
# (cells per instance, ratio in steps)
RATIOS = {"pedersen": (3, 128), "range_check": (1, 8), "bitwise": (5, 8), "poseidon": (6, 8)}
SLOTS = [name if name == "output" or name in RATIOS else None for name in MAIN_BUILTINS]
OFFSET = 21
MASK = sum(1 << i for i, name in enumerate(SLOTS) if name)
LOG_CPU_COMPONENT_HEIGHT = 4
PUBLIC_MEMORY_STEP = 16
# CpuFrilessVerifier.storageLayout, checked again at compilation.
CPU_SLOTS = (
    "oodsContractAddress", "pedersenPointsX", "pedersenPointsY",
    "poseidonPoseidonFullRoundKey0", "poseidonPoseidonFullRoundKey1", "poseidonPoseidonFullRoundKey2",
    "poseidonPoseidonPartialRoundKey0", "poseidonPoseidonPartialRoundKey1",
    "constraintPoly", "memoryPageFactRegistry", "merkleStatementContract", "friStatementContract",
)
GPS_SLOTS = ("bootloaderProgramContractAddress", "memoryPageFactRegistry", "cairoVerifierContractAddresses")
# StorageSlots.sol in both proxy deployments and the named storage in Starknet.sol.
IMPLEMENTATION = 0x177667240aeeea7e35eabe3a35e18306f336219e1386f7710a6bf8783f761b24
CALL_PROXY = 0x7184681641399eb4ad2fdb92114857ee6ff239f94ad635a1779978947b8843be
CORE_TAGS = {
    "STATE_STRUCT_TAG": "STARKNET_1.0_INIT_STARKNET_STATE_STRUCT",
    "VERIFIER_ADDRESS_TAG": "STARKNET_1.0_INIT_VERIFIER_ADDRESS",
    "PROGRAM_HASH_TAG": "STARKNET_1.0_INIT_PROGRAM_HASH_UINT",
    "AGGREGATOR_PROGRAM_HASH_TAG": "STARKNET_1.0_INIT_AGGREGATOR_PROGRAM_HASH_UINT",
    "CONFIG_HASH_TAG": "STARKNET_1.0_STARKNET_CONFIG_HASH",
}
# Additional transactions adjacent to the existing registration and update pins.
# Task numbers are one-based and refer to unpacked public output, not execution frames.
PAGES = dict(blockNumber="0x197dd90",
             hash="0x17b5c7bf0c6609011b663e2f5822dc0c1830e83f95429bb1ca7e693c223de191",
             blockHash="0xca10c33f9f636a865e0d2bd2ab9ca12104e1efe7cd51ffbd424b751a973fbcdb")
EARLIER = {
    2: dict(blockNumber="0x197dd9e",
            hash="0xdd0a61c32ec1de0761648e23575e0c1d0140673408321246428a79cb17fd10db",
            blockHash="0xf64303b72a63b72153aad56d3d3bad976f8bb2274df4e31a6db4e1261c61a06e"),
    3: dict(blockNumber="0x197dda0",
            hash="0xdf79788f7bb4a22e6ebddcc34f61a7186756a8370c55faadf720176918c6981b",
            blockHash="0xeb934e8ca7b2a426d9e83946eb8832a3b3a1b52eafb726afa9af108edce0ba2d"),
}


def require(ok, why):
    if not ok:
        raise ValueError(why)


def digest(data):
    from Crypto.Hash import keccak
    return "0x" + keccak.new(digest_bits=256, data=data).hexdigest()


def packed(values):
    return b"".join(v.to_bytes(32, "big") for v in values)


def words(payload):
    require(payload.startswith("0x") and (len(payload) - 2) % 64 == 0, "malformed ABI words")
    return [int(payload[i:i+64], 16) for i in range(2, len(payload), 64)]


def calldata(tx, signature):
    data = tx["input"]
    same("transaction selector", data[:10], digest(signature.encode())[:10])
    return words("0x" + data[10:])


def array(data, index, head):
    start = data[index] // 32
    require(data[index] % 32 == 0 and head <= start < len(data), "invalid array offset")
    end = start + 1 + data[start]
    require(end <= len(data), "short array")
    return data[start+1:end]


def layout(aux):
    """Check both the deployed layout's pointer tests and stronger properties of this sample."""
    require(len(aux) >= OFFSET + 1, "missing public input")
    same("layout", aux[4], int.from_bytes(b"recursive_large_output", "big"))
    same("PCs", aux[5:7], [1, 5])
    require(0 <= aux[1] < 50 and 0 <= aux[2] <= aux[3] < 2**16, "invalid step count or range limits")
    require(2 <= aux[7] and aux[7] + 22 <= aux[8] < 2**64, "execution bounds")
    steps = 2**aux[1]
    starts, stops = [], []
    j = 9
    for name in SLOTS:
        if name is None:
            starts.append(0)
            stops.append(0)
            continue
        lo, hi = aux[j:j+2]
        j += 2
        require(0 <= lo <= hi < 2**64, f"{name} order or 64-bit bounds")
        if name in RATIOS:
            width, ratio = RATIOS[name]
            require(steps % ratio == 0 and hi - lo <= width * (steps // ratio), f"{name} capacity")
            require((hi - lo) % width == 0, f"{name} alignment")
        starts.append(lo)
        stops.append(hi)
    end = aux[8]
    for name, lo, hi in zip(SLOTS, starts, stops):
        if name:
            require(end <= lo, f"{name} overlaps preceding segment")
            end = hi
    return starts, stops


def reservations(aux):
    """Check the observed relocation, including the unused tails of allocated builtins.

    layoutSpecificInit bounds uses. Exact adjacency is an additional property of this sample.
    The last capacity end is computed from the layout, with no next public base to check it.
    """
    starts, stops = layout(aux)
    steps = 2**aux[1]
    require(aux[7] + steps * 2**16 < 2**64, "initial fp plus step budget")
    end = aux[8]
    rows = {}
    for name, lo, hi in zip(SLOTS, starts, stops, strict=True):
        if name is None:
            continue
        same(name + " reservation start", lo, end)
        if name == "output":
            end = hi
        else:
            width, ratio = RATIOS[name]
            end = lo + width * (steps // ratio)
        require(hi <= end < 2**64, name + " reservation bounds")
        rows[name] = (lo, hi, end)
    return rows


def task_headers(tasks, aux):
    """One-page tree shape, headers and exact extent in registerGpsFacts."""
    require(tasks and len(aux) > OFFSET, "missing task metadata")
    count = tasks[0]
    require(0 < count < 10000 and len(tasks) == 1 + 5 * count, "task count or metadata shape")
    pages = count + 1
    require(aux[OFFSET] == pages and len(aux) == OFFSET + 4 * pages + 2, "page count or length")
    pairs = []
    out = aux[9] + 2
    for i in range(count):
        size, program_hash, tree_pairs, leaves, nodes = tasks[1+5*i:6+5*i]
        same("one-page tree", (tree_pairs, leaves, nodes), (1, 1, 0))
        require(2 < size < 2**20 + 2 and 0 < program_hash < P, "invalid output size or program")
        pos = OFFSET + 3 * (1 + i)
        same("task output page", aux[pos:pos+2], [out + 2, size - 2])
        pairs.extend([(out, size), (out + 1, program_hash)])
        out += size
    same("output stop", out, aux[10])
    return pairs


def padding_count(aux):
    """CpuVerifier.computePublicMemoryQuotient, cell accounting after checking the page shape."""
    trace_rows = 2**(aux[1] + LOG_CPU_COMPONENT_HEIGHT)
    capacity, remainder = divmod(trace_rows, PUBLIC_MEMORY_STEP)
    require(remainder == 0, "non-integral public memory capacity")
    sizes = [aux[OFFSET + 3*i + 1] for i in range(aux[OFFSET])]
    count = sum(sizes)
    require(all(0 < n < 2**30 for n in sizes) and count < 2**24 and count <= capacity,
            "public memory capacity")
    return capacity - count


def main_page(program, config, tasks, aux):
    """GPS registerPublicMemoryMainPage plus one-page task bookkeeping in registerGpsFacts."""
    starts, stops = layout(aux)
    headers = task_headers(tasks, aux)
    fp, ap, out = aux[7:10]
    require(len(program) < fp - 2, "program overlaps initial frame")
    pairs = [*enumerate(program, 1), (fp - 2, fp), (fp - 1, 0)]
    pairs.extend(enumerate(starts, fp))
    pairs.extend(enumerate(stops, ap - 11))
    pairs.extend([(out, config), (out + 1, tasks[0])])
    pairs.extend(headers)
    same("main page length", len(pairs), aux[OFFSET + 1])
    return pairs


def check_loader_fragments(pin, program=None):
    """Compare every instruction in the loader proofs, even in the offline controls."""
    sites = [(6, 12, "OsValidateFrame", "apWords"), (12, 41, "OsLoaderSelect", "words"),
             (41, 58, "OsLoaderSelect", "inputWords"), (58, 85, "OsValidate", "words"),
             (612, 613, "OsLoaderSelect", "carryWords"),
             (621, 630, "OsLoaderSelect", "siteWords"), (630, 631, "OsLoaderSelect", "callWords"),
             (631, 656, "OsLoaderSelect", "resultWords"),
             (656, 663, "OsLoaderSelect", "finishWords"),
             (663, 665, "OsLoaderSelect", "relocateWords"),
             (670, 671, "OsLoaderSelect", "splitWords"), (679, 723, "OsLoaderTables", "words"),
             (723, 746, "OsLoaderSelect", "setupWords"), (746, 752, "OsLoaderSelect", "closingWords"),
             (752, 757, "OsLoader", "beginWords"),
             (769, 785, "OsLoader", "testWords"), (785, 808, "OsLoaderSelect", "loopWords")]
    # Additional VM-only instructions for the local single-task run, including hash_chain.
    sites.extend((start, stop, None, None) for start, stop in
                 [(492, 512), (523, 534), (547, 553), (564, 612), (613, 621),
                  (665, 670), (671, 679), (757, 769)])
    saved = pin["loader_fragments"]
    same("loader sites", sorted(saved), sorted(str(i) for i, *_ in sites))
    for start, stop, module, name in sites:
        expected = [int(x, 16) for x in saved[str(start)]]
        same(f"loader length at {start}", len(expected), stop-start)
        if module is not None:
            same(f"loader {module}.{name}", lean_words(module, name), expected)
        if program is not None:
            same(f"loader word sequence at {start}", program[start:stop], expected)
    table = [int(x, 16) for x in saved["679"]]
    same("loader names", table[1:22:2], [int.from_bytes(n.encode(), "big") for n in MAIN_BUILTINS])
    same("loader widths", table[23::2], WIDTHS)
    for i, name in enumerate(MAIN_BUILTINS):
        if name in RATIOS:
            same(name + " width", WIDTHS[i], RATIOS[name][0])


def page_product(pairs, z, alpha):
    require(0 <= z < P and 0 <= alpha < P, "invalid page challenge")
    prod = 1
    for addr, val in pairs:
        require(0 <= addr < 2**64 and 0 <= val < P, "noncanonical public cell")
        prod = (prod * (z - addr - alpha * val)) % P
    return prod


def fact(program, transition):
    return digest(packed([program, transition]))


def fact_program(core, marker):
    """Starknet.updateStateInternal selects the fact program from output word 6."""
    os_hash = int(core["os"], 16)
    if marker == 0:
        return os_hash
    same("embedded OS", marker, os_hash)
    return int(core["aggregator_with_prefix"], 16)


def match_task(tasks, aux, program, size, transition):
    """Resolve the program + output fact uniquely, before testing the observed index."""
    matches = [i for i in range(1, tasks[0]+1)
               if tasks[5*i-3] == program and aux[OFFSET+3*i+2] == transition]
    require(len(matches) == 1, "missing or ambiguous program and output pair")
    i = matches[0]
    same("unpacked size", tasks[5*i-4], size+2)
    return i


def check_output(pin, core, tasks, aux, i, output):
    require(len(output) >= 12 and all(0 <= x < P for x in output), "invalid Core words")
    require(output[2] < output[3], "non-increasing Core height")
    same("config and flags", output[7:10], [int(pin["core_config"], 16), 1, 0])
    program = fact_program(core, output[6])
    transition = int(digest(packed(output)), 16)
    same("unique unpacked task", match_task(tasks, aux, program, len(output), transition), i)
    same("observed route", program, int(core["aggregator_with_prefix"], 16))
    addr = aux[OFFSET+3*i]
    same("Core output page product", page_product(enumerate(output, addr), *aux[-2:]),
         aux[OFFSET + 3*aux[OFFSET] + i])
    return fact(program, transition)


def task_facts(pin, core):
    """Derive GPS keys from pinned public inputs, before checking transaction preimages."""
    tasks, aux, output = ([int(x, 16) for x in pin[key]]
                          for key in ("task_metadata", "aux_input", "output"))
    reservations(aux)
    task_headers(tasks, aux)
    padding_count(aux)
    identifiers = [int(core[k], 16) for k in ("os", "aggregator", "aggregator_with_prefix")]
    require(len(set(identifiers)) == 3 and all(0 < x < P for x in identifiers),
            "invalid or indistinguishable program identifiers")
    same("unpacked output count", tasks[0], 5)
    keys = {i: fact(tasks[5*i-3], aux[OFFSET+3*i+2]) for i in range(1, tasks[0]+1)}
    require(len(set(keys.values())) == len(keys), "ambiguous GPS facts")
    same("aggregator pages", [i for i in keys if tasks[5*i-3] == int(core["aggregator_with_prefix"], 16)],
         [2, 3, 5])
    same("transition", digest(packed(output)), pin["transition"])
    same("SHARP fact", check_output(pin, core, tasks, aux, 5, output), pin["sharp"])
    return keys


def continuous_pages(data, aux):
    """Decode the observed registerContinuousPageBatch ABI in order, without aliasing."""
    n = aux[OFFSET]-1
    require(data[:2] == [32, n] and len(data) >= 2+n, "batch length or offset")
    cursor = 2+n
    outputs, events = {}, []
    z, alpha = aux[-2:]
    for i in range(1, n+1):
        same("page tuple offset", data[1+i], 32*(cursor-2))
        pos = OFFSET+3*i
        addr, size, encoded_hash = aux[pos:pos+3]
        same("page header", data[cursor:cursor+6], [addr, 160, z, alpha, P, size])
        cursor += 6
        values = data[cursor:cursor+size]
        same("continuous page size", len(values), size)
        prod = page_product(enumerate(values, addr), z, alpha)
        same("continuous page product", prod, aux[OFFSET+3*(n+1)+i])
        same("continuous page hash", int(digest(packed(values)), 16), encoded_hash)
        key = digest(packed([1, P, size, z, alpha, prod, encoded_hash, addr]))
        events.append([int(key, 16), encoded_hash, prod])
        outputs[i] = values
        cursor += size
    same("batch end", cursor, len(data))
    return outputs, events


def blob_hashes(output):
    """Compare commitment encodings with tx.blobVersionedHashes. No proof evaluation."""
    n = output[11]
    same("observed blob count", n, 2)
    end = 12+4*n
    require(len(output) >= end+2, "truncated KZG segment")
    require(all(0 <= x < 2**128 for x in output[12+2*n:end]), "evaluation limb")
    require(end + 1 + output[end] < len(output), "truncated messages")
    next_offset = end + 1 + output[end]
    same("message extent", next_offset + 1 + output[next_offset], len(output))
    hashes = []
    for j in range(12, 12+2*n, 2):
        lo, hi = output[j:j+2]
        require(0 <= lo < 2**192 and 0 <= hi < 2**192, "commitment limb")
        commitment = hi.to_bytes(24, "big") + lo.to_bytes(24, "big")
        hashes.append("0x01" + hashlib.sha256(commitment).hexdigest()[2:])
    return hashes


def update_output(tx):
    data = calldata(tx, "updateStateKzgDA(uint256[],bytes[])")
    output = array(data, 0, 2)
    require(len(output) >= 12, "short Core output")
    same("blob commitments", blob_hashes(output), tx["blobVersionedHashes"])
    n = output[11]
    head = 3+len(output)
    same("KZG offsets", data[:2], [64, head*32])
    same("KZG array size", len(data)-head, 1+4*n)
    same("proof count", data[head], n)
    for i in range(n):
        offset = n+3*i
        same("proof offset", data[head+1+i], 32*offset)
        start = head+1+offset
        require(data[start] == 48 and data[start+2] % (1 << 128) == 0, "proof length or padding")
    return output


def check_log_context(tx, receipt):
    same("receipt index", receipt["transactionIndex"], tx["transactionIndex"])
    previous = -1
    for event in receipt["logs"]:
        for key in ("blockHash", "blockNumber", "transactionIndex", "transactionHash"):
            same("log "+key, event[key], receipt[key])
        index = int(event["logIndex"], 16)
        require(event["removed"] is False and previous < index, "removed or unordered log")
        previous = index


def boundary(output, side):
    """The previous or new root, height and block hash from a Core output."""
    return output[side:6:2]


def signed_hash(tx, kind, destination, chain_id):
    """Re-encode an included transaction, without blob sidecars. Only one creation uses legacy RLP."""
    from eth_account.typed_transactions import TypedTransaction

    same("transaction type", int(tx["type"], 16), kind)
    if destination is None:
        same("creation destination", tx["to"], None)
    else:
        same("destination", tx["to"].lower(), destination.lower())
    if kind == 0:
        import rlp
        require(destination is None and (int(tx["v"], 16)-35)//2 == chain_id, "legacy creation chain ID")
        return digest(rlp.encode([int(tx[k], 16) for k in ("nonce", "gasPrice", "gas")] +
                                 [b"", int(tx["value"], 16), bytes.fromhex(tx["input"][2:])] +
                                 [int(tx[k], 16) for k in ("v", "r", "s")]))
    same("chain ID", int(tx["chainId"], 16), chain_id)
    same("observed access list", tx["accessList"], [])
    fields = "type chainId nonce maxPriorityFeePerGas maxFeePerGas gas value accessList v r s"
    if kind == 3:
        fields += " maxFeePerBlobGas blobVersionedHashes"
    body = {key: tx[key] for key in fields.split()}
    body.update(to=b"" if destination is None else bytes.fromhex(tx["to"][2:]), data=tx["input"])
    return digest(TypedTransaction.from_dict(body).encode())


def call_preimages(pin):
    """Restore standard RPC input hex from one selector and a list of 256-bit words."""
    rows = {}
    for name, record in pin["signed_calls"].items():
        tx = record.copy()
        tx["input"] = tx.pop("selector") + packed(int(x, 16) for x in tx.pop("words")).hex()
        rows[name] = tx
    same("pinned calls", sorted(rows), ["2", "3", "5", "pages", "registration"])
    return rows["pages"], rows["registration"], {i: rows[str(i)] for i in (2, 3, 5)}


def registration_input(data, pin):
    """All four dynamic arguments have contiguous, separate ABI tails in the observed call."""
    require(len(data) >= 5, "short registration head")
    same("CPU ID", data[4], pin["cpu_index"])
    cursor = 5
    for index in range(4):
        same("registration offset", data[index], 32 * cursor)
        values = array(data, index, 5)
        if index >= 2:
            key = ("task_metadata", "aux_input")[index-2]
            same(key, list(map(hex, values)), pin[key])
        cursor += 1 + len(values)
    same("registration extent", cursor, len(data))


def check_calls(pin, core, batch, proof, updates):
    """The same transaction-to-output checks run offline and on fresh archive observations."""
    def verify(tx, stamp, dest, kind):
        actual = signed_hash(tx, kind, pin["addresses"][dest], core["chain_id"])
        same(dest + " transaction identifier", actual, stamp["hash"])

    verify(batch, PAGES, "page", 2)
    verify(proof, pin["registration"], "proxy", 2)
    data = calldata(proof, "verifyProofAndRegister(uint256[],uint256[],uint256[],uint256[],uint256)")
    registration_input(data, pin)
    tasks, aux = array(data, 2, 5), array(data, 3, 5)
    keys = task_facts(pin, core)
    entries = calldata(batch, "registerContinuousPageBatch((uint256,uint256[],uint256,uint256,uint256)[])")
    outputs, continuous = continuous_pages(entries, aux)
    same("last output", list(map(hex, outputs[5])), pin["output"])
    stamps = {**EARLIER, 5: pin["update"]}
    same("Core task indices", sorted(updates), list(stamps))
    prior = None
    for i, stamp in stamps.items():
        verify(updates[i], stamp, "core", 3)
        output = update_output(updates[i])
        same(f"task {i} output words", output, outputs[i])
        same(f"task {i} key", check_output(pin, core, tasks, aux, i, output), keys[i])
        if prior is not None:
            same("Core update continuity", boundary(output, 0), prior)
        prior = boundary(output, 1)
    return keys, aux, outputs, continuous


def validate(pin, core, program):
    def read(key):
        return [int(x, 16) for x in pin[key]]

    tasks, aux = map(read, ("task_metadata", "aux_input"))
    same("checkpoint", pin["checkpoint"], core["block_hash"])
    same("Core", pin["addresses"]["core"], core["proxy"])
    same("implementation", pin["addresses"]["impl"], core["implementation"])
    same("registered program size", len(program), 1182)
    same("registered program", digest(packed(program)), pin["loader_words_keccak"])
    check_loader_fragments(pin, program)
    pairs = main_page(program, int(pin["loader_config"], 16), tasks, aux)
    same("padding pair", aux[19:21], list(pairs[0]))
    page_hash = int(digest(packed(x for pair in pairs for x in pair)), 16)
    same("main page hash", page_hash, aux[OFFSET + 2])
    z, alpha = aux[-2:]
    prod = page_product(pairs, z, alpha)
    same("main page product", prod, aux[OFFSET + 3 * aux[OFFSET]])
    fact = int(digest(packed([0, P, len(pairs), z, alpha, prod, page_hash, 0])), 16)
    task_facts(pin, core)
    return [fact, page_hash, prod]


def check_events(pin, calls, records, expected_page):
    """Compare the same selected events from archive RPCs or authenticated receipt paths."""
    addresses = pin["addresses"]
    _, aux, outputs, continuous = calls

    def events(logs, emitter, signature):
        return [words(row["data"]) for row in logs if row["address"].lower() == addresses[emitter].lower()
                and row["topics"] == [digest(signature.encode())]]

    same("continuous page events", events(records["pages"], "page",
         "LogMemoryPageFactContinuous(bytes32,uint256,uint256)"), continuous)
    for i in (2, 3, 5):
        logs = records[i]
        same("Core transition", events(logs, "core", "LogStateTransitionFact(bytes32)"),
             [[aux[OFFSET+3*i+2]]])
        same("Core update", events(logs, "core", "LogStateUpdate(uint256,int256,uint256)"),
             [boundary(outputs[i], 1)])
    same("page event", events(records["registration"], "page", "LogMemoryPageFactRegular(bytes32,uint256,uint256)"),
         [expected_page])
    hashes = [aux[OFFSET + 3*i + 2] for i in range(1, aux[OFFSET])]
    same("GPS outputs", events(records["registration"], "gps", "LogMemoryPagesHashes(bytes32,bytes32[])"),
         [[value, 64, 1, value] for value in hashes])


def check_rpc(pin, core, url):
    addresses = pin["addresses"]
    updates = {**EARLIER, 5: pin["update"]}
    stamps = {"pages": PAGES, "registration": pin["registration"], **updates}
    heights = [int(stamp["blockNumber"], 16) for stamp in stamps.values()]
    require(heights == sorted(set(heights)) and heights[-1] <= core["block"], "transaction order")

    def get(method, *args):
        return rpc(url, "eth_" + method, list(args))

    def transaction(key, to):
        stamp = pin["creation"][key] if to is None else stamps[key]
        tx = get("getTransactionByHash", stamp["hash"])
        receipt = get("getTransactionReceipt", stamp["hash"])
        block = get("getBlockByNumber", stamp["blockNumber"], False)
        for field in ("hash", "blockHash", "blockNumber"):
            expected = stamp[field]
            same(key, tx[field], expected)
            same(key, receipt["transactionHash" if field == "hash" else field], expected)
        same("canonical block", block["hash"], stamp["blockHash"])
        same("block number", block["number"], stamp["blockNumber"])
        same("included transaction", block["transactions"][int(tx["transactionIndex"], 16)], tx["hash"])
        if to is None:
            kind = 0 if key == "proxy" else 2
            same(key + " creation transaction", signed_hash(tx, kind, None, core["chain_id"]), stamp["hash"])
            same(key + " creation input", digest(bytes.fromhex(tx["input"][2:])), stamp["input_keccak"])
            same("creation receipt", receipt["to"], None)
            same(key + " created address", receipt["contractAddress"].lower(), addresses[key].lower())
        else:
            same(key, tx["to"].lower(), addresses[to].lower())
            same("receipt destination", receipt["to"].lower(), addresses[to].lower())
        same(key, receipt["status"], "0x1")
        check_log_context(tx, receipt)
        return tx, receipt["logs"], block["parentHash"]

    same("chain", int(get("chainId"), 16), core["chain_id"])
    with ThreadPoolExecutor(4) as pool:
        pages = pool.submit(transaction, "pages", "page")
        proof_tx = pool.submit(transaction, "registration", "proxy")
        changes = {i: pool.submit(transaction, i, "core") for i in updates}
        batch, page_logs, _ = pages.result()
        proof, registrations, parent = proof_tx.result()
        changes = {i: job.result() for i, job in changes.items()}
    same("page batch immediately precedes registration", batch["blockHash"], parent)
    keys, aux, outputs, continuous = check_calls(
        pin, core, batch, proof, {i: tx for i, (tx, _, _) in changes.items()})

    def ref(block):
        return {"blockHash": block, "requireCanonical": True}

    def call(key, signature, block, arg=""):
        tx = {"to": addresses[key], "data": digest(signature.encode())[:10] + arg}
        return words(get("call", tx, ref(block)))

    def slot(key, pos, block):
        return int(get("getStorageAt", addresses[key], hex(pos), ref(block)), 16)

    at = proof["blockHash"]
    program = call("boot", "getCompiledProgram()", at)
    expected_page = validate(pin, core, program)
    check_events(pin, (keys, aux, outputs, continuous),
                 {"pages": page_logs, "registration": registrations,
                  **{i: logs for i, (_, logs, _) in changes.items()}}, expected_page)
    hashes = [aux[OFFSET + 3*i + 2] for i in range(1, aux[OFFSET])]

    def check_code(name):
        code = get("getCode", addresses[name], ref(at))
        same(name, digest(bytes.fromhex(code[2:])), pin["keccak_runtime"][name])

    def cpu_dependency(index, field):
        target = pin["cpu_contracts"][field]
        same(field, slot("cpu", index, at), int(target["address"], 16))
        code = get("getCode", target["address"], ref(at))
        require(len(code) > 2, "empty CPU dependency")
        same(field + " code", digest(bytes.fromhex(code[2:])), target["keccak_runtime"])

    def addr(name):
        return int(addresses[name], 16)

    def state(block, expected):
        for fn, value in zip(("stateRoot()", "stateBlockNumber()", "stateBlockHash()"), expected, strict=True):
            same(fn, call("core", fn, block), [value])

    def routing(block, i=None):
        same("SHARP logic", call("proxy", "implementation()", block), [addr("callproxy")])
        same("GPS target", call("proxy", "callProxyImplementation()", block), [addr("gps")])
        if i is not None:
            pos = int(digest(CORE_TAGS["VERIFIER_ADDRESS_TAG"].encode()), 16)
            same("Core verifier", slot("core", pos, block), addr("proxy"))
            for fn, expected in [("implementation()", addr("impl")), ("programHash()", int(core["os"], 16)),
                                 ("aggregatorProgramHash()", int(core["aggregator_with_prefix"], 16)),
                                 ("configHash()", int(pin["core_config"], 16))]:
                same(fn, call("core", fn, block), [expected])
            state(block, boundary(outputs[i], 1))
            same("Core registry query", call("proxy", "isValid(bytes32)", block, keys[i][2:]), [1])

    def page_registry(i):
        page_key = f"{continuous[i-1][0]:064x}"
        same("registered continuous page", call("page", "isValid(bytes32)", parent, page_key), [1])
        same("prior registration", call("gps", "localIsValid(bytes32)", parent, keys[i][2:]), [0])
        same("local registration", call("gps", "localIsValid(bytes32)", at, keys[i][2:]), [1])
        if i in updates:
            for alternative in ("os", "aggregator"):
                other = fact(int(core[alternative], 16), hashes[i-1])
                same("substituted program", call("gps", "localIsValid(bytes32)", at, other[2:]), [0])

    def registry():
        same("registered main page", call("page", "isValid(bytes32)", at, f"{expected_page[0]:064x}"), [1])
        same("bootloader", slot("gps", 3, at), addr("boot"))
        same("memory pages", slot("gps", 4, at), addr("page"))
        require(pin["cpu_index"] < slot("gps", 5, at), "CPU ID outside registry")
        same("selected CPU", slot("gps", int(digest(packed([5])), 16) + pin["cpu_index"], at), addr("cpu"))
        same("layout", call("cpu", "getLayoutInfo()", at), [OFFSET, MASK])
        same("loader config", call("gps", "getBootloaderConfigHash()", at), [int(pin["loader_config"], 16)])

    with ThreadPoolExecutor(5) as pool:
        checks = [pool.submit(check_code, name) for name in addresses] + [pool.submit(registry)]
        checks.extend(pool.submit(transaction, name, None) for name in addresses)
        checks.extend(pool.submit(cpu_dependency, i, field) for i, field in enumerate(CPU_SLOTS))
        checks.extend(pool.submit(page_registry, i) for i in keys)
        checks.extend([pool.submit(routing, at), pool.submit(routing, pin["checkpoint"], 5)])
        for i, stamp in updates.items():
            checks.append(pool.submit(routing, stamp["blockHash"], i))
            checks.append(pool.submit(state, changes[i][2], boundary(outputs[i], 0)))
        for check in checks:
            check.result()
    print(f"Matched 8 creation transactions, 12 CPU dependencies, 5 continuous pages, main page, "
          f"5 local GPS facts and 3 prefixed aggregator "
          f"updates through Starknet block {outputs[5][3]} against RPC.")
    return program


def rebuild(pin, core, repo):
    """Rebuild the outer program and all four components of the config at a pinned revision."""
    same("cairo-lang", version("cairo-lang"), core["cairo_lang"])
    from starkware.cairo.bootloaders.hash_program import HashFunction, compute_program_hash_chain
    from starkware.cairo.common.cairo_blake2s.blake2s_utils import calculate_blake2s_hash_from_felt252s
    from starkware.cairo.common.hash_state import compute_hash_on_elements as fold
    from starkware.cairo.lang.compiler.program import Program
    from starkware.cairo.lang.vm.crypto import poseidon_hash_many

    tree = subprocess.check_output(["git", "--no-replace-objects", "-C", repo, "archive",
                                    pin["loader_source"], "src/starkware/cairo"])
    with tempfile.TemporaryDirectory() as tmp:
        with tarfile.open(fileobj=io.BytesIO(tree)) as archive:
            archive.extractall(tmp, filter="data")
        src = Path(tmp) / "src"
        boot = src / "starkware/cairo/bootloaders"
        circuit = boot / "circuit_applicative_bootloader"

        def build(name):
            raw = subprocess.check_output([sys.executable, "-I", "-m", "starkware.cairo.lang.compiler.cairo_compile",
                                           boot / (name + ".cairo"), "--proof_mode", "--no_debug_info",
                                           "--cairo_path", src],
                                          cwd=tmp, env={**os.environ, "CAIRO_PATH": ""})
            return Program.Schema().loads(raw.decode())

        loader = build("bootloader/bootloader")
        same("outer loader builtin order", list(loader.builtins), MAIN_BUILTINS)
        validate(pin, core, loader.data)
        supported = json.loads((boot / "bootloader/supported_program_hashes.json").read_text())
        simple = []
        for name in ["simple_bootloader", "no_builtin_simulation_simple_bootloader"]:
            program = build("simple_bootloader/" + name)
            same(name + " builtin order", list(program.builtins), MAIN_BUILTINS)
            simple.extend([poseidon_hash_many(program.data), calculate_blake2s_hash_from_felt252s(
                data=program.data, encode=True, prime=program.prime, little_endian=False)])
        same("simple loaders", list(map(hex, simple)), supported["supported_simple_bootloader_hash_list"])
        app = build("circuit_applicative_bootloader/circuit_applicative_bootloader")
        same("applicative builtin order", list(app.builtins), MAIN_BUILTINS)
        app_hash = compute_program_hash_chain(app, HashFunction.BLAKE)
        same("circuit applicative loader", hex(app_hash), supported["circuit_applicative_bootloader_program_hash"])
        registry = json.loads((circuit / "production_circuit_registry.json").read_text())
        verifier = json.loads((circuit / "circuit_verifier_program_hash.json").read_text())

        def circuit_hash(key):
            return fold([int(w, 16) for row in registry[key] for w in row["circuit_hash"]])

        commitment = fold([int(verifier["circuit_verifier_program_hash"], 16), circuit_hash("multiverifiers"),
                           circuit_hash("leaf_verifiers")])
        same("applicative config", hex(commitment), supported["circuit_applicative_config_commitment"])
        verifiers = [int(x, 16) for x in supported["supported_cairo_verifier_program_hashes"]]
        config = fold([fold(simple), app_hash, commitment, fold(verifiers)])
        same("combined config", config, int(pin["loader_config"], 16))
        print(f"Rebuilt {len(loader.data)} outer words, two simple loaders, applicative loader, config and main page.")
        return loader.data


def compare_runtime(bytecode, chain, immutables):
    """Check compiler-designated immutable operands against independent constructor values."""
    obj = bytearray.fromhex(bytecode["object"])
    same("runtime length", len(obj), len(chain))
    same("immutable IDs", sorted(bytecode["immutableReferences"]), sorted(immutables))
    for uid, refs in bytecode["immutableReferences"].items():
        require(refs, "missing immutable operand")
        for ref in refs:
            i = ref["start"]
            require(ref["length"] == 32 and 0 < i <= len(obj) - 85 and obj[i-1] == 0x7f
                    and not any(obj[i:i+32]), "expected an empty immutable PUSH32 operand")
            obj[i:i+32] = packed([immutables[uid]])
    require(obj[-53:-43] == bytes.fromhex("a2646970667358221220") and obj[-2:] == b"\x00\x33",
            "unrecognized solc metadata")
    obj[-43:-11] = chain[-43:-11]
    require(obj == chain, "Solidity executable byte mismatch")


def creation_args(evm, creation, chain):
    """Locate the unique serialized runtime within init code. Some proxies have trailing data."""
    init = bytearray.fromhex(evm["bytecode"]["object"])
    runtime = bytes.fromhex(evm["deployedBytecode"]["object"])
    require(len(runtime) >= 53 and init.count(runtime) == 1, "expected one embedded runtime")
    end = init.index(runtime) + len(runtime)
    # The same metadata digest as the deployed runtime. The immutable slots here must stay empty.
    init[end-43:end-11] = chain[-43:-11]
    require(creation.startswith(init), "Solidity creation code mismatch")
    return words("0x" + creation[len(init):].hex())


def constructor(pin, key, args):
    """Check the selected route and the expected immutable values by Solidity variable name."""
    addresses = {k: int(v, 16) for k, v in pin["addresses"].items()}
    if key == "gps":
        same("GPS constructor length", len(args), 15)
        same("GPS configuration", args[:4],
             [addresses["boot"], addresses["page"], 6*32, int(pin["loader_config"], 16)])
        same("GPS verifier count", args[6], 8)
        require(0 <= pin["cpu_index"] < args[6], "GPS constructor CPU index")
        same("GPS selected CPU", args[7+pin["cpu_index"]], addresses["cpu"])
        return {"bootloaderConfigHash_": args[3]}
    if key == "cpu":
        links = pin["cpu_contracts"]
        same("CPU fields", sorted(links), sorted(CPU_SLOTS))
        slots = [int(links[name]["address"], 16) for name in CPU_SLOTS]
        same("shared memory registry", slots[9], addresses["page"])
        same("shared registry code", links[CPU_SLOTS[9]]["keccak_runtime"], pin["keccak_runtime"]["page"])
        # Seven head words followed by the eight-element auxPolynomials array.
        same("CPU constructor", args,
             [7*32, slots[0], slots[9], slots[10], slots[11], 96, 30, 8, slots[8], *slots[1:8]])
        return {"numSecurityBits": args[5], "minProofOfWorkBits": args[6]}
    same(key + " constructor", args, [0] if key in ("proxy", "core") else [])
    if key == "impl":
        return {"this_": addresses[key]}
    if key == "callproxy":
        return {"this_": addresses[key], "fullyRenouncable": 0}
    return {}


def deployed_fields(key, result, compiled, values):
    """Resolve immutable IDs and storage slots from this compilation, including inherited fields."""
    variables = [v for source in result["sources"].values() for contract in source["ast"]["nodes"]
                 if contract["nodeType"] == "ContractDefinition" for v in contract["nodes"]
                 if v["nodeType"] == "VariableDeclaration" and v.get("mutability") == "immutable"]
    same(key + " immutables", sorted(v["name"] for v in variables), sorted(values))
    if key in ("cpu", "gps", "page"):
        slots = {x["label"]: (int(x["slot"]), x["offset"]) for x in compiled["storageLayout"]["storage"]}
        if key in ("gps", "page"):
            same(key + " fact mapping", slots["verifiedFact"], (0, 0))
    if key in ("cpu", "gps"):
        fields, base = (CPU_SLOTS, 0) if key == "cpu" else (GPS_SLOTS, 3)
        for i, field in enumerate(fields, base):
            same(field + " slot and byte offset", slots[field], (i, 0))
    contracts = {c["name"]: c["nodes"] for source in result["sources"].values()
                 for c in source["ast"]["nodes"] if c["nodeType"] == "ContractDefinition"}
    if key in ("core", "proxy", "callproxy"):
        refs = {v["name"]: v["value"]["value"] for v in contracts["StorageSlots"]
                if v["nodeType"] == "VariableDeclaration" and v["name"] in
                ("IMPLEMENTATION_SLOT", "CALL_PROXY_IMPL_SLOT")}
        same(key + " implementation slot", int(refs["IMPLEMENTATION_SLOT"], 16), IMPLEMENTATION)
        same(key + " call proxy slot", int(refs["CALL_PROXY_IMPL_SLOT"], 16), CALL_PROXY)
    if key == "impl":
        tags = {v["name"]: v["value"]["value"] for v in contracts["Starknet"]
                if v["nodeType"] == "VariableDeclaration" and v["name"] in CORE_TAGS}
        same("Core named storage", tags, CORE_TAGS)
        state, = [v for v in contracts["StarknetState"] if v.get("name") == "State"]
        same("Core state fields", [(v["name"], v["typeName"]["name"]) for v in state["members"]],
             [("globalRoot", "uint256"), ("blockNumber", "int256"), ("blockHash", "uint256")])
    return {str(v["id"]): values[v["name"]] for v in variables}


def layout_fields(key, result):
    """Check the public input offsets and each validateBuiltinPointers call in the compiled AST."""
    contracts = {c["name"]: c["nodes"] for source in result["sources"].values()
                 for c in source["ast"]["nodes"] if c["nodeType"] == "ContractDefinition"}

    def constants(name):
        return {v["name"]: int(v["value"]["value"], 0) for v in contracts[name]
                if v["nodeType"] == "VariableDeclaration" and v["constant"] and
                v["value"].get("kind") == "number"}

    bits = constants("CairoVerifierContract")
    for i, name in enumerate(MAIN_BUILTINS[:8]):
        same(name + " selection bit", bits[name.upper()+"_BUILTIN_BIT"], i)
    if key == "gps":
        same("GPS slots", constants("GpsStatementVerifier")["N_BUILTINS"], len(SLOTS))
        return
    params = constants("StarkParameters")
    same("layout tag", params["LAYOUT_CODE"], int.from_bytes(b"recursive_large_output", "big"))
    same("CPU height", params["LOG_CPU_COMPONENT_HEIGHT"], LOG_CPU_COMPONENT_HEIGHT)
    same("memory stride", params["PUBLIC_MEMORY_STEP"], PUBLIC_MEMORY_STEP)
    same("range check limbs", params["RANGE_CHECK_N_PARTS"], 8)
    offsets = constants("CpuPublicInputOffsetsBase") | constants("CpuPublicInputOffsets")
    labels = ["N_VERIFIER_FRIENDLY_LAYERS", "LOG_N_STEPS", "RC_MIN", "RC_MAX", "LAYOUT_CODE"]
    for name in ["program", "execution", "output", *RATIOS]:
        labels.extend([name.upper()+"_BEGIN_ADDR", name.upper()+"_STOP_PTR"])
    labels.extend(["PUBLIC_MEMORY_PADDING_ADDR", "PUBLIC_MEMORY_PADDING_VALUE",
                   "N_PUBLIC_MEMORY_PAGES", "PUBLIC_MEMORY"])
    same("CPU input offsets", [offsets["OFFSET_"+name] for name in labels], list(range(OFFSET+2)))
    init, = [x for x in contracts["LayoutSpecific"] if x.get("name") == "layoutSpecificInit"]
    calls = [x.get("expression", {}) for x in init["body"]["statements"]]
    checks = [x["arguments"] for x in calls if x.get("nodeType") == "FunctionCall" and
              x["expression"].get("name") == "validateBuiltinPointers"]
    for name, (start, stop, ratio, width, count, label) in zip(RATIOS, checks, strict=True):
        same(name + " initial cell", start["indexExpression"]["name"], "MM_INITIAL_"+name.upper()+"_ADDR")
        same(name + " stop slot", stop["indexExpression"]["name"], "OFFSET_"+name.upper()+"_STOP_PTR")
        same(name + " count and label", (count["name"], label["value"]), ("nSteps", name))
        same(name + " width and ratio", (int(width["value"]), params[ratio["name"]]), RATIOS[name])


def solidity(pin, directory):
    """Recompile eight pinned standard JSON inputs. Use only user-supplied local compilers."""
    for key, address in pin["addresses"].items():
        record = json.loads((directory / (address + ".json")).read_text())
        same(key, record["address"].lower(), address.lower())
        chain = bytes.fromhex(record["runtimeBytecode"]["onchainBytecode"][2:])
        same(key + " deployed code", digest(chain), pin["keccak_runtime"][key])
        source = record["stdJsonInput"]
        same(key + " inputs", digest(json.dumps(source, sort_keys=True).encode()), pin["solidity_inputs"][key])
        file, name = record["compilation"]["fullyQualifiedName"].split(":")
        compiler = "0.8.24" if key in ("impl", "callproxy") else "0.6.12"
        source["settings"]["outputSelection"] = {
            file: {name: ["evm.deployedBytecode", "evm.bytecode.object", "storageLayout"]}, "*": {"": ["ast"]}}
        with tempfile.TemporaryDirectory() as tmp:
            out = subprocess.check_output([directory.resolve() / compiler, "--standard-json"],
                                          cwd=tmp, input=json.dumps(source).encode())
        result = json.loads(out)
        compiled = result["contracts"][file][name]
        if key in ("cpu", "gps"):
            layout_fields(key, result)
        evm = compiled["evm"]
        creation = bytes.fromhex(record["creationBytecode"]["onchainBytecode"][2:])
        same(key + " deployment", record["deployment"]["transactionHash"], pin["creation"][key]["hash"])
        same(key + " init and arguments", digest(creation), pin["creation"][key]["input_keccak"])
        args = creation_args(evm, creation, chain)
        values = constructor(pin, key, args)
        compare_runtime(evm["deployedBytecode"], chain, deployed_fields(key, result, compiled, values))
        print(f"{key}: {name} matched creation code, {len(args)} argument words and {len(chain)} runtime bytes "
              "with the on-chain metadata digest.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cairo-lang", type=Path, help="local cairo-lang repository with the pinned commit")
    parser.add_argument("--solc-dir", type=Path, help="local compilers and Sourcify records (see docs)")
    parser.add_argument("--rpc", action="append", help="Ethereum archive RPC URL, repeat for another source")
    parser.add_argument("--task-facts", action="store_true", help="match signed calls and derive GPS keys offline")
    args = parser.parse_args()
    if not (args.cairo_lang or args.rpc or args.solc_dir or args.task_facts):
        parser.error("give --cairo-lang, --rpc, --task-facts or --solc-dir")
    pin = json.loads(BINDING.read_text())
    core = json.loads(SNAPSHOT.read_text())
    if args.task_facts:
        check_loader_fragments(pin)
        keys, aux, outputs, _ = check_calls(pin, core, *call_preimages(pin))
        print(f"Matched five transaction hashes, {sum(map(len, outputs.values()))} output words and "
              f"three Core calls offline. Public memory padding cells: {padding_count(aux)}.")
        print("Outer (base, stop, capacity end)", json.dumps(reservations(aux)))
        print("GPS keys", json.dumps(keys, sort_keys=True))
    if args.solc_dir:
        solidity(pin, args.solc_dir)
    first = rebuild(pin, core, args.cairo_lang) if args.cairo_lang else None
    for url in args.rpc or []:
        program = check_rpc(pin, core, url)
        if first is not None:
            same("outer program words", first == program, True)
        first = program
    print("Historical outer binding only. Inner task intervals, OS behavior and proof soundness remain open.")


if __name__ == "__main__":
    main()
