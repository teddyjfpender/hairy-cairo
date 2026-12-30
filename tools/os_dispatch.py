"""Compare December RPC transaction context, calldata and retdata with executed ABI frames."""
import hashlib
import json
from typing import NamedTuple

from check_os_replay import Ptr, need
from check_os_snapshot import PRIME, SNAPSHOT, same

PIN = SNAPSHOT.with_name("os-dispatch.json")


class Call(NamedTuple):
    transaction: int
    caller: int
    address: int
    arguments: tuple
    result: tuple


def felt(x):
    need(type(x) is int and 0 <= x < PRIME, "expected canonical felt in dispatch frame")
    return x


def words(values):
    h = hashlib.sha256()
    count = 0
    for value in values:
        h.update(felt(value).to_bytes(32, "big"))
        count += 1
    return count, h.hexdigest()


def nodes(transaction, node):
    if "revert_reason" in node:
        return
    need(node["is_reverted"] is False, "unclassified reverted subtree")
    yield Call(transaction, felt(int(node["caller_address"], 16)), felt(int(node["contract_address"], 16)),
               words(int(x, 16) for x in node["calldata"]), words(int(x, 16) for x in node["result"]))
    for child in node["calls"]:
        yield from nodes(transaction, child)


def calls(traces, phases):
    for trace in traces:
        tx = felt(int(trace["transaction_hash"], 16))
        for phase in phases:
            node = trace["trace_root"].get(phase)
            if node is not None:
                yield from nodes(tx, node)


def summary(blocks):
    digest = hashlib.sha256()
    count = inputs = outputs = 0
    for n, rows in sorted(blocks.items()):
        digest.update(json.dumps([n, rows], separators=(",", ":")).encode() + b"\n")
        count += len(rows)
        inputs += sum(c.arguments[0] for c in rows)
        outputs += sum(c.result[0] for c in rows)
    return dict(blocks=len(blocks), calls=count, calldata_words=inputs, retdata_words=outputs,
                context_sha256=digest.hexdigest())


def inventory(cache, heights, phases, expected=None):
    blocks = {n: list(calls(json.loads((cache / f"{n}-starknet_traceBlockTransactions.json").read_bytes()),
                             phases)) for n in heights}
    same("invocation contexts", summary(blocks), json.loads(PIN.read_bytes()) if expected is None else expected)
    return blocks


def span(memory, data, size):
    need(type(size) is int and 0 <= size < 2**32, "invalid ABI length")
    need(isinstance(data, Ptr) or (size == 0 and data == 0), "invalid ABI pointer")
    return words(memory[data+j] for j in range(size))


def length(data, end):
    if data == 0 and end == 0:
        return 0
    need(isinstance(data, Ptr) and isinstance(end, Ptr) and data.segment == end.segment,
         "ABI array crosses segments")
    return end.offset-data.offset


def frame(memory, site, start, back):
    """Read both the caller's execution context and the callee's actual stack."""
    ctx = memory[site.fp-3]
    size, data, info = (memory[ctx+j] for j in (2, 3, 4))
    tx = memory[info+1]
    need(all(isinstance(p, Ptr) for p in (ctx, info, tx)), "invalid execution context")
    if site.pc.offset == 8906:
        same("legacy argument size", memory[start.fp-4], size)
        same("legacy argument data", memory[start.fp-3], data)
        result, count = memory[back.ap-1], memory[back.ap-2]
    else:
        need(site.pc.offset == 6918, "unexpected dispatch")
        same("argument start", memory[start.fp-4], data)
        same("argument size", length(data, memory[start.fp-3]), size)
        result = memory[back.ap-2]
        count = length(result, memory[back.ap-1])
    return Call(felt(memory[tx+5]), felt(memory[info+2]), felt(memory[info+3]),
                span(memory, data, size), span(memory, result, count))


def compare(blocks, bounds, actual):
    first, last = bounds
    expected = [c for n in range(first, last+1) for c in blocks[n]]
    same("dispatch count", len(actual), len(expected))
    for i, (got, want) in enumerate(zip(actual, expected, strict=True)):
        for field in Call._fields:
            same(f"dispatch {i} {field}", getattr(got, field), getattr(want, field))
    return summary({n: blocks[n] for n in range(first, last+1)})
