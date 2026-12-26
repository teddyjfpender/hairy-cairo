"""Match complete ordered storage effects of a stock o2-run scenario against a layout."""
from collections import Counter
import re

FELT = 2**251 + 17 * 2**192 + 1
TYPES = {"u256": 2**256, "u128": 2**128, "u32": 2**32, "bool": 2, "ContractAddress": 2**251, "felt252": FELT}


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def decimal(value, bound):
    require(type(value) is int or isinstance(value, str) and re.fullmatch(r"0|[1-9][0-9]*", value),
            f"expected unsigned decimal, got {value!r}")
    require(0 <= int(value) < bound, f"value {value} outside [0, {bound})")
    return str(value)


def prepare(data, slots):
    """Each expectation names a whole typed value, even for multi-cell u256 access."""
    require(isinstance(data, dict) and set(data) == {"calls"}
            and isinstance(data["calls"], list) and data["calls"], "expected a nonempty calls list")
    calls, traces = [], []
    for i, call in enumerate(data["calls"]):
        label = f"call {i}"
        require(isinstance(call, dict) and set(call) == {"name", "address", "caller", "calldata", "expect", "storage"}
                and re.fullmatch(r"[a-zA-Z_][a-zA-Z0-9_]*", call["name"]) and not call["name"].startswith("__")
                and all(isinstance(call[k], list) for k in ("calldata", "expect", "storage")),
                f"{label}: expected name, address, caller, calldata, expect and storage")
        address = decimal(call["address"], 2**251)
        require(not i or (address == calls[0]["address"] and call["name"] != "constructor"),
                f"{label}: expected one contract and at most one initial constructor")
        request = dict(name=call["name"], address=address, caller=decimal(call["caller"], 2**251))
        for k in ("calldata", "expect"):
            request[k] = [decimal(v, TYPES["felt252"]) for v in call[k]]
        calls.append(request)
        actions = []
        for step in call["storage"]:
            require(isinstance(step, list) and len(step) == 3 and step[0] in ("read", "write"),
                    f"{label}: expected [read or write, path, value]")
            op, path, text = step
            require(path in slots, f"{label}: unknown storage path {path}")
            entry = slots[path]
            value = int(decimal(text, TYPES[entry["value_type"]]))
            parts = [value]
            if entry["value_type"] == "u256":
                high, low = divmod(value, 2**128)
                parts = [low, high]
            for cell, part in zip(entry["cells"], parts, strict=True):
                actions.append(dict(op=op, path=path, limb=cell["limb"], key=cell["key"], value=str(part)))
        traces.append(actions)
    require(any(traces), "no storage observations requested")
    return dict(calls=calls, include_effects=True), traces


def operation(effect, label):
    """Keep storage, event and context operations in order, excluding gas counters."""
    match effect:
        case ["StorageRead", _, "0", key, _, "0", value]:
            return "read", key, value
        case ["StorageWrite", _, "0", key, value, _, "0"]:
            return "write", key, value
        case ["GetExecutionInfo", _, _, "0"]:
            return ("context",)
        case ["EmitEvent", _, keys, data, _, "0"]:
            return "event", keys, data
        case _:
            raise ValueError(f"{label}: unsupported effect {effect!r}")


def compare(report, commands, traces, selectors):
    """Accept domain zero reads and writes. Reject unmodeled syscalls and panics."""
    checked = []
    for i, (row, request, trace) in enumerate(zip(report["calls"], commands["calls"], traces, strict=True)):
        label = f"call {i} {request['name']}"
        require(row["name"] == request["name"] and row["status"] == "success"
                and row["values"] == request["expect"], f"{label}: different outcome")
        context = row["execution_context"]
        require(context["format"] == "o2-execution-context/v1"
                and context["contract_address"] == request["address"]
                and context["caller_address"] == request["caller"]
                and context["entry_point_selector"] == selectors[request["name"]],
                f"{label}: different execution context")
        require(Counter(e[0] for e in row["effects"]) == row["syscalls"], f"{label}: missing effects")
        seen = []
        for effect in row["effects"]:
            op = operation(effect, label)
            if op[0] in ("read", "write"):
                seen.append(op)
        require(len(trace) == len(seen), f"{label}: expected {len(trace)} storage effects, saw {len(seen)}")
        for j, (expected, observed) in enumerate(zip(trace, seen, strict=True)):
            require((expected["op"], expected["key"], expected["value"]) == observed,
                    f"{label}: storage effect {j} differs for {expected['path']}.{expected['limb']}")
        checked.append(dict(**request, selector=selectors[request["name"]],
                            storage=trace, steps=row["steps"]))
    return checked
