"""Expected calls and storage transitions for OpenZeppelin 4.0.1 MultisigAccountUpgradeable.

This is a single reviewed history under packages/account/src/multisig_account/.
No user-defined Store, signature validation, arbitrary account call or upgrade is modeled.
"""
from collections import Counter

from storage_observations import TYPES, decimal, operation, require

ACCOUNT = 12345
# Public fixture key. SRC5 registrations use the two ids in packages/interfaces/src/account/.
SIGNER = 0x7B7454ACBE7845DA996377F85EB0892044D75AE95D04D3325A391951F35D2EC
SRC6 = 0x2CECCEF7F994940B3962A6C67E0BA4FCD37DF7D131417C604F91E03CAECC1CD
SRC9 = 0x1D1144BB2138366FF28D8E9AB57456B1D332AC42196230C3A602003C89872
UNAUTHORIZED = int.from_bytes(b"MultisigAcc: unauthorized", "big")
INFO = "MultisigAccount_signers_info"
ACTIVE = "MultisigAccount_is_signer"
BY_INDEX = "MultisigAccount_signers_by_index"
POSITION = "MultisigAccount_signers_indices"
INTERFACE = "SRC5_supported_interfaces"
FIELDS = {INFO: "SignersInfo", ACTIVE: "Map<felt252,bool>", BY_INDEX: "Map<u32,felt252>",
          POSITION: "Map<felt252,u32>", INTERFACE: "Map<felt252,bool>"}
EVENTS = ("SignerAdded", "SignerRemoved", "QuorumUpdated")
SIGNERS = (11, 22, 33, SIGNER)


def packed(quorum, count):
    return int(decimal(quorum, 2**32)) * 2**32 + int(decimal(count, 2**32))


def cells(quorum, members):
    """Postcondition on all observed slots, including removed signers and unused indices."""
    require(0 < quorum <= len(members) <= len(SIGNERS) and len(set(members)) == len(members)
            and set(members) <= set(SIGNERS), "invalid registry postcondition")
    state = {INFO: packed(quorum, len(members)), f"{INTERFACE}:{SRC6}": 1, f"{INTERFACE}:{SRC9}": 1}
    for i, signer in enumerate(SIGNERS):
        state[f"{BY_INDEX}:{i}"] = members[i] if i < len(members) else 0
        state[f"{ACTIVE}:{signer}"] = int(signer in members)
        state[f"{POSITION}:{signer}"] = members.index(signer) if signer in members else 0
    return state


def history():
    """Yield the request, expected ordered actions and resulting (quorum, members)."""
    account = [("context",), ("context",)]

    def call(name, args, result, effects, after, *, own=False):
        calldata = [hex(v) if v == SIGNER else v for v in args]
        request = dict(name=name, address=ACCOUNT, caller=ACCOUNT if own else 11, calldata=calldata)
        if result is None:
            request["probe_status"] = True
        else:
            request["expect"] = result
        return request, effects, after

    def quorum(after):
        return call("get_quorum", [], [after[0]], [("read", INFO)], after)

    def member(key, after):
        return call("is_signer", [key], [int(key in after[1])], [("read", f"{ACTIVE}:{key}")], after)

    def change(old, after):
        q, members = after
        return [("read", INFO), ("write", INFO, packed(q, len(members))),
                ("event", "QuorumUpdated", [], [old, q])]

    def add(old, start, after):
        _, members = after
        ops = [("read", INFO)]
        for i, key in enumerate(members[start:], start):
            ops.extend([("read", f"{ACTIVE}:{key}"), ("write", f"{ACTIVE}:{key}", 1),
                        ("write", f"{BY_INDEX}:{i}", key), ("write", f"{POSITION}:{key}", i),
                        ("event", "SignerAdded", [key], [])])
        return ops + [("write", INFO, packed(old, len(members)))] + change(old, after)

    initial = 2, (11, 22, 33)
    added = 3, (11, 22, 33, SIGNER)
    removed = 2, (11, SIGNER, 33)
    rotated = 2, (22, SIGNER, 33)
    final = 1, rotated[1]
    init = [("write", f"{INTERFACE}:{SRC6}", 1)] + add(0, 0, initial) + [("write", f"{INTERFACE}:{SRC9}", 1)]
    yield call("constructor", [2, 3, 11, 22, 33], [], init, initial)
    yield quorum(initial)
    yield member(SIGNER, initial)
    yield call("change_quorum", [1], None, account, initial)
    yield quorum(initial)
    yield call("add_signers", [3, 1, SIGNER], [], account + add(2, 3, added), added, own=True)
    yield quorum(added)
    yield member(SIGNER, added)
    remove = [("read", INFO), ("read", f"{ACTIVE}:22"), ("read", f"{POSITION}:22"),
              ("read", f"{BY_INDEX}:3"), ("write", f"{POSITION}:{SIGNER}", 1),
              ("write", f"{BY_INDEX}:1", SIGNER), ("write", f"{ACTIVE}:22", 0),
              ("write", f"{BY_INDEX}:3", 0), ("write", f"{POSITION}:22", 0),
              ("event", "SignerRemoved", [22], []), ("write", INFO, packed(3, 3))]
    yield call("remove_signers", [2, 1, 22], [], account + remove + change(3, removed), removed, own=True)
    yield quorum(removed)
    yield member(22, removed)
    replace = [("read", f"{ACTIVE}:22"), ("read", f"{ACTIVE}:11"), ("read", f"{POSITION}:11"),
               ("write", f"{ACTIVE}:11", 0), ("write", f"{ACTIVE}:22", 1), ("write", f"{BY_INDEX}:0", 22),
               ("write", f"{POSITION}:22", 0), ("write", f"{POSITION}:11", 0),
               ("event", "SignerRemoved", [11], []), ("event", "SignerAdded", [22], [])]
    yield call("replace_signer", [11, 22], [], account + replace, rotated, own=True)
    yield member(11, rotated)
    yield member(22, rotated)
    yield call("change_quorum", [1], [], account + change(2, final), final, own=True)
    yield quorum(final)


def actions(ops, slots, selectors, state):
    """Resolve logical reads from the preceding writes, starting with zeroed storage."""
    for op, *args in ops:
        if op == "context":
            yield (op,), dict(op=op)
        elif op == "event":
            name, keys, data = args
            keys = [selectors[name], *map(str, keys)]
            data = list(map(str, data))
            yield (op, keys, data), dict(op=op, name=name, keys=keys, data=data)
        else:
            path = args[0]
            entry = slots[path]
            cell, = entry["cells"]
            if op == "write":
                state[path] = args[1]
            value = decimal(state[path], TYPES[entry["value_type"]])
            yield (op, cell["key"], value), dict(op=op, path=path, key=cell["key"], value=value)


def check_history(report, slots, selectors):
    checked = []
    state = dict.fromkeys(slots, 0)
    for i, (row, (request, ops, after)) in enumerate(zip(report["calls"], history(), strict=True)):
        label = f"call {i} {request['name']}"
        selector = selectors[request["name"]]
        context = row["execution_context"]
        require(context["format"] == "o2-execution-context/v1" and context["entry_point_selector"] == selector
                and context["contract_address"] == str(request["address"])
                and context["caller_address"] == str(request["caller"]), f"{label}: execution context differs")
        status = "panic" if "probe_status" in request else "success"
        require(row["name"] == request["name"] and row["status"] == status and
                row["values"] == list(map(str, request.get("expect", [UNAUTHORIZED]))), f"{label}: outcome differs")
        effects = row["effects"]
        require(Counter(e[0] for e in effects) == row["syscalls"] and len(effects) == len(ops),
                f"{label}: effect count differs")
        trace = []
        tentative = state.copy()
        for j, ((wanted, step), effect) in enumerate(zip(actions(ops, slots, selectors, tentative), effects, strict=True)):
            require(operation(effect, label) == wanted, f"{label}: effect {j} differs for {step}")
            trace.append(step)
        if status == "success":
            state = tentative
        require(state == cells(*after), f"{label}: registry postcondition failed")
        q, members = after
        post = dict(packed=str(state[INFO]), quorum=q, count=len(members), signers=list(map(str, members)))
        checked.append(dict(request=request, status=status, values=row["values"], selector=selector,
                            steps=row["steps"], effects=trace, post=post))
    return checked
