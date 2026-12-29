"""Check the selected December verifier route at one canonical Ethereum block."""
from concurrent.futures import ThreadPoolExecutor
import json
import re

import check_os_binding as binding
from check_os_snapshot import GETTERS, same


def canonical_head(head):
    if (type(head["height"]) is not int or head["height"] < 0 or
            not re.fullmatch("0x[0-9a-f]{64}", head["hash"])):
        raise ValueError("invalid finalized head")
    return {"blockHash": head["hash"], "requireCanonical": True}


def common_head(heads, calls):
    """Allow different finality heights only with the same earlier canonical block."""
    if not heads or len(heads) != len(calls):
        raise ValueError("incomplete finalized observations")
    anchor = min(heads, key=lambda h: h["height"])
    canonical_head(anchor)
    for head, call in zip(heads, calls, strict=True):
        canonical_head(head)
        if head["height"] == anchor["height"]:
            same("finalized hash", head["hash"], anchor["hash"])
        else:
            row = call("eth_getBlockByNumber", [hex(anchor["height"]), False])
            same("common height", int(row["number"], 16), anchor["height"])
            same("common hash", row["hash"], anchor["hash"])
    return anchor


def expectations(pin, core):
    """Return the getters, storage positions and runtime digests for the selected route."""
    addr = pin["addresses"]
    same("snapshot binding", pin["checkpoint"], core["block_hash"])
    same("Core proxy", addr["core"], core["proxy"])
    same("Core implementation", addr["impl"], core["implementation"])
    same("CPU fields", set(pin["cpu_contracts"]), set(binding.CPU_SLOTS))
    same("runtime coverage", set(pin["keccak_runtime"]), set(addr))
    code = {addr[k].lower(): v for k, v in pin["keccak_runtime"].items()}
    getters = [("core", key, selector, int(core[key], 16)) for key, selector in GETTERS.items()]
    for key, fn, expected in [
        ("core", "configHash()", pin["core_config"]),
        ("proxy", "implementation()", addr["callproxy"]),
        ("proxy", "callProxyImplementation()", addr["gps"]),
    ]:
        getters.append((key, fn, binding.digest(fn.encode())[:10], int(expected, 16)))
    slots = [
        ("core", int(binding.digest(b"STARKNET_1.0_INIT_VERIFIER_ADDRESS"), 16), addr["proxy"]),
        ("gps", 3, addr["boot"]),
        ("gps", 4, addr["page"]),
        ("gps", int(binding.digest(binding.packed([5])), 16) + pin["cpu_index"], addr["cpu"]),
    ]
    for index, field in enumerate(binding.CPU_SLOTS):
        record = pin["cpu_contracts"][field]
        address = record["address"].lower()
        same("shared dependency", code.setdefault(address, record["keccak_runtime"]), record["keccak_runtime"])
        slots.append(("cpu", index, address))
    return getters, slots, code


def compare_route(core, head, call):
    """Reject changes and unavailable observations without making any owner decision."""
    pin = json.loads(binding.BINDING.read_bytes())
    ref = canonical_head(head)
    addr = pin["addresses"]
    getters, slots, code = expectations(pin, core)

    def get(method, *params):
        return call("eth_" + method, [*params, ref])

    def word(method, *params):
        answer = get(method, *params)
        if not isinstance(answer, str) or not re.fullmatch(r"0x[0-9a-fA-F]{64}", answer):
            raise ValueError("invalid getter or storage word")
        return int(answer, 16)

    def getter(key, name, selector, expected):
        same(key + "." + name, word("call", {"to": addr[key], "data": selector}), expected)

    def slot(key, position, expected):
        value = word("getStorageAt", addr[key], hex(position))
        same(f"{key} slot {position}", value, int(expected, 16))

    def runtime(address, expected):
        value = get("getCode", address)
        if not isinstance(value, str) or not re.fullmatch(r"0x(?:[0-9a-fA-F]{2})+", value):
            raise ValueError("invalid runtime")
        same("runtime at " + address, binding.digest(bytes.fromhex(value[2:])), expected)

    if word("getStorageAt", addr["gps"], "0x5") <= pin["cpu_index"]:
        raise ValueError("selected CPU absent from registry")
    selector = binding.digest(b"getCompiledProgram()")[:10]
    program = binding.words(get("call", {"to": addr["boot"], "data": selector}))
    binding.validate(pin, core, program)
    with ThreadPoolExecutor(4) as pool:
        checks = [pool.submit(getter, *item) for item in getters]
        checks.extend(pool.submit(slot, *item) for item in slots)
        checks.extend(pool.submit(runtime, *item) for item in code.items())
        for check in checks:
            check.result()
    return dict(head=head, getters=len(getters), storage_slots=len(slots)+1, runtime_addresses=len(code),
                loader_words=len(program), cpu_index=pin["cpu_index"], result="matches selected route",
                owner_review="open")
