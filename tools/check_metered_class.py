"""HC_CLASS_CHECK adapter for the pinned metered classes, on the VM Lean toolchain.

Consumes the six actual hc inputs. Never imports a cached verdict, runner
trace or conformance result. See docs/spec/metered-calls.md for trust limits.
"""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_contract_vm as vm  # noqa: E402
import metered_instance as instance  # noqa: E402
import metered_scenarios as scenarios  # noqa: E402
from _common import UPSTREAM_VERSION  # noqa: E402
from check_class_binding import (PRIME, Rejected, canonical, decode, digest, entry_bindings, field,
                                 reference, require, same)  # noqa: E402
from contract_coverage import PAIRS, key  # noqa: E402

PROFILE = "hc-metered-class/v1"
FILES = {"source": "input.contract_class.json", "sierra": "sierra.json", "casm": "casm.json",
         "certificate": "cert.json", "meta": "gas.json", "costs": "costs.json"}
ALWAYS = ["external_metered_reader", "external_vm_build", "external_cairo_testing_222"]
STORE = "caller, address and keys < 2^251, values < p, budget < 2^64"
MINIMAL = {
    "theorem": "CheckedClass.calls",
    "domain": STORE + ", calldata length < 2^64, any step limit",
    "premises": ["representable_call"],
    "result": "Exact receipt iff funded (10000) and within limit. Empty calldata returns [] in 14 "
              "steps costing 1370. Otherwise panic tooLong in 21 steps costing 10000. One range "
              "check, no operations, unchanged world.",
}
GETTER = {
    "theorem": "CheckedClass.getter",
    "domain": STORE + ", empty calldata, u128 slot value, any step limit",
    "premises": ["representable_call", "counter_read_domain"],
    "storage_key": str(instance.GETTER_KEY),
    "result": "No admission below 10000. Exact receipt iff admitted and within the step limit. "
              "Below 14480, Out of gas in 20 steps without a syscall. Below 19480, "
              "Syscall out of gas in 22 steps at the failed read. Otherwise the initial counter "
              "in 28 steps, one read, two range checks, cost 17840. World unchanged in all cases.",
}
CONSTRUCTOR = {
    "theorem": "CheckedClass.construct",
    "domain": STORE + ", exactly [initial_counter: u128, other_contract_addr: address < 2^251], any step limit",
    "premises": ["representable_call", "counter_constructor_domain"],
    "result": "No admission below 10000. Exact receipt iff admitted and within the step limit. "
              "Below 25750, withdrawal panic in 20 steps. Below 30750, first write fails in 42 steps. "
              "Below 35750, second write fails in 53 steps and cancels the first. Otherwise both "
              "writes commit in 55 steps. No events, no change to storage on panic.",
}
UPDATE = STORE + ", one u128 amount, stored u128 counter, stored 251-bit callback address, any step limit"
INCREASE = {
    "theorem": "CheckedClass.increase", "domain": UPDATE,
    "premises": ["representable_call", "counter_update_domain"],
    "result": "Admitted at 10000. The unique receipt exists iff its steps fit. Commit the new value "
              "and CounterIncreased event iff the sum fits u128 and budget is at least 49990. "
              "Every panic restores storage and events, including after a successful write.",
}
DECREASE = {
    "theorem": "CheckedClass.decrease", "domain": UPDATE + ", explicitly empty deployment registry",
    "premises": ["representable_call", "counter_update_domain", "empty_registry"],
    "result": "Admitted at 10000. The unique receipt exists iff its steps fit. Every receipt panics "
              "and restores storage and events. Below 63400 the withdrawal fails, below 68400 the read "
              "fails, below 129400 CallContract exhausts its gas. Otherwise the callee is missing.",
}


def identify(source):
    pins = decode(PAIRS.read_bytes())[UPSTREAM_VERSION]
    for name in (vm.MINIMAL, vm.COUNTER):
        if digest(source) == pins[name]["original_sha256"]:
            return name
    raise Rejected("no metered theorem for this exact class")


def project(args, work, inputs):
    """Check each artifact against the fresh original-class projection.

    Sierra key order differs across producers. The active files must bind
    that exact serialization, including both metering hashes. The Rust
    caller separately requires hc-check's complete lowering on those bytes.
    """
    ref = reference(args, inputs["source"], work)
    data = {k: decode(v) for k, v in inputs.items()}
    data["entries"] = decode(ref.artifacts["entries"])
    for role in ("sierra", "casm", "certificate", "meta", "costs"):
        expected = decode(ref.artifacts[role])
        if role in ("meta", "costs"):
            expected["sierra_sha256"] = digest(inputs["sierra"])
        if role == "casm":
            expected["producer"] = "hc 0.0.0"
        same(data[role], expected, "class projection mismatch: " + role)
    wrapper = ref.wrapper
    require(wrapper["compiler_version"] == UPSTREAM_VERSION and wrapper["prime"] == hex(PRIME),
            "compiled image header")
    words = [field(w, "class field word") for w in wrapper["bytecode"]]
    same([int(w) % PRIME for w in data["casm"]["bytecode"]], words, "compiled field words")
    lengths = wrapper["bytecode_segment_lengths"]
    require(all(type(n) is int and n > 0 for n in lengths) and sum(lengths) == len(words),
            "compiled segment lengths")
    rows = entry_bindings(data["source"], wrapper, ref.selectors, data)
    calls = [{"name": r["name"]} for r in rows]
    plan = vm.plan(wrapper, ref.selectors, calls, data["source"], work / "decoded")
    entries = []
    for row, dispatch in zip(rows, plan["dispatch"], strict=True):
        kind, selector = key(row["kind"], row["selector"])
        require((kind, selector) == key(dispatch["kind"], hex(int(dispatch["selector"]))),
                "changed dispatch order")
        function = data["sierra"]["funcs"][row["function_idx"]]
        entries.append(dict(kind=kind, selector=selector, name=row["name"],
                            function_id=function["id"]["id"], offset=row["offset"],
                            statement=row["statement"], premises=[], reason="no entry theorem"))
    image = {"words": len(words), "wrapper_sha256": digest(canonical(wrapper)),
             "statements": len(data["sierra"]["statements"]), "entries": entries}
    return plan, image


def check(args, work):
    inputs = {k: getattr(args, k).read_bytes() for k in FILES}
    profile = identify(inputs["source"])
    counter = profile == vm.COUNTER
    case = os.environ.get("HC_COUNTER_CASE")
    require(not case or counter, "a counter scenario requires the original counter")
    jobs = scenarios.read(case) if case else None
    modules = instance.dependencies(counter)
    root = os.environ.get("HC_CAIRO_VM_LEAN")
    require(root, "set HC_CAIRO_VM_LEAN to a prepared checkout")
    plan, image = project(args, work, inputs)
    entries = image["entries"]
    indices = [i for i, row in enumerate(entries) if row["kind"] == "external" and row["offset"] == 0]
    require(len(indices) == 1 and (counter or len(entries) == 1), "unexpected entry set")
    index = indices[0]
    if counter:
        same([(e["kind"], e["offset"], e["name"]) for e in entries],
             [("external", 228, "decrease_counter"), ("external", 112, "increase_counter"),
              ("external", 0, "get_counter"), ("constructor", 344, "constructor")],
             "counter entry order changed")
    lib = work / "lib"
    lib.mkdir()
    lean, env = vm.prepare(Path(root).resolve(strict=True), lib, vm.ROOTS, vm.VM_PIN)
    proof = instance.check(lean, env, lib, plan, index, counter, modules)
    optional = {"session": scenarios.evaluate(lean, env, lib, case, jobs)} if case else {}
    require(all(getattr(args, k).read_bytes() == data for k, data in inputs.items()), "changed proof input")
    entries[index].update(GETTER if counter else MINIMAL, claim="contract-entry", reason="")
    if counter:
        entries[0].update(DECREASE, claim="contract-entry", reason="")
        entries[1].update(INCREASE, claim="contract-entry", reason="")
        entries[3].update(CONSTRUCTOR, claim="contract-entry", reason="")
    history = {
        "theorem": "CheckedClass.history",
        "domain": STORE + ", u128 counter and 251-bit address slots. Finite typed requests for one "
                  "address under the testing profile. Decrease uses an empty deployment registry.",
        "result": "The model returns exactly the accepted receipt sequences and final states. "
                  "Each accepted prefix preserves the slot types. A panic preserves the full world. "
                  "A failed admission or inadequate step cap permits no complete run.",
        "readback": "CheckedClass.readback",
        "rollback": "CheckedClass.rollback",
        "unique": "CheckedClass.unique",
    } if counter else {
        "theorem": "CheckedClass.history",
        "domain": "All funded representable call lists with limit 4096, and any accepted history",
        "result": "Constructive runs for the former, world preservation for both.",
    }
    return {"ok": True, "format": "hc-class-check/v2", "charged": True, "profile": PROFILE,
            "scope": "compiled-vm", "theorem": "CheckedClass.whole",
            "sha256": {FILES[k]: digest(data) for k, data in inputs.items()}, "always": ALWAYS,
            **image, "vm_source_sha256": vm.VM_PIN, "proof": proof, "history": history,
            "together": "", **optional}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("hs", "hc", "oracle", "runner", "sierra", "casm", "certificate", "costs"):
        parser.add_argument("--" + arg, type=Path, required=True)
    parser.add_argument("--class", dest="source", type=Path, required=True)
    parser.add_argument("--gas", dest="meta", type=Path, required=True)
    args = parser.parse_args()
    try:
        with tempfile.TemporaryDirectory(prefix="hc-metered-class-") as tmp:
            result = check(args, Path(tmp))
    except (ValueError, KeyError, TypeError, IndexError, OSError, subprocess.SubprocessError) as exc:
        print(json.dumps({"ok": False, "reason": "[METERED-CLASS] " + str(exc)[:900]}))
        return 1
    print(json.dumps(result, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
