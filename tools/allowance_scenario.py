"""An independent allowance rule and a one-line negative Scarb fixture.

The first five calls establish both authorization and a nontrivial prior state.
A panic must preserve the prior triple even when the journal contains writes.
"""
from __future__ import annotations

import json
import shutil
import subprocess

from _common import REPO, UPSTREAM_VERSION, sha256_file
from check_class_binding import abi_selectors, decode, require, same
from fetch_scarb import install

EXAMPLE = REPO / "docs/guide/examples/allowance"
RECORD = REPO / "conformance/allowance-vm.json"
LINE = "            assert(amount <= allowed, 'allowance');\n"
RULE = "transfer_from.requires_allowance"
VARIANTS = ("reference", "mutant")


def sources(work):
    """Rebuild from two exact source files. Never copy a local build or lockfile."""
    scarb = install(UPSTREAM_VERSION, verify_only=True)
    for name in VARIANTS:
        directory = work / name
        (directory / "src").mkdir(parents=True)
        shutil.copyfile(EXAMPLE / "Scarb.toml", directory / "Scarb.toml")
        code = (EXAMPLE / "src/lib.cairo").read_text()
        require(code.count(LINE) == 1, "expected exactly one allowance guard")
        (directory / "src/lib.cairo").write_text(code if name == "reference" else code.replace(LINE, ""))
        subprocess.run([scarb, "--offline", "build"], cwd=directory, check=True, timeout=300)
        base = directory / "target/dev/allowance_Payment"
        yield name, directory, base.with_suffix(".contract_class.json"), base.with_suffix(".compiled_contract_class.json")


def layout(oracle, directory):
    """Derive slots by name via the pinned Sierra assembler, independently of storage operations."""
    keys = ("payer", "recipient", "remaining", "spender", "PaymentSent")
    rows = abi_selectors(oracle, directory, [{"type": "function", "name": k} for k in keys])
    slots = {name: str(int(selector, 16)) for (_, selector), name in rows.items()}
    return [slots[k] for k in keys]


def scenario(request):
    def action(name, calldata=(), caller=9):
        result = request(name, calldata)
        del result["expect"]
        return dict(result, caller=caller, probe_status=True)

    return [action("constructor", [33, 100, 20], 11),
            action("transfer_from", [5], 33), action("balances"),
            action("transfer_from", [1], 44), action("balances"),
            action("transfer_from", [16], 33), action("balances")]


def violation(calls, outcomes):
    """Apply the same rule to both traces, with no reference to the variant."""
    spender, balance, remaining = map(int, calls[0]["calldata"])
    received = 0
    for i, (call, result) in enumerate(zip(calls, outcomes, strict=True)):
        expected, words = "success", []
        if call["name"] == "transfer_from":
            [amount] = map(int, call["calldata"])
            if call["caller"] != spender or amount > remaining:
                expected = "panic"
                reason = "wrong spender" if call["caller"] != spender else "allowance"
                words = [str(int.from_bytes(reason.encode("ascii"), "big"))]
            else:
                require(balance >= amount, "unexpected insufficient funds in allowance scenario")
                balance, received, remaining = balance - amount, received + amount, remaining - amount
        elif call["name"] == "balances":
            words = list(map(str, (balance, received, remaining)))
        else:
            require(i == 0 and call["name"] == "constructor", "unexpected application call")
        if (result["status"], result["values"]) != (expected, words):
            return {"call_index": i, "expected_status": expected, "expected_words": words}
    return None


def check_trace(calls, vm):
    require(len(vm) == len(calls) == 7, "incomplete allowance trace")
    bad = violation(calls, vm)
    # Both programs must have executed these tentative operations before the
    # critical branch. A rejected selector or an unrelated panic would be vacuous.
    for i in (1, 5):
        ops = vm[i]["effects"]
        prefix = ["GetExecutionInfo", "StorageRead", "StorageRead", "StorageRead",
                  "StorageWrite", "StorageRead", "StorageWrite", "EmitEvent"]
        if vm[i]["status"] == "success":
            prefix.append("StorageWrite")
        same([op[0] for op in ops], prefix, "wrong attempted transfers")
        same(ops[7][3], calls[i]["calldata"], "unexpected event payload")
    same([op[0] for op in vm[3]["effects"]], ["GetExecutionInfo", "StorageRead"], "unauthorized effects")
    return bad


def record(jobs, lines, get_rust, compare, pin):
    variants = {}
    for job, line in zip(jobs, lines, strict=True):
        name, calls, local, original, _, image = job
        directory = local.parent
        vm = decode(line.encode())
        rust = get_rust(*job[1:])
        compare(calls, rust, vm)
        bad = check_trace(calls, vm)
        same([v["spending_ok"] for v in vm if "spending_ok" in v], [True, True, bad is None],
             "Lean monitor and independent application rule disagree")
        if name == "reference":
            require(bad is None, f"unexpected counterexample {bad}")
        else:
            require(name == "mutant" and bad is not None and bad["call_index"] == 5 and
                    vm[5]["status"] == "success" and vm[5]["values"] == [] and
                    vm[6]["status"] == "success" and vm[6]["values"] == ["79", "21", "0"],
                    "expected overdraw to succeed only after guard removal")
        plan = decode(local.read_bytes())["calls"]
        rows = []
        for q, observed in zip(plan, vm, strict=True):
            row = {k: q[k] for k in ("name", "caller", "address", "selector", "offset", "calldata", "gas")}
            rows.append(dict(row, **observed))
        variants[name] = {
            "source_sha256": sha256_file(directory / "src/lib.cairo"),
            "manifest_sha256": sha256_file(directory / "Scarb.toml"),
            "class_sha256": sha256_file(original), "casm_sha256": sha256_file(image),
            "spending_layout": plan[1]["spending"], "observations": rows, "violation": bad,
        }
        print(f"{name} — {len(rows)} matched calls, {RULE} " + ("counterexample" if bad else "holds on this trace"))
    require(tuple(variants) == VARIANTS, "need both allowance cases")
    for field in ("source_sha256", "class_sha256", "casm_sha256"):
        require(variants["reference"][field] != variants["mutant"][field], f"mutation did not change {field}")
    return {"format": "hc-allowance-test/v1", "property": RULE, "cairo": UPSTREAM_VERSION,
            "vm_source_sha256": pin, "variants": variants}


def verify(observations, write):
    if write:
        RECORD.write_text(json.dumps(observations, indent=1, sort_keys=True) + "\n")
    else:
        same(observations, decode(RECORD.read_bytes()), "allowance observations changed, review with --write")
