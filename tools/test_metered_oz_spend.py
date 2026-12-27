"""Prove spending safety for the original OpenZeppelin ERC20Upgradeable 4.0.1.

Only successful accepted frames have to perform the full operation. The panic
branch proves rollback. See MeteredOZSpend.md for the public history format.
"""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

TOOLS = Path(__file__).resolve().parent
sys.path.insert(0, str(TOOLS))
from _common import UPSTREAM_VERSION, sha256_file  # noqa: E402
from check_class_binding import PRIME, Rejected, canonical, decode, digest, require, same  # noqa: E402
from check_contract_vm import ROOTS, VM_PIN, build_abi, prepare  # noqa: E402
from test_metered_oz import bind, frozen  # noqa: E402
from test_metered_payment import AXIOMS, FLAGS, MODULES, lean_run  # noqa: E402

FORMAT = "hc-metered-oz-spend/v1"
PROJECTION = "c1ed81b1d81cbda0b9acc334a011125abbbc48de910014a5ca9deb6f1441dc1b"
PREFIX = "MeteredOZ.Spend."
FILES = tuple("MeteredOZSpend" + suffix for suffix in (
    "Flow", "Slots", "Amount", "Goals", "Traffic", "Publication", "Body", "Entries",
    "Delegated", "State", "Bounds", "", "History"))
DRIVER = TOOLS / "MeteredOZSpendCheck.lean"
SUPPORT = MODULES[:-1] + ("contract_vm",)
AUDITS = set("""Hash.read Traffic.actual agreement all_witnesses approve_journal balance_key
budget caller covers_sound credit_checked debit_checked decision_frame denied event
grant_amount grant_key history isolated normalized output paid permit read_pair
replay_grant replay_send replay_spend send_balances send_self set_frame spend_ledger start
successful supply_preserved transfer_from_journal transfer_journal untouched write_pair""".split())
# Each explanation accompanies a named Lean theorem. No run counts are proofs.
CLAIMS = {
    "transfer_journal": "Accepted transfer success forces the two balance read/write pairs and Transfer.",
    "approve_journal": "Accepted approve success forces both grant writes and Approval.",
    "transfer_from_journal": "Accepted transfer_from success uses the caller's grant from the payer. "
                             "A finite grant is reduced and published first. An unlimited grant skips both.",
    "all_witnesses": "Any accepted typed call rolls back on panic or returns [1] and the exact decision world.",
    "denied": "A failed economic decision forces a checked panic tag and rollback in every accepted trace.",
    "agreement": "Two successful witnesses of one request agree on the outcome and complete poststate.",
    "isolated": "Any storage word outside the command footprint retains its prior value.",
    "spend_ledger": "Given a successful delegated decision and the stated layout, account for the allowance "
                    "and both balances including a self-transfer.",
    "history": "Given exact public calls and observed panic bits, every accepted history has the computed final world.",
    "budget": "Between reapprovals, a finite isolated grant equals what remains plus committed delegated charges.",
    "supply_preserved": "Both supply limbs survive any checked history whose command slots exclude those limbs.",
}
ENTRIES = {"transfer": 1091, "approve": 1857, "transfer_from": 1431}
R = 1 << 128
MAXIMUM = R * R - 1


def driver_sha256():
    """Hash this standalone checker and all local spending modules, in filename order."""
    paths = [TOOLS / (name + ".lean") for name in FILES] + [DRIVER, Path(__file__).resolve()]
    return digest("".join(f"{sha256_file(path)}  tools/{path.name}\n" for path in sorted(paths)).encode())


def audit(text):
    pattern = r"'(MeteredOZ\.Spend\.[\w.]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
    checked = {}
    for name, raw in re.findall(pattern, text):
        require(name not in checked, "duplicate axiom audit for " + name)
        assumptions = {x.strip() for x in raw.split(",")} if raw else set()
        require(assumptions <= AXIOMS, "unexpected transitive assumptions for " + name)
        checked[name] = sorted(assumptions)
    same(sorted(checked), sorted(PREFIX + n for n in AUDITS), "missing or unexpected proof audit")
    return checked


def build(lean, env, work):
    """Use a private environment returned by prepare, after build_abi."""
    spec = Path("HairyCairoSpec/Host/Payment.lean")
    lean_run([lean, *FLAGS, "-o", work / spec.with_suffix(".olean"), spec], env, TOOLS.parent / "spec")
    out = []
    for name in SUPPORT + FILES:
        stdout = lean_run([lean, *FLAGS, "-o", work / (name + ".olean"), name + ".lean"], env, TOOLS)
        if name in FILES:
            out.append(stdout.decode())
    return "\n".join(out)


def natural(x, bound, label):
    require(type(x) is str and len(x) <= 78 and re.fullmatch("0|[1-9][0-9]*", x) and int(x) < bound,
            "expected canonical decimal string in range for " + label)
    return int(x)


def history(raw):
    """Parse public values only. No selector, root, branch, status or memory is taken as evidence."""
    h = decode(raw)
    require(type(h) is dict and set(h) == {"address", "cells", "events", "calls"},
            "expected address, cells, events and calls")
    natural(h["address"], 2**251, "address")
    for field in ("cells", "events", "calls"):
        require(type(h[field]) is list, "expected an array for " + field)
    for pair in h["cells"]:
        require(type(pair) is list and len(pair) == 2, "expected [key, value] in cells")
        key, value = pair
        if type(key) is list:
            require(key and type(key[0]) is str and
                    len(key) == {"supply": 1, "balance": 2, "allowance": 3}.get(key[0]),
                    "expected a supply, balance or allowance path")
            for address in key[1:]:
                natural(address, 2**251, "key argument")
            natural(value, 2**256, "mapped value")
        else:
            natural(key, 2**251, "raw storage key")
            natural(value, PRIME, "raw storage word")
    for pair in h["events"]:
        require(type(pair) is list and len(pair) == 2, "expected [keys, data] in events")
        for group in pair:
            require(type(group) is list, "expected an event word array")
            for word in group:
                natural(word, PRIME, "event word")
    require(1 <= len(h["calls"]) <= 16, "expected one to sixteen calls in a history")
    for i, row in enumerate(h["calls"]):
        label = f"call {i}: "
        fields = {"entry", "caller", "calldata", "budget", "step_limit"}
        require(type(row) is dict and set(row) == fields, label + "unexpected fields")
        method, words = row["entry"], row["calldata"]
        require(type(method) is str and method in ENTRIES, label + "unsupported method")
        require(type(words) is list and len(words) == (4 if method == "transfer_from" else 3),
                label + "wrong calldata length")
        for word in words[:-2]:
            natural(word, 2**251, label + "account")
        for word in words[-2:]:
            natural(word, R, label + "amount limb")
        natural(row["caller"], 2**251, label + "caller")
        natural(row["budget"], 2**64, label + "budget")
        limit = row["step_limit"]
        require(type(limit) is int and 1 <= limit <= 65536, label + "bad step limit")
    return h


def example():
    def public(name, sender, accounts, n, budget=2**40):
        return dict(entry=name, caller=str(sender), calldata=list(map(str, [*accounts, n % R, n // R])),
                    budget=str(budget), step_limit=4096)

    def approve(n):
        return public("approve", 11, [33], n)

    def spend(n, recipient=22):
        return public("transfer_from", 33, [11, recipient], n)

    return history(canonical(dict(
        address="77", events=[[["5"], ["7"]]],
        cells=[[["supply"], str(2*R+1)], [["balance", "11"], str(R+3)], [["balance", "22"], str(R-2)],
               [["allowance", "11", "33"], "77"]],
        calls=[approve(R+1), spend(4), spend(17, 11), spend(0), spend(R+1), approve(R+2), spend(R),
               approve(MAXIMUM), spend(5), public("transfer", 11, [22], 7, 10000),
               public("transfer", 11, [0], 1), public("approve", 11, [0], 1),
               public("transfer", 22, [11], R), public("transfer", 22, [22], 0)])))


def attempt_controls():
    """A failed read, both approval write failures and a failed approval event on the release."""
    def request(method, gas):
        return dict(entry=method, caller="11", calldata=["33" if method == "approve" else "22", "1", "0"],
                    budget=str(gas), step_limit=1024)

    calls = [request("transfer", 159770)] + [request("approve", gas) for gas in (65440, 70440, 75440)]
    return history(canonical(dict(address="77", events=[[["5"], ["7"]]], calls=calls,
                                  cells=[[["balance", "11"], "10"], [["allowance", "11", "33"], "5"]])))


def check_attempts(run):
    """Each economic decision allows the call, but its first unfunded syscall must roll back."""
    same(run["after"], run["before"], "failed operation changed storage or events")
    panic = [str(int.from_bytes(b"Syscall out of gas", "big"))]
    expected = [(0, 0), (1, 0), (2, 0), (2, 1)]
    for i, (row, (writes, events)) in enumerate(zip(run["rows"], expected, strict=True)):
        same([row[k] for k in ("panic", "economic_checks", "words", "attempted_writes",
                               "attempted_events", "committed_events")],
             [True, True, panic, writes, events, 0], f"wrong failed syscall accounting {i}")


def expand(public, dispatch, controls):
    address = int(public["address"])
    calls = []
    for i, row in enumerate(public["calls"]):
        calls.append(dict(dispatch[row["entry"]], caller=int(row["caller"]), address=address,
                          calldata=row["calldata"], gas=int(row["budget"]), step_limit=row["step_limit"],
                          controls=controls and i in (0, 1, 6, 12)))
    return dict(public, calls=calls, address=address)


def checked_example(public, example_run, pins, controls):
    """Expected results from public inputs and the release slot labels, independent of Lean memory."""
    layout = pins["layout"]
    rows = example_run["rows"]
    same(len(rows), len(public["calls"]), "wrong example count")
    panics = {4: "ERC20: insufficient allowance", 6: "ERC20: insufficient balance",
              9: "Out of gas", 10: "ERC20: transfer to 0", 11: "ERC20: approve to 0"}
    for i, (question, row) in enumerate(zip(public["calls"], rows, strict=True)):
        same(row["entry"], question["entry"], f"wrong example entry {i}")
        same(row["controls"], controls and i in (0, 1, 6, 12), f"missing example controls {i}")
        same(row["supply_disjoint"], True, f"unexpected supply alias {i}")
        same(row["panic"], i in panics, f"wrong example status {i}")
        same(row["economic_checks"], i not in panics or i == 9, f"wrong spending decision {i}")
        word = int.from_bytes(panics[i].encode(), "big") if i in panics else 1
        same(row["words"], [str(word)], f"wrong return or panic payload {i}")
        writes = 2 if i in (0, 5, 6, 7) else 6 if i in (1, 2, 3) else 4 if i in (8, 12, 13) else 0
        events = 2 if writes == 6 else int(bool(writes))
        same([row[k] for k in ("attempted_writes", "attempted_events", "committed_events")],
             [writes, events, 0 if i in panics else events], f"unexpected event or rollback count {i}")

    def pair(key, amount):
        return [[str(int(layout[key])+1), str(amount // R)], [layout[key], str(amount % R)]]

    payer, recipient, grant = "balance_11", "balance_22", "allowance"
    cells = pair("ERC20_total_supply", 2*R+1) + pair(payer, R+3) + pair(recipient, R-2) + pair(grant, 77)
    events = list(public["events"])
    same(example_run["before"], dict(cells=cells, events=events), "wrong initial slots")
    for action in (
        [(grant, R+1)], [(grant, R-3), (payer, R-1), (recipient, R+2)],
        [(grant, R-20), (payer, R-18), (payer, R-1)], [(grant, R-20), (payer, R-1), (recipient, R+2)],
        [(grant, R+2)], [(grant, MAXIMUM)], [(payer, R-6), (recipient, R+7)],
        [(recipient, 7), (payer, 2*R-6)], [(recipient, 7), (recipient, 7)],
    ):
        for key, value in action:
            cells[:0] = pair(key, value)

    def event(topic, sender, receiver, amount):
        return [[layout[topic], str(sender), str(receiver)], [str(amount % R), str(amount // R)]]

    def approval(n):
        return event("Approval", 11, 33, n)

    def transfer(n, sender=11, other=22):
        return event("Transfer", sender, other, n)

    events += [approval(R+1), approval(R-3), transfer(4), approval(R-20), transfer(17, other=11),
               approval(R-20), transfer(0), approval(R+2), approval(MAXIMUM), transfer(5),
               transfer(R, 22, 11), transfer(0, 22, 22)]
    same(example_run["after"], dict(cells=cells, events=events), "release balances, grant or events changed")


def reject_controls(raw, text, pair, folder):
    """Ensure all failures are genuine rejections, without running a second VM build."""
    for key, bad in (("entry", "transferFrom"), ("calldata", ["33", str(R), "0"]),
                     ("caller", "011"), ("step_limit", True), ("status", "success")):
        damaged = decode(raw)
        damaged["calls"][0][key] = bad
        try:
            history(canonical(damaged))
        except Rejected:
            continue
        raise Rejected("accepted malformed history field " + key)
    for bad in (text.replace(PREFIX + "denied", "unknown"), text.replace("propext", "unexpected")):
        try:
            audit(bad)
        except Rejected:
            continue
        raise Rejected("accepted changed audit")
    source, compiled = folder / "altered-class.json", folder / "altered-casm.json"
    for i in (0, 1):
        source.write_bytes(pair[0] + b" " * (i == 0))
        compiled.write_bytes(pair[1] + b" " * (i == 1))
        try:
            frozen(source, compiled)
        except Rejected:
            continue
        raise Rejected("accepted altered input bytes")


def prove(args, lean, env, work):
    """Call after prepare + build_abi in an isolated, pinned environment."""
    source_id = driver_sha256()
    pair, pins = frozen(args.source, args.casm)
    oracle = args.oracle.resolve(strict=True)
    oracle_id = sha256_file(oracle)
    supplied = getattr(args, "history", None)
    raw = Path(supplied).read_bytes() if supplied else None
    public = history(raw) if raw is not None else None
    controls = bool(getattr(args, "controls", False))
    default = example()
    work = Path(work).resolve()
    with tempfile.TemporaryDirectory(dir=work) as directory:
        job = Path(directory)
        _, dispatch, projection = bind(oracle, job, pair, pins, None, False)
        same(projection, PROJECTION, "wrong ERC20 code, dispatch, site or getter projection")
        plan = job / "plan.json"
        internal = decode(plan.read_bytes())
        examples = [expand(default, dispatch, controls)]
        if public is not None:
            examples.append(expand(public, dispatch, False))
        if controls:
            examples.append(expand(attempt_controls(), dispatch, False))
        plan.write_bytes(canonical(dict(internal, controls=controls, examples=examples)))
        plan_id = sha256_file(plan)
        text = build(lean, env, work)
        audited = audit(text)
        if controls:
            reject_controls(canonical(default), text, pair, job)
        result = decode(lean_run([lean, *FLAGS, DRIVER], dict(env, HC_OZ_SPEND_PLAN=str(plan)), work))
        same([result[k] for k in ("words", "entries", "sites")], [8604, 19, 40], "wrong projection counts")
        same(len(result["examples"]), len(examples), "missing or unexpected histories")
        checked_example(default, result["examples"][0], pins, controls)
        if controls:
            check_attempts(result["examples"][-1])
        user = None
        if public is not None:
            user = result["examples"][1]
            same([row["entry"] for row in user["rows"]], [row["entry"] for row in public["calls"]],
                 "changed public call list")
            same(sha256_file(Path(supplied)), digest(raw), "supplied history changed")
            user["input_sha256"] = digest(raw)
        same(sha256_file(plan), plan_id, "modified private execution plan")
        same(sha256_file(oracle), oracle_id, "changed compiler oracle")
        same(driver_sha256(), source_id, "changed spend driver")
        require(frozen(args.source, args.casm)[0] == pair, "changed original class")
    bindings = {}
    for name, pc in ENTRIES.items():
        row = dispatch[name]
        same([row[k] for k in ("offset", "kind", "builtins")],
             [pc, "EXTERNAL", ["pedersen", "range_check"]], "different selected entry")
        bindings[name] = dict(selector=row["selector"], offset=pc, calldata_words=4 if name == "transfer_from" else 3)
    return {
        "format": FORMAT, "status": "proved_for_metered_spending", "artifact_status": "pinned",
        "class_sha256": digest(pair[0]), "casm_sha256": digest(pair[1]), "oracle_sha256": oracle_id,
        "vm_source_sha256": VM_PIN, "projection_sha256": projection, "driver_sha256": source_id,
        "cairo": UPSTREAM_VERSION, "profile": "cairoTesting222", "bindings": bindings,
        "code_words": result["words"], "dispatch_entries": result["entries"], "system_sites": result["sites"],
        "scope": "Every MeteredABI.accepts witness on the checked entry and exact public calldata. "
                 "Histories require MeteredHistory.run on a single token and matching observed panic bits.",
        "theorems": [PREFIX + k for k in CLAIMS], "claims": {PREFIX + k: v for k, v in CLAIMS.items()},
        "axioms": audited,
        "limits": {
            "account_bits": 251, "amount_limb_bits": [128, 128], "amount_order": "low, high",
            "maximum_allowance": str(MAXIMUM), "budget_bits": 64, "precharge": 10000,
            "acceptance": "Private steps, memory and hint choices are arbitrary subject to frame acceptance. "
                          "A missing or invalid witness is not an executed panic.",
            "denial": "No accepted success on a failed decision. A payable input may also panic. "
                      "No panic reason, universal liveness or exact gas law is asserted.",
            "separation": "No separation for the sequential world update. Independent allowance accounting "
                          "requires {grant,grant+1} disjoint from each balance pair. Separate debit and credit "
                          "require disjoint balance pairs. Self-transfer preserves the shared balance. "
                          "Supply preservation requires both supply cells outside every write footprint.",
        },
        "examples": result["examples"][0]["rows"], "history": user,
        "controls": {"enabled": controls, "example_indices": [0, 1, 6, 12] if controls else []},
        "compiler_correctness_proved": False, "whole_class_proved": False,
        "deployment_covered": False, "universal_progress_proved": False,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--class", type=Path, dest="source", required=True)
    for key in ("casm", "oracle", "vm-root"):
        parser.add_argument("--" + key, type=Path, required=True)
    parser.add_argument("--history", type=Path, help="a public history in the format in MeteredOZSpend.md")
    parser.add_argument("--controls", action="store_true")
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args()
    try:
        frozen(args.source, args.casm)
        if args.history is not None:
            history(args.history.read_bytes())
        os.environ["LEAN_NUM_THREADS"] = "1"
        with tempfile.TemporaryDirectory(prefix="hc-oz-spend-") as name:
            work = Path(name).resolve()
            lean, env = prepare(args.vm_root.resolve(), work, ROOTS, VM_PIN)
            build_abi(lean, env, work)
            result = prove(args, lean, env, work)
    except (ValueError, KeyError, IndexError, TypeError, OSError, subprocess.SubprocessError) as error:
        reason = " ".join(str(error).split())
        if args.json:
            print(json.dumps(dict(format=FORMAT, status="refused", reason=reason)))
        else:
            print("[OZ spending] " + reason, file=sys.stderr)
        return 1
    print(json.dumps(result, sort_keys=True) if args.json else
          "Checked transfer, approve and transfer_from safety for accepted original metered ERC20 frames")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
