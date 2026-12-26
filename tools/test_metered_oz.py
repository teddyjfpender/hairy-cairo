"""Prove the pinned original OpenZeppelin ERC20Upgradeable read paths.

Use an isolated metered VM preparation. Supply --query FILE to check one
public typed storage example in addition to the general theorems.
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
from check_class_binding import (PRIME, Rejected, abi_selectors, canonical, decode,  # noqa: E402
                                 digest, require, same)
from check_contract_case import setup  # noqa: E402
from check_contract_vm import ROOTS, VM_PIN, build_abi, prepare, request  # noqa: E402
from test_metered_payment import AXIOMS, FLAGS, MODULES, lean_run  # noqa: E402

FORMAT = "hc-metered-oz-getters/v1"
RECORD = TOOLS.parent / "conformance/host/erc20-cells.json"
DRIVER = TOOLS / "MeteredOZCheck.lean"
SHARED = MODULES + tuple("MeteredPayment" + name for name in (
    "Values", "Calculation", "Step", "CPU", "Routes", "Template", "Memory", "Receipt",
    "Reply", "EntryFacts"))
READS = tuple("MeteredOZ" + name for name in (
    "Goals", "Owner", "Supply", "Template", "Memory", "Receipt", "Range", "IO",
    "Visits", "Frame", "Progress", "Cases"))
AUDITED = {f"MeteredOZ.{n}" for n in (
    "enforced", "lengthSum", "owner_all", "supply_all", "rowCount", "cpu_sound",
    "install", "bound", "closed", "shape_ok", "rangePort", "program", "input",
    "output", "header", "ports", "seen", "visits_ok", "admission_ok", "boundary_ok",
    "complete", "target_exact", "getter_progress")}
KEYS = ("Ownable_owner", "ERC20_total_supply")
# Minimum debit before refund, net spend, step count, range-check cells.
LIMITS = {"owner": (19280, 18480, 33, 4),
          "total_supply": (37850, 35770, 55, 3),
          "totalSupply": (37850, 35770, 55, 3)}


def frozen(source, casm):
    pins = decode(RECORD.read_bytes())
    pair = source.read_bytes(), casm.read_bytes()
    for item, field in zip(pair, ("source", "compiled"), strict=True):
        same(digest(item), pins[field], f"unsupported OZ release bytes ({field})")
    return pair, pins


def query(raw, pins):
    fields = {"entry", "caller", "address", "budget", "step_limit", "cells", "events"}
    row = decode(raw)
    require(type(row) is dict and set(row) == fields, "unexpected or missing query fields")
    entry = row["entry"]
    require(type(entry) is str and entry in LIMITS, "unsupported getter")
    minimum, _, steps, _ = LIMITS[entry]

    def natural(value, upper):
        require(type(value) is str and len(value) <= 76 and re.fullmatch(r"0|[1-9][0-9]*", value)
                and int(value) < upper, "noncanonical or out-of-range query word")
        return int(value)

    for key in ("caller", "address"):
        natural(row[key], 2**251)
    require(natural(row["budget"], 2**63 + 1) >= minimum, "below funded gas profile")
    require(type(row["step_limit"]) is int and row["step_limit"] >= steps, "unsupported step limit")
    cells = {}
    for name in ("cells", "events"):
        require(type(row[name]) is list, "expected an array of " + name)
        for pair in row[name]:
            require(type(pair) is list and len(pair) == 2, "expected a pair in " + name)
            if name == "cells":
                cells.setdefault(natural(pair[0], 2**251), natural(pair[1], PRIME))
            else:
                for words in pair:
                    require(type(words) is list, "expected event keys and data")
                    for word in words:
                        natural(word, PRIME)
    for key in slots(pins, entry):
        require(cells.get(int(key), 0) < 2**(251 if entry == "owner" else 128),
                "unsupported visible slot value")
    return row


def slots(pins, entry):
    owner, low = (pins["layout"][k] for k in KEYS)
    return [owner] if entry == "owner" else [low, str(int(low) + 1)]


def audit(text):
    pattern = r"'(MeteredOZ\.\w+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
    names = {}
    for name, raw in re.findall(pattern, text):
        require(name not in names, "duplicate axiom audit")
        used = {item.strip() for item in raw.split(",")} if raw else set()
        require(used <= AXIOMS, "unexpected transitive assumptions for " + name)
        names[name] = sorted(used)
    same(sorted(names), sorted(AUDITED), "missing or unexpected OZ proof audit")
    return names


def build_proofs(lean, env, work, controls):
    spec = Path("HairyCairoSpec/Host/Payment.lean")
    lean_run([lean, *FLAGS, "-o", work / spec.with_suffix(".olean"), spec], env, TOOLS.parent / "spec")
    messages = []
    for name in SHARED + READS:
        out = lean_run([lean, *FLAGS, "-o", work / f"{name}.olean", f"{name}.lean"], env, TOOLS)
        if name in READS:
            messages.append(out.decode())
    text = "\n".join(messages)
    result = audit(text)
    if controls:
        for damaged in (text.replace("MeteredOZ.owner_all", "missing"),
                        text.replace("propext", "unexpectedAssumption")):
            try:
                audit(damaged)
            except Rejected:
                continue
            raise Rejected("accepted a damaged proof audit")
    return result


def bind(oracle, folder, pair, pins, submitted, controls):
    source, casm = folder / "class.json", folder / "casm.json"
    source.write_bytes(pair[0])
    casm.write_bytes(pair[1])
    # The compiler reader requires a name for every entry, including those
    # outside our proof. These descriptors never serve as test results.
    plan_file, *_ = setup(oracle, folder, source, casm, [request(n) for n in pins["entries"]])
    plan = decode(plan_file.read_bytes())
    by_name = {v: str(int(k, 16)) for (_, k), v in abi_selectors(
        oracle, folder, [{"type": "function", "name": name} for name in KEYS]).items()}
    same(by_name, {k: pins["layout"][k] for k in KEYS}, "unexpected ERC20 layout")
    sites = [{"pc": pc, "reg": h["base"]["register"], "offset": h["base"]["offset"], "delta": h["add"]}
             for pc, h in plan["hints"] if h["kind"] == "SystemCall"]
    projected = dict(words=plan["words"], dispatch=plan["dispatch"], sites=sites,
                     keys=[by_name[k] for k in KEYS])
    private = folder / "projection.json"
    private.write_bytes(canonical(dict(projected, controls=controls, query=submitted)))
    require(frozen(source, casm)[0] == pair, "modified compiler inputs")
    dispatch = {row["name"]: row for row in plan["calls"]}
    return private, dispatch, digest(canonical(projected))


def checked(row, request_data, pins, dispatch):
    name = request_data["entry"]
    _, cost, steps, used = LIMITS[name]
    for field in ("entry", "caller", "address", "budget", "step_limit"):
        same(row[field], request_data[field], "changed public " + field)
    state = {k: request_data[k] for k in ("cells", "events")}
    for k in ("before", "after"):
        same(row[k], state, "getter changed storage or events")
    cells = dict(reversed(state["cells"]))
    keys = slots(pins, name)
    words = [cells.get(k, "0") for k in keys]
    budget = int(request_data["budget"])
    reads = [{"key": k, "value": words[i], "gas": str(budget-LIMITS[name][0]+5000*(len(keys)-i))}
             for i, k in enumerate(keys)]
    expected = dict(outcome="success", reads=reads, return_words=words, steps=steps, spent=str(cost),
                    remaining=str(budget-cost), range_check=[used], selector=dispatch[name]["selector"],
                    offset=dispatch[name]["offset"], calldata=[], typed_frame_accepted=True,
                    closed_frame_accepted=True)
    same({k: row[k] for k in expected}, expected, "getter receipt mismatch")


def prove(args, lean, env, work):
    """Use only after prepare and build_abi, with a private work directory."""
    pair, pins = frozen(args.source, args.casm)
    oracle = args.oracle.resolve(strict=True)
    identity = sha256_file(oracle)
    supplied = getattr(args, "query", None)
    raw = Path(supplied).read_bytes() if supplied else None
    submitted = query(raw, pins) if raw is not None else None
    controls = bool(getattr(args, "controls", False))
    work = work.resolve()
    with tempfile.TemporaryDirectory(dir=work) as directory:
        job, dispatch, projection = bind(oracle, Path(directory), pair, pins, submitted, controls)
        audited = build_proofs(lean, env, work, controls)
        result = decode(lean_run([lean, *FLAGS, "--run", DRIVER, job], env, work))
        same(result["status"], "checked", "proof targets refused")
        same([result[k] for k in ("words", "entries", "sites")], [8604, 19, 40], "wrong projection")
        same(result["rejected_frames"], 20 if controls else 0, "incomplete frame controls")
        for name, row in zip(LIMITS, result["examples"], strict=True):
            minimum, _, steps, _ = LIMITS[name]
            checked(row, dict(entry=name, caller=str(2**251-1), address=str(2**251-1),
                              budget=str(minimum), step_limit=steps, **row["before"]), pins, dispatch)
        if raw is None:
            same(result["query"], None, "unexpected query")
        else:
            checked(result["query"], submitted, pins, dispatch)
            same(sha256_file(Path(supplied)), digest(raw), "query changed during check")
            result["query"]["input_sha256"] = digest(raw)
        require(frozen(args.source, args.casm)[0] == pair, "artifact changed during check")
        same(sha256_file(oracle), identity, "compiler oracle changed during check")
    return {
        "format": FORMAT, "status": "proved_for_metered_getters", "artifact_status": "pinned",
        "class_sha256": digest(pair[0]), "casm_sha256": digest(pair[1]), "oracle_sha256": identity,
        "vm_source_sha256": VM_PIN, "projection_sha256": projection, "cairo": UPSTREAM_VERSION,
        "code_words": result["words"], "dispatch_entries": result["entries"],
        "system_sites": result["sites"], "profile": "cairoTesting222",
        "scope": "Every accepted owner, total_supply and totalSupply witness preserves storage and events. "
                 "Success reads and returns the live typed words in order. Panic rolls back.",
        "progress": "Constructed accepted calls with empty calldata, 251-bit caller, address and keys, "
                    "felt storage, typed visible words, budget at most 2^63 and stated lower bounds",
        "bindings": {k: dict(selector=dispatch[k]["selector"], offset=dispatch[k]["offset"],
                             keys=slots(pins, k), word_bits=251 if k == "owner" else 128,
                             minimum_budget=g, net_spend=c, minimum_step_limit=n, range_cells=u)
                     for k, (g, c, n, u) in LIMITS.items()},
        "theorems": ["MeteredOZ." + k for k in ("owner_all", "supply_all", "getter_progress")],
        "axioms": audited,
        "assumptions": ["Reviewed artifact and VM pins, compiler oracle, projection reader and Lean",
                        "Soundness uses MeteredABI.accepts on this exact entry and receipt",
                        "Construction uses valid public inputs, no supplied private execution"],
        "examples": result["examples"], "query": result["query"],
        "controls": {"enabled": controls, "rejected_frames": result["rejected_frames"],
                     "rejected_audits": 2 if controls else 0},
        "compiler_correctness_proved": False, "whole_class_proved": False, "deployment_covered": False,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--class", type=Path, dest="source", required=True)
    for flag in ("casm", "vm-root", "oracle"):
        parser.add_argument("--" + flag, type=Path, required=True)
    parser.add_argument("--query", type=Path, help="one public query, see tools/MeteredOZ.md")
    parser.add_argument("--controls", action="store_true")
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args()
    try:
        _, pins = frozen(args.source, args.casm)
        if args.query is not None:
            query(args.query.read_bytes(), pins)
        os.environ["LEAN_NUM_THREADS"] = "1"
        with tempfile.TemporaryDirectory(prefix="hc-oz-") as directory:
            work = Path(directory).resolve()
            lean, env = prepare(args.vm_root.resolve(), work, ROOTS, VM_PIN)
            build_abi(lean, env, work)
            result = prove(args, lean, env, work)
    except (ValueError, KeyError, IndexError, TypeError, OSError, subprocess.SubprocessError) as error:
        reason = " ".join(str(error).split())
        if args.json:
            print(json.dumps(dict(format=FORMAT, status="refused", reason=reason)))
        else:
            print("[OBL-OZ-GETTERS] " + reason, file=sys.stderr)
        return 1
    print(json.dumps(result, sort_keys=True) if args.json else
          "Verified owner and both supply getters on the pinned ERC20Upgradeable class")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
