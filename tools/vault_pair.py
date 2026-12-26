"""Test disjoint caller and callee state across both directions of rollback.

Reuse the registry and calls of the local OpenZeppelin vault runner, with
two small Scarb classes whose operations fit the differential VM profile.
"""
from __future__ import annotations

from copy import deepcopy
import json
import shutil
import subprocess
import sys

from _common import REPO, UPSTREAM_VERSION, sha256_file
from check_class_binding import Rejected, abi_selectors, decode, require, run, same
from contract_coverage import table
from fetch_scarb import install

sys.path.insert(0, str(REPO / "bench/contracts"))
from vault_scenario import ASSET, VAULT, binding, call  # noqa: E402

EXAMPLE = REPO / "docs/guide/examples/payment-vault"
RECORD = REPO / "conformance/vault-vm.json"


def history(gas):
    calls = [call(ASSET, "constructor", [VAULT, 100, 20], [])]
    # Successful spend, caught child panic, successful child with parent
    # panic, then a spend that needs the restored allowance.
    for amount, accept, result, attempts, balances in [
        (5, 1, [1], 1, [95, 5, 15]),
        (16, 1, [0], 2, [95, 5, 15]),
        (2, 0, None, 2, [95, 5, 15]),
        (15, 1, [1], 3, [80, 20, 0]),
    ]:
        errors = ["vault rejected"] if result is None else []
        calls.extend([call(VAULT, "pay", [ASSET, amount, accept], result, *errors),
                      call(VAULT, "attempts", [], [attempts]), call(ASSET, "balances", [], balances)])
    return [dict(q, gas=gas, calldata=list(map(str, q["calldata"]))) for q in calls]


def merge(vault, asset, calls):
    data = {}
    for q in vault["calls"] + asset["calls"]:
        data[q["name"]] = {k: q[k] for k in ("selector", "offset", "builtins", "kind", "spending") if k in q}
    peer = {"dispatch": asset["dispatch"], "words": asset["words"], "hints": asset["hints"], "address": ASSET,
            "external": dict(data["transfer_from"], controls=True)}
    return dict(vault, address=VAULT, peer=peer,
                calls=[dict(q, controls=True, **data[q["name"]]) for q in calls])


def build(args, work, asset, plan, gas):
    directory = work / "vault"
    (directory / "src").mkdir(parents=True)
    for path in ("Scarb.toml", "src/lib.cairo"):
        shutil.copyfile(EXAMPLE / path, directory / path)
    scarb = install(UPSTREAM_VERSION, verify_only=True)
    subprocess.run([scarb, "--offline", "build"], cwd=directory, check=True, timeout=300)
    base = directory / "target/dev/vault_Vault"
    cls, image = base.with_suffix(".contract_class.json"), base.with_suffix(".compiled_contract_class.json")
    source, code = decode(cls.read_bytes()), decode(image.read_bytes())
    require(table(source).keys() == table(code).keys(), "vault dispatch")
    run(args.oracle, "class-inputs", cls, "-o", directory / "decoded")
    run(args.oracle, "class-casm", cls, "-o", directory / "stock.json")
    same(code, decode((directory / "stock.json").read_bytes()), "Scarb vault image mismatch")
    methods = abi_selectors(args.oracle, directory, source["abi"])
    name, _, path, token, _, compiled = asset
    require(name == "reference", "expected the original asset")
    row = binding(ASSET, token, compiled)
    row.update({"class": str(token.resolve()), "stock": str(compiled.resolve())})
    registry = dict(format="o2-registry/v1", root=binding(VAULT, cls, image), contracts=[row])
    calls = history(gas)
    fixture = dict(registry=registry, include_effects=True, include_frame_resources=True, calls=calls)
    (directory / "scenario.json").write_text(json.dumps(fixture))
    main = plan(code, methods, [q for q in calls if q["address"] == VAULT], source, directory / "decoded")
    local = directory / "plan.json"
    local.write_text(json.dumps(merge(main, decode(path.read_bytes()), calls)))
    return local


def rust(args, directory):
    base = directory / "target/dev/vault_Vault"
    return decode(run(args.runner, "contract", directory / "decoded/input.sierra.json",
                      "--class", base.with_suffix(".contract_class.json"),
                      "--stock", base.with_suffix(".compiled_contract_class.json"),
                      "--entry-costs", directory / "decoded/input.entries.json",
                      "--scenario", directory / "scenario.json"))


def frame(q, observed, vm, measured, budget, committed, label):
    ctx = observed["execution_context"]
    same([ctx["contract_address"], ctx["caller_address"], ctx["entry_point_selector"]],
         [str(q["address"]), str(q["caller"]), q["selector"]], f"{label} caller or dispatch")
    same([measured["address"], measured["selector"], measured["committed"], measured["status"]],
         [str(q["address"]), q["selector"], committed, vm["status"]], f"{label} commit or dispatch")
    same(observed["gas_consumed"] + vm["gas_counter"], budget, f"{label} gas accounting")
    for key in ("status", "values", "gas_counter"):
        same(observed[key], vm[key], f"{label} {key}")
    work = measured["exclusive"]
    same([work["steps"], work["builtins"].get("range_check_builtin", 0)],
         [vm["steps"], vm["range_check"]], f"{label} resource accounting")


def compare(entry, report, rows):
    samples = report["frame_resources"]["stock"]
    frames = {(f["call_index"], tuple(f["path"])): f for f in samples}
    require(len(frames) == len(samples) == 17, "expected 13 calls and four nested transfers")
    for i, (q, root, vm) in enumerate(zip(entry["calls"], report["calls"], rows, strict=True)):
        label = f"vault case {i}"
        same([root["name"], vm["status"], vm["values"]],
             [q["name"], q["status"], list(map(str, q["expect"]))], f"{label} declared result")
        frame(q, root, vm, frames[i, ()], q["gas"], q["status"] == "success", label)
        if q["name"] != "pay":
            same(root["effects"], vm["effects"], f"{label} readback")
            continue
        same([e[0] for e in vm["effects"]], ["StorageRead", "StorageWrite", "CallContract"], label)
        same(root["effects"][:-1], vm["effects"][:-1], f"{label} parent journal")
        x, y = root["effects"][-1], vm["effects"][-1]
        same(x[:8], y[:8], f"{label} syscall")
        callee = dict(entry["peer"]["external"], caller=VAULT, address=ASSET)
        same(y[2:5], [str(ASSET), callee["selector"], [str(q["calldata"][1])]], f"{label} child inputs")
        child = y[8]
        committed = q["status"] == "success" and child["status"] == "success"
        frame(callee, x[8], child, frames[i, (0,)], int(y[1])-51000, committed, f"{label} child")
        same(x[8]["effects"], child["effects"], f"{label} child journal")
        same(child["spending_ok"], True, f"{label} child allowance")
        same(child["status"], "panic" if i == 4 else "success", f"{label} child status")
        same([e[0] for e in child["effects"]][4:8],
             ["StorageWrite", "StorageRead", "StorageWrite", "EmitEvent"], f"{label} provisional writes")


def evidence(local, report, line, pin):
    entry, rows = decode(local.read_bytes()), decode(line.encode())
    registry = decode(local.with_name("scenario.json").read_bytes())["registry"]
    for item in [registry["root"], *registry["contracts"]]:
        item["address"] = str(item["address"])
        item.pop("class", None)
        item.pop("stock", None)
    same(report["registry"], registry, "unbound vault or token")
    compare(entry, report, rows)
    for i, field in [(1, "selector"), (4, "effects"), (7, "gas"), (8, "values"), (9, "values")]:
        altered = deepcopy(rows)
        if field == "selector":
            altered[i]["effects"][-1][3] = "0"
        elif field == "gas":
            altered[i]["effects"][-1][8]["gas_counter"] += 1
        elif field == "effects":
            altered[i][field][-1][8][field].pop()
        else:
            altered[i][field] = ["3"] if i == 8 else ["93", "7", "13"]
        try:
            compare(entry, report, altered)
        except Rejected:
            continue
        raise Rejected(f"accepted changed {field} or rollback at {i}")
    records = [dict(v, request=q) for q, v in zip(entry["calls"], rows, strict=True)]
    total = sum(f["exclusive"]["steps"] for f in report["frame_resources"]["stock"])
    print(f"Vault and asset — 13 calls, 4 child frames, {total} checked instructions")
    return {"format": "hc-vault-call-tests/v1", "cairo": UPSTREAM_VERSION, "vm_source_sha256": pin,
            "vault_source_sha256": sha256_file(EXAMPLE / "src/lib.cairo"),
            "registry": registry, "observations": records, "steps": total}


def verify(result, write):
    if write:
        RECORD.write_text(json.dumps(result, indent=1, sort_keys=True) + "\n")
    else:
        same(result, decode(RECORD.read_bytes()), "vault observations changed, review with --write")
