"""Replay a named, finite specification against a user-supplied metered class pair.

The specification is data. Neither an executable adapter nor a new trusted
rule is needed for a new class. A successful trace is never a certificate.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import UPSTREAM_VERSION, sha256_file  # noqa: E402
from check_class_binding import PRIME, abi_selectors, decode, require, run, same  # noqa: E402
from check_contract_vm import BRIDGE, ROOTS, VM_PIN, build_abi, compare, plan, prepare, reference  # noqa: E402
from contract_coverage import table  # noqa: E402

FORMAT = "hc-contract-case/v1"
FIELDS = {"name", "caller", "calldata", "gas", "status", "values", "gas_left", "effects"}


def integer(n, bound):
    return type(n) is int and 0 <= n < bound


def words(xs):
    return isinstance(xs, list) and all(
        isinstance(x, str) and len(x) <= 76 and x.isascii() and x.isdecimal()
        and str(int(x)) == x and int(x) < PRIME for x in xs)


def contract_spec(doc, source, image):
    require(set(doc) == {"format", "property", "class_sha256", "casm_sha256", "address", "calls"},
            "incorrect case fields")
    require(doc["format"] == FORMAT and isinstance(doc["property"], str) and doc["property"].strip(),
            "missing property name or wrong case format")
    require(sha256_file(source) == doc["class_sha256"] and sha256_file(image) == doc["casm_sha256"],
            "case targets different artifacts")
    require(integer(doc["address"], 2**251) and isinstance(doc["calls"], list) and doc["calls"],
            "invalid address or empty history")
    requests = []
    for i, x in enumerate(doc["calls"]):
        require(set(x) == FIELDS and isinstance(x["name"], str) and
                integer(x["caller"], 2**251) and integer(x["gas"], 2**63+1) and x["gas"] >= 10000 and
                integer(x["gas_left"], x["gas"]+1) and words(x["calldata"]) and words(x["values"]) and
                x["status"] in ("panic", "success") and isinstance(x["effects"], list),
                f"invalid call {i}")
        requests.append({k: x[k] for k in ("name", "caller", "calldata", "gas")} |
                        {"address": doc["address"], "probe_status": True})
    return requests


def setup(oracle, directory, source, image, calls):
    first, second = decode(source.read_bytes()), decode(image.read_bytes())
    require(table(first).keys() == table(second).keys(), "Sierra and CASM dispatch differ")
    names = abi_selectors(oracle, directory, first["abi"])
    require(len(names) == len(table(first)), "wrong number of ABI entries")
    inputs, stock = directory / "decoded", directory / "stock.json"
    run(oracle, "class-inputs", source, "-o", inputs)
    run(oracle, "class-casm", source, "-o", stock)
    same(decode(stock.read_bytes()), {k: v for k, v in second.items() if k != "pythonic_hints"},
         "compiled class differs from metered compiler output")
    entry = plan(second, names, calls, first, inputs)
    local = directory / "plan.json"
    local.write_text(json.dumps(entry))
    return local, source, inputs, stock


def check(doc, calls, entry, rust, vm):
    compare(calls, rust, vm, fixture_rules=False)
    history = []
    for i, (wanted, q, r, v) in enumerate(zip(doc["calls"], entry["calls"], rust, vm, strict=True)):
        where = f"{doc['property']} at call {i} ({q['name']})"
        ctx = r["execution_context"]
        same([ctx["caller_address"], ctx["contract_address"], ctx["entry_point_selector"]],
             [str(q["caller"]), str(q["address"]), q["selector"]], f"{where} dispatch")
        for field in ("status", "values", "effects", "gas_left"):
            value = v["gas_counter" if field == "gas_left" else field]
            same(value, wanted[field], f"{where} expected {field} {wanted[field]}, got {value}")
        history.append(dict(v, selector=q["selector"], offset=q["offset"], name=q["name"],
                            caller=q["caller"], gas=q["gas"], calldata=q["calldata"]))
    return {"format": "hc-contract-example/v1", "scope": "finite history", "property": doc["property"],
            "vm_source_sha256": VM_PIN, "cairo": UPSTREAM_VERSION, "class_sha256": doc["class_sha256"],
            "casm_sha256": doc["casm_sha256"], "address": doc["address"], "observations": history,
            "claims": [], "source_covered": False, "deployment_covered": False}


def exercise(args, work):
    # Hash and execute the same private copies. A changing external file cannot
    # splice a different image into either replay.
    src, img, spec = [work / name for name in ("class.json", "image.json", "case.json")]
    for path, copy in zip((args.source, args.casm, args.case), (src, img, spec), strict=True):
        copy.write_bytes(path.read_bytes())
    doc = decode(spec.read_bytes())
    calls = contract_spec(doc, src, img)
    job = setup(args.oracle, work, src, img, calls)
    rust = reference(args, calls, *job)
    lean, env = prepare(args.vm_root.resolve(), work, ROOTS, VM_PIN)
    build_abi(lean, env, work)
    result = subprocess.run([lean, "-DwarningAsError=true", "-DautoImplicit=false", "--run", BRIDGE, job[0]],
                            env=env, stdout=subprocess.PIPE, timeout=1800)
    require(result.returncode == 0, result.stdout[-2000:])
    report = check(doc, calls, decode(job[0].read_bytes()), rust, decode(result.stdout))
    require(calls == contract_spec(doc, src, img), "input changed during replay")
    return dict(report, case_sha256=sha256_file(spec))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--class", type=Path, dest="source", required=True)
    for name in ("casm", "case", "vm-root", "oracle", "runner"):
        parser.add_argument("--" + name, type=Path, required=True)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="hc-contract-case-") as tmp:
        report = exercise(args, Path(tmp))
    print(json.dumps(report, sort_keys=True, indent=1))


if __name__ == "__main__":
    main()
