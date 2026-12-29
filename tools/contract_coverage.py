"""Run the metered contract gate. No class-level certificate counts as a selector test.

The class pair and its dispatch table are fixed before invoking hc. The report
separates wrapper layout, original metered class checks and individual VM probes.
"""
from __future__ import annotations

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import REPO, UPSTREAM_VERSION, sha256_file  # noqa: E402
from check_class_binding import KINDS, abi_selectors, canonical, decode, digest, fixture_root, require, run, same  # noqa: E402

BASELINE = REPO / "conformance/certify-coverage.json"
RECORD = REPO / "conformance/contract-coverage.json"
PAIRS = REPO / "docs/spec/class-binding-fixtures.json"
# Original admission set. Changing the record cannot shrink the denominator.
COUNTS = (17, 116)
FORMAT = "hc-contract-coverage/v1"


def key(kind, selector):
    return kind.lower().replace("_", "-"), hex(int(selector, 16))


def table(doc):
    rows = doc["entry_points_by_type"]
    require(set(rows) == set(KINDS), "dispatch kinds")
    result = {}
    for kind in KINDS:
        for row in rows[kind]:
            k = key(kind, row["selector"])
            require(k not in result, "repeated selector")
            result[k] = row
    return result


def pair(root, name, pin):
    cls = root / f"{name}.contract_class.json"
    casm = root / f"{name}.compiled_contract_class.json"
    require(sha256_file(cls) == pin["original_sha256"] and sha256_file(casm) == pin["compiled_sha256"],
            f"{name} changed class pair")
    return cls, casm


def describe(sierra, entry):
    by_id = {t["id"]["id"]: t["long_id"] for t in sierra["type_declarations"]}
    require(len(by_id) == len(sierra["type_declarations"]), "duplicate type")
    function = sierra["funcs"][entry["function_idx"]]

    def shape(n, depth):
        require(depth > 0, "recursive entry type")
        ty = by_id[n]
        children = [shape(a["Type"]["id"], depth-1) for a in ty["generic_args"] if "Type" in a]
        return ty["generic_id"] + ("<" + ",".join(children) + ">" if children else "")

    params, results = [[t["id"] for t in function["signature"][k]] for k in ("param_types", "ret_types")]
    require(params[:-1] == results[:-1] and len(params) >= 3, "implicit boundary")
    implicits = [{"id": n, "type": shape(n, 16)} for n in params[:-1]]
    return {"implicit": implicits, "function_id": function["id"]["id"], "statement": function["entry_point"],
            "parameter": {"id": params[-1], "layout": shape(params[-1], 16)},
            "result": {"id": results[-1], "layout": shape(results[-1], 16)}}


def inventory(oracle, cls, casm, work):
    first, second = decode(cls.read_bytes()), decode(casm.read_bytes())
    methods = {key(k, sel): name for (k, sel), name in abi_selectors(oracle, work, first["abi"]).items()}
    inputs = work / "inputs"
    run(oracle, "class-inputs", cls, "-o", inputs)
    sierra = decode((inputs / "input.sierra.json").read_bytes())
    declared, compiled = table(first), table(second)
    require(declared.keys() == compiled.keys() == methods.keys(), "Sierra/ABI/CASM dispatch mismatch")
    rows = []
    for k in sorted(declared):
        c = compiled[k]
        row = describe(sierra, declared[k])
        rows.append(dict(row, kind=k[0], selector=k[1], name=methods[k],
                         offset=c["offset"], builtins=c["builtins"]))
    return rows


def admission(name, rows, pin, baseline):
    expected = baseline[name]
    # The record has the answer of `finished-calls`, on request, for each entry point by its kind and name.
    require(len(rows) == len(expected["entry_points"]), "changed number of entries")
    require({f"{r['kind']} {r['name']}" for r in rows} == set(expected["entry_points"]), "changed entry points")
    first = min(rows, key=lambda r: r["statement"])
    blocked = next((t for t in first["implicit"] if t["type"] not in ("RangeCheck", "GasBuiltin")), None)
    diagnostic = {"statement": first["statement"], "function_id": first["function_id"],
                  "implicit_outside_scalar_domain": blocked, "result_layout": first["result"]["layout"]}
    return {"identity": pin, "entries": rows, "first_wrapper": diagnostic,
            "default_class_claims": expected["claims"],
            "class_refusals": expected["refused"]}


def inspect(args, cls, casm, rows):
    env = {k: v for k, v in os.environ.items() if not k.startswith("HC_") or k == "HC_CORELIB"}
    env.update(HC_ORACLE=str(args.oracle), HC_HS=str(args.hs), HC_CHECK=str(args.checker))
    if args.class_check:
        env["HC_CLASS_CHECK"] = str(args.class_check)
        for variable in ("HC_HOST_RUN", "HC_CAIRO_VM_LEAN"):
            if os.getenv(variable):
                env[variable] = os.environ[variable]
    # Run the real required-claim command even on a build with no class prover.
    command = [args.hc, "certify", cls, "--casm", casm, "--require", "contract-class", "--json"]
    if args.class_check:
        command.extend(["--timeout", "1200"])
    result = subprocess.run(command, env=env, capture_output=True, timeout=1300 if args.class_check else 600)
    require(result.returncode in (0, 1), f"{cls.name} {result.stderr[-500:]} {result.stdout[-500:]}")
    report = decode(result.stdout)
    [unit] = report["units"]
    require(unit["metered"] and unit["sha256"]["input.contract_class.json"] == sha256_file(cls),
            "wrong input class")
    checks = {item["id"]: item for item in unit["checks"]}
    image = checks["compiled-class"]["receipt"]
    require(image["file_sha256"] == sha256_file(casm) and
            {"hints", "segment lengths", "entry points", "bytecode"} <= set(image["equal"]),
            "missing or incomplete compiled class comparison")
    require(checks["sierra-casm-complete"]["status"] == "accepted", "lost validated lowering")
    by_selector = {(e["kind"], hex(int(e["selector"], 16))): e for e in unit["entry_points"]}
    require(len(by_selector) == len(unit["entry_points"]) == len(rows), "wrong number of entries")
    for row in rows:
        seen = by_selector[row["kind"], row["selector"]]
        require(all(seen[k] == row[k] for k in ("function_id", "statement", "offset")), "changed dispatch")
    # `finished-calls` is a weaker claim with premises of its own. It runs only on request, and nobody asks for it here.
    # `contract-source` is no claim at all: its reader of Cairo is tested and not proved.
    require(not {"finished-calls", "contract-source"} & set(checks), "a weaker claim among the results of the gate")
    names = ("sierra-casm-typed", "sierra-casm-outcomes", "contract-class")
    evidence = {n: {k: checks[n][k] for k in ("status", "reason")} for n in names if n in checks}
    contract = checks["contract-class"]["status"] == "accepted"
    require(contract == (result.returncode == 0) == ("contract-class" in report["claims"]),
            "required claim was silently downgraded")
    require(report["source_covered"] is False, "a raw class does not cover source")
    record = {"class_checks": evidence, "source": "no source supplied", "deployment": "unproved",
              "named_properties": [], "assumptions": unit["assumptions"], "sha256": unit["sha256"]}
    # Keep the fresh, bound class verdict, including its separate per-entry
    # scopes. This invocation required only contract-class. Do not infer
    # contract-entry or typed Sierra claims from the number of named rows.
    if args.class_check:
        record["class_receipt"] = checks["contract-class"]["receipt"]
    return record


def measure(args):
    root = fixture_root(UPSTREAM_VERSION)
    pins = decode(PAIRS.read_bytes())[UPSTREAM_VERSION]
    baseline = decode(BASELINE.read_bytes())["classes"]
    require(pins.keys() == baseline.keys(), "changed class set")

    def entry(name):
        cls, casm = pair(root, name, pins[name])
        with tempfile.TemporaryDirectory(prefix="hc-dispatch-") as tmp:
            rows = inventory(args.oracle, cls, casm, Path(tmp))
        static = admission(name, rows, pins[name], baseline)
        if args.inventory_only:
            return static, {}
        observed = inspect(args, cls, casm, rows)
        for check, reason in static["class_refusals"].items():
            require(observed["class_checks"][check] == {"status": "refused", "reason": reason},
                    f"{name}: update default refusal for {check}")
        if "typed-family" in static["default_class_claims"]:
            require(any(observed["class_checks"].get(check, {}).get("status") == "accepted"
                        for check in ("sierra-casm-outcomes", "sierra-casm-typed")),
                    f"{name}: lost the separate typed-family check")
        return static, observed

    classes, evidence = {}, {}
    names = sorted(pins)
    with ThreadPoolExecutor(max_workers=max(1, int(os.environ.get("HC_CHECK_JOBS", "2")))) as pool:
        for name, (facts, results) in zip(names, pool.map(entry, names), strict=True):
            classes[name] = facts
            evidence[name] = results
    count = sum(len(c["entries"]) for c in classes.values())
    require((len(classes), count) == COUNTS, "expected all 17 classes and 116 entry points")
    return {"format": FORMAT, "cairo": UPSTREAM_VERSION, "classes": classes}, evidence


REQUIRED = ("sierra-casm-typed", "sierra-casm-outcomes", "contract-class")


def proof_inputs(digests):
    """The installed v2 prover takes six files. hc adds its own dispatch file to the unit."""
    names = {"input.contract_class.json", "sierra.json", "casm.json", "cert.json", "gas.json", "costs.json"}
    require(set(digests) == names | {"class-entries.json"}, "wrong class input inventory")
    return {name: digests[name] for name in names}


def coverage(inventory, observed):
    """Count actual class statuses. Entry rows label a narrower, named domain.

    A row in an external receipt need not be an independently requested CLI
    claim. Neither these rows nor an accepted VM theorem repair compiler gaps.
    """
    results = Counter()
    for name, facts in observed.items():
        checks = facts["class_checks"]
        accepted = {k for k in REQUIRED if checks.get(k, {}).get("status") == "accepted"}
        results.update(accepted)
        rows = inventory["classes"][name]["entries"]
        # hc stages a separate table for its finished-calls checker. Bind it
        # to the original dispatch even when no class proof is available.
        bound = proof_inputs(facts["sha256"])
        ordered = sorted(rows, key=lambda e: int(e["selector"], 16))
        tables = {name: [[str(int(e["selector"], 16)), e["function_id"], e["offset"]]
                         for e in ordered if e["kind"] == kind]
                  for name, kind in (("constructor", "constructor"), ("external", "external"), ("l1_handler", "l1-handler"))}
        same(facts["sha256"]["class-entries.json"], digest(canonical(tables) + b"\n"),
             "wrong class dispatch digest")
        if set(REQUIRED) <= accepted:
            results["all_three_classes"] += 1
            results["entries_in_those_classes"] += len(rows)
        receipt = facts.get("class_receipt") or {}
        if (receipt.get("ok") is not True or receipt.get("profile") != "hc-metered-class/v1"
                or receipt.get("scope") != "compiled-vm"):
            continue
        require(receipt["sha256"] == bound, "wrong metered proof inputs")
        methods = {(e["kind"], e["selector"]): e for e in rows}
        for entry in receipt["entries"]:
            target = methods.pop((entry["kind"], entry["selector"]), None)
            require(target and all(entry[k] == target[k] for k in ("function_id", "statement", "offset")),
                    "wrong metered proof entry")
            if entry["reason"]:
                continue
            require(entry["claim"] == "contract-entry" and entry["domain"] and
                    entry["theorem"] in receipt["proof"]["theorems"], "missing call theorem")
            results["scoped_vm_entry_theorems"] += 1
    metrics = (*REQUIRED, "all_three_classes", "entries_in_those_classes", "scoped_vm_entry_theorems")
    return {"classes": COUNTS[0], "entries": COUNTS[1], **{k: results[k] for k in metrics},
            "source_classes": 0, "deployed_classes": 0, "named_properties": 0}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("oracle", type=Path)
    for arg in ("hc", "hs", "checker"):
        parser.add_argument(arg, type=Path, nargs="?")
    parser.add_argument("--class-check", type=Path)
    parser.add_argument("--require-complete", action="store_true")
    parser.add_argument("--inventory-only", action="store_true", help="check dispatch only, without certifying")
    parser.add_argument("--write", action="store_true", help="refresh the dispatch inventory")
    parser.add_argument("--report", type=Path, help="write live results separately from the inventory")
    args = parser.parse_args()
    if args.inventory_only:
        require(not (args.require_complete or args.class_check or args.report), "inventory has no proof strength")
    else:
        require(args.hc and args.hs and args.checker, "required claim gate needs hc, hc-hs and hc-check")
    for k, v in vars(args).items():
        if isinstance(v, Path) and k != "report":
            setattr(args, k, v.resolve(strict=True))
    record, observed = measure(args)
    if args.write:
        RECORD.write_text(json.dumps(record, indent=1, sort_keys=True) + "\n")
    else:
        same(decode(RECORD.read_bytes()), record, "contract inventory changed, review with --write")
    print("17 metered classes, 116 ABI/Sierra/CASM dispatch bindings")
    if args.inventory_only:
        return
    totals = coverage(record, observed)
    if args.report:
        report = {"inventory_sha256": sha256_file(RECORD), "checks": observed}
        if args.class_check:
            report["coverage"] = totals
        args.report.write_text(json.dumps(report, indent=1, sort_keys=True) + "\n")
    print("Classes with accepted checks", {k: totals[k] for k in REQUIRED})
    if args.class_check:
        print(f"Scoped VM entry theorems {totals['scoped_vm_entry_theorems']}/{COUNTS[1]}. "
              f"All three checks {totals['all_three_classes']}/{COUNTS[0]} classes "
              f"({totals['entries_in_those_classes']}/{COUNTS[1]} entries in those classes).")
    if args.require_complete:
        gaps = {k: COUNTS[0]-totals[k] for k in REQUIRED if totals[k] != COUNTS[0]}
        require(not gaps, f"still missing proofs on these classes {gaps}")


if __name__ == "__main__":
    main()
