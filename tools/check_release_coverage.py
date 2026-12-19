"""Fail closed on any untyped program or unbridged operation.

Run through make production-preflight, which rebuilds both coverage reports
first. This is a necessary coverage condition only. Passing cannot mint a
source, class or deployment certificate.
"""
import argparse
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_automatic_coverage as auto  # noqa: E402
import check_math_coverage as math  # noqa: E402


def operation_gaps(version, base, row, raw, rules, paired):
    """Require the same builder and declaration at each reference and native statement."""
    name = row["case"]
    reports = row.get("operations")
    routes = ["reference", "native"] if name in auto.SOURCE_PROOFS else ["reference"]
    auto.ensure(isinstance(reports, dict) and set(reports) == set(routes), "missing operation report")
    issues = []
    for route in routes:
        if route == "native":
            auto.ensure(isinstance(row.get("native_sierra"), str), "missing native Sierra")
            raw = row["native_sierra"].encode("utf-8")
        backend = row["source_receipts"][route]["backend"] if paired else None
        _, missing = auto.inspect_operations(version, raw, reports[route], rules, backend)
        if route == "reference":
            auto.ensure(reports[route]["backend"]["casm_sha256"] == auto.digest(base / name / "program.casm.json"),
                        "operation report for wrong reference CASM")
        if missing:
            issues.append(f"{version}/{name}/{route}: {sum(missing.values())} uncovered invocations "
                          f"across {len(missing)} operation IDs")
    return issues


def gaps(coverage, catalog, evidence, checker, rules):
    auto.ensure(coverage["format"] == "hc-automatic-coverage/v1" and coverage["mode"] == "metered"
                and coverage["production"] is False and coverage["checker_sha256"] == auto.digest(checker)
                and set(coverage["profiles"]) == set(auto.MANIFESTS), "missing or stale checker or profile")
    issues = []
    for version, profile in coverage["profiles"].items():
        base = auto.LEGACY if version == "2.19.6" else auto.CURRENT
        cases = auto.pinned(version, base)
        auto.ensure(profile["manifest_sha256"] == auto.MANIFESTS[version][0], "profile identity")
        rows = profile["cases"]
        auto.check_floor(version, cases, rows)
        auto.check_operation_scope(version, rows)
        for row in rows:
            name = row["case"]
            raw = (base / name / "program.sierra.json").read_bytes()
            program = json.loads(raw)
            auto.ensure((row["functions"], row["statements"]) ==
                        (len(program["funcs"]), len(program["statements"])), f"{name} scope differs")
            if row["status"] != "typed" or row["signature_refusals"] != []:
                issues.append(f"{version}/{name}: incomplete typing")
            paired = False
            try:
                auto.verify_source_evidence(version, base, row, paired=True)
                paired = True
            except ValueError as exc:
                issues.append(f"{version}/{name}: missing paired source proof ({exc})")
            try:
                issues.extend(operation_gaps(version, base, row, raw, rules, paired))
            except (KeyError, TypeError, ValueError) as exc:
                issues.append(f"{version}/{name}: invalid operation coverage ({exc})")
    ids = math.names("catalog", catalog["ids"])
    proved = math.names("constructive witnesses", evidence["disjoint_groups"]["bridge_and_local_witness"])
    auto.ensure(catalog["upstream"] == evidence["upstream"] == math.VERSION and
                len(ids) == 288 and proved <= ids, "wrong mathematical inventory")
    issues.extend(f"{name}: missing bridge" for name in sorted(ids - proved))
    return issues


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("coverage", type=Path)
    parser.add_argument("checker", type=Path)
    args = parser.parse_args()
    catalog = json.loads(math.CATALOG.read_bytes())
    inventory = math.lean_inventory()
    evidence = math.report(catalog, inventory)
    math.check_snapshot(evidence, math.REPORT.read_text())
    rules = {name: group["rules"] for group in inventory["groups"] for name in group["witnesses"]}
    issues = gaps(json.loads(args.coverage.read_bytes()), catalog, evidence, args.checker, rules)
    if issues:
        raise SystemExit("Open coverage obligations\n" + "\n".join(issues))
    print("Coverage preflight passed. Class-level preservation and release review remain separate.")


if __name__ == "__main__":
    try:
        main()
    except (KeyError, TypeError, ValueError, OSError) as exc:
        raise SystemExit(f"Invalid coverage evidence ({exc})") from None
