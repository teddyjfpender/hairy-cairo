"""Fail closed on missing proofs, detached execution or unresolved VM differences.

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
import check_readiness as readiness  # noqa: E402


def word_gaps(version, name, route, report, paired):
    """Raw producer coverage is insufficient to certify a canonical decomposition."""
    producers = [i for i, site in enumerate(report["rows"])
                 if site and site[1] == math.SETTLED["producer"]]
    if not producers:
        return []
    # Only the exact paired source proof checks the complete concrete
    # verifier chain in the execution that generated these words.
    if paired and name == "bounded_guarantees" and producers == [10]:
        return []
    return [f"{version}/{name}/{route}: unresolved word settlement at statement {i}"
            for i in producers]


def premise_gaps(version, name, route, report, paired):
    """Only an exact paired source policy can account for its indexed premises."""
    covered = auto.SOURCE_OBLIGATIONS.get(name) if paired else None
    by_scope = {}
    if covered is None or json.dumps(covered) != json.dumps(report["obligations"]):
        for index, scope in report["obligations"]:
            by_scope.setdefault(scope, []).append(index)
    # A descriptor equation alone cannot establish that the physical write
    # is fresh, nonwrapping, exclusive or in the same composed execution.
    for i, site in enumerate(report["rows"]):
        if site is not None and site[1] in ("array_new", "array_append"):
            by_scope.setdefault("array ownership", []).append(i)
    return [f"{version}/{name}/{route}: unproved {scope} at statements {','.join(map(str, indices))}"
            for scope, indices in by_scope.items()]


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
        issues.extend(word_gaps(version, name, route, reports[route], paired))
        issues.extend(premise_gaps(version, name, route, reports[route], paired))
        if paired:
            receipt = row["source_receipts"][route]
            pairs = auto.check_calls(name, json.loads(raw), receipt)
            marked = [i for i, site in enumerate(reports[route]["rows"]) if site and site[1] == "function_call"]
            auto.ensure(marked == [i for i, _ in pairs] and missing["function_call"] == len(marked),
                        "direct and local coverage must be disjoint")
            del missing["function_call"]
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
        auto.check_operation_scope(version, rows, paired=True)
        auto.check_scope_sites(version, rows)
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


def replay_gaps(coverage, work):
    """Bind source proofs to the current native run and require strict measured compatibility.

    Always reconcile the artifacts again. The saved readiness summary is not evidence.
    This profile has actual paired VM budget probes. The legacy profile still has
    its own static and paired source obligations in gaps().
    """
    live = readiness.reconcile(work)
    version = readiness.UPSTREAM_VERSION
    auto.ensure(live["cairo"] == version, "unexpected replay profile")
    issues = []
    for criterion in ("complete", "gas"):
        for key in readiness.POLICIES[criterion]:
            for name in live["issues"][key]:
                issues.append(f"{version}/{name}: unresolved {key}")
    for row in coverage["profiles"][version]["cases"]:
        name = row["case"]
        if name not in auto.SOURCE_PROOFS:
            continue  # gaps() already refuses every unregistered program.
        replay = live["programs"]["corpus/" + name]["metered"]
        if replay["status"] != "pass" or replay["scope"] != "complete":
            issues.append(f"{version}/{name}: missing complete native replay")
            continue
        source = row["source_receipts"]["native"]
        lir = replay["evidence"]["lir"]["receipt"]
        if (replay["source_sha256"] != source["source_sha256"]
                or replay["reference_sha256"] != row["source_receipts"]["reference"]["backend"]["sierra_sha256"]
                or replay["native_sha256"] != source["backend"]["sierra_sha256"]
                or replay["certificate_sha256"] != source["backend"]["certificate_sha256"]
                or lir["lir_sha256"] != source["lir_sha256"]
                or lir["certificate_sha256"] != source["lir_certificate_sha256"]
                or json.dumps(replay["evidence"]["lowering"], sort_keys=True)
                != json.dumps(source["backend"], sort_keys=True)):
            issues.append(f"{version}/{name}: native replay differs from source proof")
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
    coverage = json.loads(args.coverage.read_bytes())
    issues = gaps(coverage, catalog, evidence, args.checker, rules)
    issues.extend(replay_gaps(coverage, args.coverage.parent))
    if issues:
        raise SystemExit("Open coverage obligations\n" + "\n".join(issues))
    print("Coverage preflight passed. Class-level preservation and release review remain separate.")


if __name__ == "__main__":
    try:
        main()
    except (KeyError, IndexError, TypeError, ValueError, OSError) as exc:
        raise SystemExit(f"Invalid coverage evidence ({exc})") from None
