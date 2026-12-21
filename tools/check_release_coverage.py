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


# Rows of the gas_metadata premise removed by a validated whole-program
# composition receipt, and the recorded reasons where the receipt is open.
COMPOSED = []
COMPOSITION_REFUSALS = []
# Owner policies for the named contracts a conditional receipt may rely on:
# STARKNET-SYSCALL-GAS-HOST (a syscall's response gas does not exceed its request
# gas) and SEGMENT-ARENA-VALIDATED (the segment arena's table is validated and each
# reached dictionary allocation and squash uses a row of it). Each is off by default,
# with its own flag. A receipt stays an open gas_metadata row unless every contract
# it names is accepted. Rows proved under contracts are reported separately, by the
# exact set of contracts, whether or not they are accepted.
ACCEPT_SYSCALL_HOST = False
ACCEPT_SEGMENT_ARENA = False
COMPOSED_HOST = []
HOST_PENDING = []
CONTRACT_FLAGS = {auto.GAS_HOST_ASSUMPTION: "--accept-syscall-host",
                  auto.GAS_ARENA_ASSUMPTION: "--accept-segment-arena"}


def contracts(receipt):
    """The contracts a conditional receipt names, or None when a group of fields is malformed."""
    named = []
    for keys, prefix, name, predicate in (
            (auto.GAS_HOST_KEYS, "host", auto.GAS_HOST_ASSUMPTION, auto.GAS_HOST_PREDICATE),
            (auto.GAS_ARENA_KEYS, "arena", auto.GAS_ARENA_ASSUMPTION, auto.GAS_ARENA_PREDICATE)):
        if not keys & set(receipt):
            continue
        if receipt.get(prefix + "_assumption") != name or receipt.get(prefix + "_predicate") != predicate:
            return None
        named.append(name)
    return named or None


def accepted():
    """The contracts the owner has opted into for this run."""
    return {name for name, on in ((auto.GAS_HOST_ASSUMPTION, ACCEPT_SYSCALL_HOST),
                                  (auto.GAS_ARENA_ASSUMPTION, ACCEPT_SEGMENT_ARENA)) if on}


def composed_gas(version, name, route, report, indices):
    """All-or-nothing: the receipt must discharge exactly these gas_metadata sites.

    inspect_operations has already validated the receipt (theorem, digests,
    site list equal to the report's own gas_metadata obligations). Returns
    "plain" for a receipt without assumptions, the names of its contracts for a
    conditional one when the owner has opted into all of them, and None otherwise.
    """
    receipt = report.get("gas_composition")
    if not isinstance(receipt, dict):
        return None
    status = receipt.get("status")
    if status == auto.GAS_CONDITIONAL_STATUS:
        named = contracts(receipt)
        if named is None or not exact_gas(receipt, indices):
            return None
        if set(named) - accepted():
            HOST_PENDING.append((" + ".join(named), f"{version}/{name}/{route}"))
            return None
        return " + ".join(named)
    if status != "discharged":
        COMPOSITION_REFUSALS.append(f"{version}/{name}/{route}: {receipt.get('reason')}")
        return None
    return "plain" if exact_gas(receipt, indices) else None


def exact_gas(receipt, indices):
    """The receipt cites the theorem, the checked tariff and exactly these sites."""
    return (receipt.get("theorem") == auto.GAS_COMPOSITION_THEOREM
            and receipt.get("lf_cost") == "ok"
            and receipt.get("lf_cost_theorem") == auto.GAS_TARIFF_THEOREM
            and receipt.get("precondition") == auto.GAS_PRECONDITION
            and [site[0] for site in receipt.get("sites", [])] == indices
            and all(site[1] == "gas_metadata" for site in receipt["sites"]))


def premise_gaps(version, name, route, report, paired):
    """Only an exact paired source policy can account for its indexed premises.

    The one other discharge is the gas_metadata scope of a program whose
    validated composition receipt (HairyCairoChecker.Gas.Compose.Composed.discharges,
    with the machine cost checked by HairyCairoChecker.Gas.Tariff.Tariffed.total)
    covers every one of its gas_metadata sites.
    """
    covered = auto.SOURCE_OBLIGATIONS.get(name) if paired else None
    by_scope = {}
    if covered is None or json.dumps(covered) != json.dumps(report["obligations"]):
        for index, scope in report["obligations"]:
            by_scope.setdefault(scope, []).append(index)
    if "gas_metadata" in by_scope:
        kind = composed_gas(version, name, route, report, by_scope["gas_metadata"])
        if kind is not None:
            row = f"{version}/{name}/{route}"
            COMPOSED.append(row) if kind == "plain" else COMPOSED_HOST.append((kind, row))
            del by_scope["gas_metadata"]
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
    routes = ["reference", "native"]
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
    auto.ensure(coverage["format"] == "hc-automatic-coverage/v2" and coverage["mode"] == "metered"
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
        auto.cursors.verify(version, rows, base, paired=True)
        auto.check_scope_sites(version, rows)
        verified = auto.semantic.verify(version, rows, auto.TYPED_FLOOR, auto.OUTCOME_FLOOR, True)
        auto.ensure(auto.semantic.encoded(profile["summary"]["semantics"]) == auto.semantic.encoded(verified),
                    f"{version}: semantic summary differs from checked routes")
        executions = auto.entry_coverage.review(version, rows, True, auto.SOURCE_PROOFS)
        auto.ensure(auto.semantic.encoded(profile["summary"]["entry_runs"]) == auto.semantic.encoded(executions),
                    f"{version}: execution summary differs from checked routes")
        funded = auto.funded_coverage.review(version, base, rows, True)
        auto.check_funded_policy()
        charged = auto.charged_runs.review(version, rows, True)
        network = auto.charged_network.review(version, rows, True)
        for key, checked in [("funded", funded), ("charged_executions", charged), ("network_executions", network)]:
            auto.ensure(auto.semantic.encoded(profile["summary"].get(key)) == auto.semantic.encoded(checked),
                        f"{version}: {key} summary differs from checked routes")
        for row in rows:
            name = row["case"]
            raw = (base / name / "program.sierra.json").read_bytes()
            program = json.loads(raw)
            auto.ensure((row["functions"], row["statements"]) ==
                        (len(program["funcs"]), len(program["statements"])), f"{name} scope differs")
            if row["status"] != "typed" or row["signature_refusals"] != []:
                issues.append(f"{version}/{name}: incomplete typing")
            for route, result in row["semantics"].items():
                if "refusal" in result:
                    issues.append(f"{version}/{name}/{route}: unproved whole-program semantic typing")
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
    """Bind every native route to the current replay and require strict measured compatibility.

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
        replay = live["programs"]["corpus/" + name]["metered"]
        if replay["status"] != "pass" or replay["scope"] != "complete":
            issues.append(f"{version}/{name}: missing complete native replay")
            continue
        if name in auto.SOURCE_PROOFS:
            source = row["source_receipts"]["native"]
            source_digest = source["source_sha256"]
            native = source["backend"]
            reference = row["source_receipts"]["reference"]["backend"]
            placement = row["native_lir"]
            auto.ensure(source["lir_sha256"] == placement["lir_sha256"]
                        and source["lir_certificate_sha256"] == placement["certificate_sha256"],
                        f"{version}/{name}: detached source placement")
        else:
            source_digest = auto.digest(auto.CURRENT / name / "program.cairo")
            native = row["operations"]["native"]["backend"]
            reference = row["operations"]["reference"]["backend"]
            placement = row["native_lir"]
        if (replay["source_sha256"] != source_digest
                or replay["reference_sha256"] != reference["sierra_sha256"]
                or replay["native_sha256"] != native["sierra_sha256"]
                or replay["certificate_sha256"] != native["certificate_sha256"]
                or auto.semantic.encoded(replay["evidence"]["lir"]["receipt"]) != auto.semantic.encoded(placement)
                or auto.semantic.encoded(replay["evidence"]["lowering"]) != auto.semantic.encoded(native)):
            issues.append(f"{version}/{name}: native replay differs from metered evidence")
    return issues


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("coverage", type=Path)
    parser.add_argument("checker", type=Path)
    parser.add_argument("--accept-syscall-host", action="store_true",
                        help="owner opt-in: count gas_metadata rows proved under the named host contract "
                             "STARKNET-SYSCALL-GAS-HOST (docs/spec/02-trust-base.md); off by default")
    parser.add_argument("--accept-segment-arena", action="store_true",
                        help="owner opt-in: count gas_metadata rows proved under the named contract "
                             "SEGMENT-ARENA-VALIDATED (docs/spec/02-trust-base.md); off by default. A row that "
                             "also needs the syscall host contract needs both options")
    args = parser.parse_args()
    global ACCEPT_SYSCALL_HOST, ACCEPT_SEGMENT_ARENA
    ACCEPT_SYSCALL_HOST = args.accept_syscall_host
    ACCEPT_SEGMENT_ARENA = args.accept_segment_arena
    catalog = json.loads(math.CATALOG.read_bytes())
    inventory = math.lean_inventory()
    evidence = math.report(catalog, inventory)
    math.check_snapshot(evidence, math.REPORT.read_text())
    rules = {name: group["rules"] for group in inventory["groups"] for name in group["witnesses"]}
    coverage = json.loads(args.coverage.read_bytes())
    issues = gaps(coverage, catalog, evidence, args.checker, rules)
    issues.extend(replay_gaps(coverage, args.coverage.parent))
    print(f"gas metadata discharged by composition: {len(COMPOSED)} rows")
    for kind in sorted({k for k, _ in COMPOSED_HOST + HOST_PENDING}):
        flags = " ".join(CONTRACT_FLAGS[name] for name in kind.split(" + "))
        counted = sum(k == kind for k, _ in COMPOSED_HOST)
        waiting = sum(k == kind for k, _ in HOST_PENDING)
        print(f"gas metadata proved under {kind}: {counted + waiting} rows, "
              + (f"{counted} counted ({flags})" if counted
                 else f"not counted ({waiting} remain open; opt in with {flags})"))
    for kind, row in COMPOSED_HOST:
        print(f"gas composition accepted under {kind}: {row}")
    for kind, row in HOST_PENDING:
        print(f"gas composition awaiting {kind} opt-in: {row}")
    for refusal in COMPOSITION_REFUSALS:
        print(f"gas composition open: {refusal}")
    if issues:
        raise SystemExit("Open coverage obligations\n" + "\n".join(issues))
    print("Coverage preflight passed. Class-level preservation and release review remain separate.")


if __name__ == "__main__":
    try:
        main()
    except (KeyError, IndexError, TypeError, ValueError, OSError) as exc:
        raise SystemExit(f"Invalid coverage evidence ({exc})") from None
