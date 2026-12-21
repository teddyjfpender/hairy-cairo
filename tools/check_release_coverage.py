"""Fail closed on missing proofs, detached execution or unresolved VM differences.

Run through make production-preflight, which rebuilds the coverage report
first. Cairo 2.22.0 is the only release profile: the report must be labelled as
the 2.22.0 release report and contain exactly that profile. The legacy 2.19.6
profile is outside the release gate, and a report that includes it is refused.
This is a necessary coverage condition only. Passing cannot mint a source,
class or deployment certificate.
"""
import argparse
from collections import namedtuple
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_automatic_coverage as auto  # noqa: E402
import check_math_coverage as math  # noqa: E402
import check_readiness as readiness  # noqa: E402

ROUTES = ["reference", "native"]
# The generic ID whose uncovered sites an exact paired source proof accounts for.
PAIRED_CALL = "function_call"

# One printed diagnostic together with what it stands for. text is exactly the
# line the gate prints. blockers pairs each obligation that must be proved with
# the invocations it leaves uncovered (zero unless it is an operation ID).
# route is None for a per-program gap; version and name are None for a global one.
Gap = namedtuple("Gap", "kind version name route blockers text")


def word_gap_items(version, name, route, report, paired):
    """Raw producer coverage is insufficient to certify a canonical decomposition."""
    producers = [i for i, site in enumerate(report["rows"])
                 if site and site[1] == math.SETTLED["producer"]]
    if not producers:
        return []
    # Only the exact paired source proof checks the complete concrete
    # verifier chain in the execution that generated these words.
    if paired and name == "bounded_guarantees" and producers == [10]:
        return []
    return [Gap("word", version, name, route, (("word settlement", 0),),
                f"{version}/{name}/{route}: unresolved word settlement at statement {i}")
            for i in producers]


def word_gaps(version, name, route, report, paired):
    return [gap.text for gap in word_gap_items(version, name, route, report, paired)]


# Rows of the gas_metadata premise removed by a validated whole-program
# composition receipt, and the recorded reasons where the receipt is open.
COMPOSED = []
COMPOSITION_REFUSALS = []
# Owner policy for the named host contract STARKNET-SYSCALL-GAS-HOST (a syscall's
# response gas does not exceed its request gas). Off by default: a receipt proved
# under it stays an open gas_metadata row unless --accept-syscall-host is given.
# Rows proved under it are reported separately, whether or not they are accepted.
ACCEPT_SYSCALL_HOST = False
COMPOSED_HOST = []
HOST_PENDING = []


def composed_gas(version, name, route, report, indices):
    """All-or-nothing: the receipt must discharge exactly these gas_metadata sites.

    inspect_operations has already validated the receipt (theorem, digests,
    site list equal to the report's own gas_metadata obligations). Returns
    "plain" for a receipt without assumptions, "host" for one proved under
    STARKNET-SYSCALL-GAS-HOST when the owner has opted in, and None otherwise.
    """
    receipt = report.get("gas_composition")
    if not isinstance(receipt, dict):
        return None
    status = receipt.get("status")
    if status == auto.GAS_CONDITIONAL_STATUS:
        if not (receipt.get("host_assumption") == auto.GAS_HOST_ASSUMPTION
                and receipt.get("host_predicate") == auto.GAS_HOST_PREDICATE and exact_gas(receipt, indices)):
            return None
        if not ACCEPT_SYSCALL_HOST:
            HOST_PENDING.append(f"{version}/{name}/{route}: syscalls at statements "
                                f"{','.join(map(str, receipt.get('host_sites', [])))}")
            return None
        return "host"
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


def premise_gap_items(version, name, route, report, paired):
    """Only an exact paired source policy can account for its indexed premises.

    The one other discharge is the gas_metadata scope of a program whose
    validated composition receipt (HairyCairoChecker.Gas.Compose.Composed.discharges,
    with the machine cost checked by HairyCairoChecker.Gas.Tariff.Tariffed.within)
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
            (COMPOSED if kind == "plain" else COMPOSED_HOST).append(f"{version}/{name}/{route}")
            del by_scope["gas_metadata"]
    # A descriptor equation alone cannot establish that the physical write
    # is fresh, nonwrapping, exclusive or in the same composed execution.
    for i, site in enumerate(report["rows"]):
        if site is not None and site[1] in ("array_new", "array_append"):
            by_scope.setdefault("array ownership", []).append(i)
    return [Gap("premise", version, name, route, (("scope:" + scope, 0),),
                f"{version}/{name}/{route}: unproved {scope} at statements {','.join(map(str, indices))}")
            for scope, indices in by_scope.items()]


def premise_gaps(version, name, route, report, paired):
    return [gap.text for gap in premise_gap_items(version, name, route, report, paired)]


def operation_gap_items(version, base, row, raw, rules, paired, tally=None):
    """Require the same builder and declaration at each reference and native statement.

    tally, when given, receives (route, invocation sites, uncovered invocations).
    """
    name = row["case"]
    reports = row.get("operations")
    routes = ROUTES
    auto.ensure(isinstance(reports, dict) and set(reports) == set(routes), "missing operation report")
    issues = []
    for route in routes:
        if route == "native":
            auto.ensure(isinstance(row.get("native_sierra"), str), "missing native Sierra")
            raw = row["native_sierra"].encode("utf-8")
        backend = row["source_receipts"][route]["backend"] if paired else None
        counts, missing = auto.inspect_operations(version, raw, reports[route], rules, backend)
        sites = sum(counts.values()) + sum(missing.values())
        if route == "reference":
            auto.ensure(reports[route]["backend"]["casm_sha256"] == auto.digest(base / name / "program.casm.json"),
                        "operation report for wrong reference CASM")
        issues.extend(word_gap_items(version, name, route, reports[route], paired))
        issues.extend(premise_gap_items(version, name, route, reports[route], paired))
        if paired:
            receipt = row["source_receipts"][route]
            pairs = auto.check_calls(name, json.loads(raw), receipt)
            marked = [i for i, site in enumerate(reports[route]["rows"]) if site and site[1] == PAIRED_CALL]
            auto.ensure(marked == [i for i, _ in pairs] and missing[PAIRED_CALL] == len(marked),
                        "direct and local coverage must be disjoint")
            del missing[PAIRED_CALL]
        if tally is not None:
            tally.append((route, sites, sum(missing.values())))
        if missing:
            issues.append(Gap("operations", version, name, route, tuple(sorted(missing.items())),
                              f"{version}/{name}/{route}: {sum(missing.values())} uncovered invocations "
                              f"across {len(missing)} operation IDs"))
    return issues


def operation_gaps(version, base, row, raw, rules, paired):
    return [gap.text for gap in operation_gap_items(version, base, row, raw, rules, paired)]


def paired_relief(version, name, route, report):
    """Blockers of one unpaired route that an exact paired source proof would also clear.

    These are the couplings above: the direct calls leave the uncovered set,
    an exact SOURCE_OBLIGATIONS match discharges the indexed premise scopes and
    the bounded_guarantees producer is settled. A program without a registered
    obligation policy keeps its premise scopes, as this code would.
    """
    before = {b for gap in (word_gap_items(version, name, route, report, False) +
                            premise_gap_items(version, name, route, report, False)) for b, _ in gap.blockers}
    after = {b for gap in (word_gap_items(version, name, route, report, True) +
                           premise_gap_items(version, name, route, report, True)) for b, _ in gap.blockers}
    return (before - after) | {PAIRED_CALL}


def typing_gap_items(version, row):
    if row["status"] != "typed" or row["signature_refusals"] != []:
        return [Gap("typing", version, row["case"], None, (("typing", 0),),
                    f"{version}/{row['case']}: incomplete typing")]
    return []


def paired_gap_items(version, base, row):
    """Return the gap, if any, and whether the exact paired source proof holds."""
    try:
        auto.verify_source_evidence(version, base, row, paired=True)
    except ValueError as exc:
        return [Gap("paired", version, row["case"], None, (("paired source proof", 0),),
                    f"{version}/{row['case']}: missing paired source proof ({exc})")], False
    return [], True


def row_gap_items(version, base, row, rules, tally=None):
    """Every gap of one program row, in printed order.

    tally, when given, receives (version, name, route, sites, uncovered) for each
    route whose operation report was valid.
    """
    name = row["case"]
    raw = (base / name / "program.sierra.json").read_bytes()
    program = json.loads(raw)
    auto.ensure((row["functions"], row["statements"]) ==
                (len(program["funcs"]), len(program["statements"])), f"{name} scope differs")
    issues = typing_gap_items(version, row)
    for route, result in row["semantics"].items():
        if "refusal" in result:
            issues.append(Gap("semantic", version, name, route, (("semantic typing", 0),),
                              f"{version}/{name}/{route}: unproved whole-program semantic typing"))
    missing, paired = paired_gap_items(version, base, row)
    issues.extend(missing)
    routes = []
    try:
        issues.extend(operation_gap_items(version, base, row, raw, rules, paired, routes))
    except (KeyError, TypeError, ValueError) as exc:
        issues.append(Gap("invalid", version, name, None, (("operation report", 0),),
                          f"{version}/{name}: invalid operation coverage ({exc})"))
    else:
        if tally is not None:
            tally.extend((version, name, *route) for route in routes)
    return issues


def bridge_gap_items(catalog, evidence):
    ids = math.names("catalog", catalog["ids"])
    proved = math.names("constructive witnesses", evidence["disjoint_groups"]["bridge_and_local_witness"])
    auto.ensure(catalog["upstream"] == evidence["upstream"] == math.VERSION and
                len(ids) == 288 and proved <= ids, "wrong mathematical inventory")
    return [Gap("bridge", None, None, None, (("bridge:" + name, 0),), f"{name}: missing bridge")
            for name in sorted(ids - proved)]


def release_profiles(coverage):
    """Exactly the 2.22.0 profile, under its own label. Never fewer, never the legacy one."""
    profiles = coverage["profiles"]
    auto.ensure(coverage.get("release") == auto.RELEASE,
                f"not a release coverage report: release must be {auto.RELEASE}, "
                f"got {coverage.get('release')!r}")
    auto.ensure(isinstance(profiles, dict) and list(profiles) == [auto.RELEASE],
                f"release coverage report must contain exactly the {auto.RELEASE} profile, "
                f"got {sorted(profiles) if isinstance(profiles, dict) else profiles!r}")
    auto.ensure(profiles[auto.RELEASE]["manifest_sha256"] == auto.MANIFESTS[auto.RELEASE][0],
                f"{auto.RELEASE}: mislabelled profile identity")
    return profiles


def gap_items(coverage, catalog, evidence, rules, review=None, tally=None):
    """All per-row and bridge gaps in printed order. review(version, base, profile)
    runs the aggregate checks before each profile's rows."""
    issues = []
    for version, profile in release_profiles(coverage).items():
        base = auto.CURRENT
        if review is not None:
            review(version, base, profile)
        for row in profile["cases"]:
            issues.extend(row_gap_items(version, base, row, rules, tally))
    issues.extend(bridge_gap_items(catalog, evidence))
    return issues


def check_header(coverage, checker):
    auto.ensure(coverage["format"] == "hc-automatic-coverage/v2" and coverage["mode"] == "metered"
                and coverage["production"] is False and coverage["checker_sha256"] == auto.digest(checker),
                "missing or stale checker or profile")


def review_profile(version, base, profile):
    """Aggregate checks that abort rather than report a gap."""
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


def gaps(coverage, catalog, evidence, checker, rules):
    check_header(coverage, checker)
    return [gap.text for gap in gap_items(coverage, catalog, evidence, rules, review_profile)]


def replay_gap_items(coverage, work):
    """Bind every native route to the current replay and require strict measured compatibility.

    Always reconcile the artifacts again. The saved readiness summary is not evidence.
    The release profile has actual paired VM budget probes.
    """
    live = readiness.reconcile(work)
    version = readiness.UPSTREAM_VERSION
    auto.ensure(version == auto.RELEASE, "readiness and release profiles differ")
    auto.ensure(live["cairo"] == version, "unexpected replay profile")
    issues = []
    for criterion in ("complete", "gas"):
        for key in readiness.POLICIES[criterion]:
            for name in live["issues"][key]:
                issues.append(Gap("replay", version, name, None, (("replay:" + key, 0),),
                                  f"{version}/{name}: unresolved {key}"))
    for row in release_profiles(coverage)[version]["cases"]:
        name = row["case"]
        replay = live["programs"]["corpus/" + name]["metered"]
        if replay["status"] != "pass" or replay["scope"] != "complete":
            issues.append(Gap("replay", version, name, None, (("replay:complete native replay", 0),),
                              f"{version}/{name}: missing complete native replay"))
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
            issues.append(Gap("replay", version, name, None, (("replay:matching native replay", 0),),
                              f"{version}/{name}: native replay differs from metered evidence"))
    return issues


def replay_gaps(coverage, work):
    return [gap.text for gap in replay_gap_items(coverage, work)]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("coverage", type=Path)
    parser.add_argument("checker", type=Path)
    parser.add_argument("--accept-syscall-host", action="store_true",
                        help="owner opt-in: count gas_metadata rows proved under the named host contract "
                             "STARKNET-SYSCALL-GAS-HOST (docs/spec/02-trust-base.md); off by default")
    args = parser.parse_args()
    global ACCEPT_SYSCALL_HOST
    ACCEPT_SYSCALL_HOST = args.accept_syscall_host
    catalog = json.loads(math.CATALOG.read_bytes())
    inventory = math.lean_inventory()
    evidence = math.report(catalog, inventory)
    math.check_snapshot(evidence, math.REPORT.read_text())
    rules = {name: group["rules"] for group in inventory["groups"] for name in group["witnesses"]}
    coverage = json.loads(args.coverage.read_bytes())
    issues = gaps(coverage, catalog, evidence, args.checker, rules)
    issues.extend(replay_gaps(coverage, args.coverage.parent))
    print(f"gas metadata discharged by composition: {len(COMPOSED)} rows")
    print(f"gas metadata proved under {auto.GAS_HOST_ASSUMPTION}: "
          f"{len(COMPOSED_HOST) + len(HOST_PENDING)} rows, "
          + (f"{len(COMPOSED_HOST)} counted (--accept-syscall-host)" if ACCEPT_SYSCALL_HOST
             else f"not counted ({len(HOST_PENDING)} remain open; opt in with --accept-syscall-host)"))
    for row in COMPOSED_HOST:
        print(f"gas composition accepted under {auto.GAS_HOST_ASSUMPTION}: {row}")
    for row in HOST_PENDING:
        print(f"gas composition awaiting {auto.GAS_HOST_ASSUMPTION} opt-in: {row}")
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
