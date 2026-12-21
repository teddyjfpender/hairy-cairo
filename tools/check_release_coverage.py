"""Fail closed on missing proofs, detached execution or unresolved VM differences.

Run through make production-preflight, which rebuilds both coverage reports
first. This is a necessary coverage condition only. Passing cannot mint a
source, class or deployment certificate.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_automatic_coverage as auto  # noqa: E402
import check_contracts  # noqa: E402
import check_math_coverage as math  # noqa: E402
import check_readiness as readiness  # noqa: E402


RETURNED_BLOCK = "host.returned_block"


def returned_settled(report, assumed):
    """Exported producers settled under the opt-in `host.returned_block`.

    A producer counts only when it has a validated contract row with exactly
    that id for both its `deferred` and its `external_boxed_guarantee`
    obligation (V1.Host.returned_discharged), and the id is assumed. With the
    default empty policy this set is empty."""
    if RETURNED_BLOCK not in assumed:
        return set()
    rows = {(i, scope) for i, scope, ids in report.get("contract_discharges", [])
            if ids == [RETURNED_BLOCK]}
    return {i for i, scope in rows
            if scope == "deferred" and (i, "external_boxed_guarantee") in rows}


def word_gaps(version, name, route, report, paired, assumed=frozenset()):
    """Raw producer coverage is insufficient to certify a canonical decomposition."""
    producers = [i for i, site in enumerate(report["rows"])
                 if site and site[1] == math.SETTLED["producer"]]
    if not producers:
        return []
    # Only the exact paired source proof checks the complete concrete
    # verifier chain in the execution that generated these words.
    if paired and name == "bounded_guarantees" and producers == [10]:
        return []
    settled = returned_settled(report, assumed)
    return [f"{version}/{name}/{route}: unresolved word settlement at statement {i}"
            for i in producers if i not in settled]


def discharged_scopes(report):
    """Obligations closed by an in-model, kernel-checked discharge.

    The operation report was validated by auto.inspect_operations, which
    checks each identifier, its scope, its theorem and the reported
    obligation. Kept separate from any gas composition."""
    return {(i, scope) for i, scope, _ in report.get("discharges", [])}


def contract_scopes(report, assumed):
    """Obligations closed by a contract row whose every id is assumed.

    Validated by auto.inspect_contracts. Rows count only under an explicit
    opt-in policy; with the default empty policy this set is empty."""
    return {(i, scope) for i, scope, ids in report.get("contract_discharges", [])
            if ids and set(ids) <= assumed}


def premise_gaps(version, name, route, report, paired, assumed=frozenset()):
    """Only an exact paired source policy can account for its indexed premises."""
    covered = auto.SOURCE_OBLIGATIONS.get(name) if paired else None
    by_scope = {}
    if covered is None or json.dumps(covered) != json.dumps(report["obligations"]):
        for index, scope in report["obligations"]:
            by_scope.setdefault(scope, []).append(index)
    # All or nothing: a line closes only when every listed statement of
    # that scope is discharged. A partial discharge keeps the whole line.
    closed = discharged_scopes(report) | contract_scopes(report, assumed)
    by_scope = {scope: indices for scope, indices in by_scope.items()
                if not all((i, scope) in closed for i in indices)}
    # A descriptor equation alone cannot establish that the physical write
    # is fresh, nonwrapping, exclusive or in the same composed execution.
    for i, site in enumerate(report["rows"]):
        if site is not None and site[1] in ("array_new", "array_append"):
            by_scope.setdefault("array ownership", []).append(i)
    return [f"{version}/{name}/{route}: unproved {scope} at statements {','.join(map(str, indices))}"
            for scope, indices in by_scope.items()]


def operation_gaps(version, base, row, raw, rules, paired, assumed=frozenset()):
    """Require the same builder and declaration at each reference and native statement.

    Returns the open lines with the trust policy off and with `assumed` on,
    in the same order. Only premise lines can differ between the views."""
    off, on = policy_operation_gaps(version, base, row, raw, rules, paired, [frozenset(), assumed])
    return off, on


def policy_operation_gaps(version, base, row, raw, rules, paired, policies):
    """operation_gaps for each contract set in `policies`, one list per set."""
    name = row["case"]
    reports = row.get("operations")
    routes = ["reference", "native"]
    auto.ensure(isinstance(reports, dict) and set(reports) == set(routes), "missing operation report")
    views = [[] for _ in policies]
    for route in routes:
        if route == "native":
            auto.ensure(isinstance(row.get("native_sierra"), str), "missing native Sierra")
            raw = row["native_sierra"].encode("utf-8")
        backend = row["source_receipts"][route]["backend"] if paired else None
        _, missing = auto.inspect_operations(version, raw, reports[route], rules, backend)
        if route == "reference":
            auto.ensure(reports[route]["backend"]["casm_sha256"] == auto.digest(base / name / "program.casm.json"),
                        "operation report for wrong reference CASM")
        for lines, assumed in zip(views, policies):
            lines.extend(word_gaps(version, name, route, reports[route], paired, assumed))
            lines.extend(premise_gaps(version, name, route, reports[route], paired, assumed))
        if paired:
            receipt = row["source_receipts"][route]
            pairs = auto.check_calls(name, json.loads(raw), receipt)
            marked = [i for i, site in enumerate(reports[route]["rows"]) if site and site[1] == "function_call"]
            auto.ensure(marked == [i for i, _ in pairs] and missing["function_call"] == len(marked),
                        "direct and local coverage must be disjoint")
            del missing["function_call"]
        if missing:
            line = (f"{version}/{name}/{route}: {sum(missing.values())} uncovered invocations "
                    f"across {len(missing)} operation IDs")
            for lines in views:
                lines.append(line)
    return views


def gaps(coverage, catalog, evidence, checker, rules, assumed=frozenset()):
    """The open lines with the trust policy off and with `assumed` on."""
    off, on = policy_gaps(coverage, catalog, evidence, checker, rules, [frozenset(), assumed])
    return off, on


def versioned(policy, version):
    """The contract set a policy counts for one Cairo version."""
    return policy.get(version, frozenset()) if isinstance(policy, dict) else policy


def qualified_policy(policy, qualification):
    """The qualified view, per version. The runtime report ran one version, so
    it is no evidence for another: there only the other routes can qualify."""
    qualified = auto.trust_policy_v2.qualified
    ran = qualification.get("version") if qualification else None
    return {version: qualified(policy, qualification if version == ran else None) for version in auto.MANIFESTS}


def policy_gaps(coverage, catalog, evidence, checker, rules, policies):
    """gaps() for each policy in `policies`, one list per policy, in order. A
    policy is a contract set, or a table of them by version.

    The evidence is validated once; only premise lines can differ."""
    auto.ensure(coverage["format"] == "hc-automatic-coverage/v2" and coverage["mode"] == "metered"
                and coverage["production"] is False and coverage["checker_sha256"] == auto.digest(checker)
                and set(coverage["profiles"]) == set(auto.MANIFESTS), "missing or stale checker or profile")
    views = [[] for _ in policies]  # one list per policy, in the same order

    def both(line):
        for lines in views:
            lines.append(line)
    for version, profile in coverage["profiles"].items():
        base = auto.LEGACY if version == "2.19.6" else auto.CURRENT
        current = [versioned(policy, version) for policy in policies]
        cases = auto.pinned(version, base)
        auto.ensure(profile["manifest_sha256"] == auto.MANIFESTS[version][0], "profile identity")
        rows = profile["cases"]
        auto.check_floor(version, cases, rows)
        auto.check_operation_scope(version, rows, paired=True)
        auto.cursors.verify(version, rows, base, paired=True)
        auto.check_scope_sites(version, rows)
        auto.check_discharge_sites(version, rows)
        auto.check_contract_sites(version, rows)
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
                both(f"{version}/{name}: incomplete typing")
            for route, result in row["semantics"].items():
                if "refusal" in result:
                    both(f"{version}/{name}/{route}: unproved whole-program semantic typing")
            paired = False
            try:
                auto.verify_source_evidence(version, base, row, paired=True)
                paired = True
            except ValueError as exc:
                both(f"{version}/{name}: missing paired source proof ({exc})")
            try:
                found = policy_operation_gaps(version, base, row, raw, rules, paired, current)
                for lines, more in zip(views, found):
                    lines.extend(more)
            except (KeyError, TypeError, ValueError) as exc:
                both(f"{version}/{name}: invalid operation coverage ({exc})")
    ids = math.names("catalog", catalog["ids"])
    proved = math.names("constructive witnesses", evidence["disjoint_groups"]["bridge_and_local_witness"])
    auto.ensure(catalog["upstream"] == evidence["upstream"] == math.VERSION and
                len(ids) == 288 and proved <= ids, "wrong mathematical inventory")
    bridges = [f"{name}: missing bridge" for name in sorted(ids - proved)]
    return [lines + bridges for lines in views]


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


def assumed_contracts(assume, assume_all):
    """The opt-in policy: explicitly named declared production ids only. Default off.

    A test-only host (production false, e.g. host.cheatcode) never counts
    here; it appears only in the informational test-host view."""
    policy = auto.trust_policy_v2.load(auto.TRUST_POLICY)
    declared = set(auto.trust_policy())
    production = auto.trust_policy_v2.production_ids(policy)
    if assume_all:
        return frozenset(production)
    named = {ident for group in assume for ident in group.split(",") if ident}
    unknown = sorted(named - declared)
    if unknown:
        raise SystemExit(f"unknown trusted contract {', '.join(unknown)}; declared: {', '.join(sorted(declared))}")
    test_only = sorted(named - production)
    if test_only:
        raise SystemExit(f"test-only contract {', '.join(test_only)} never counts for a production release; "
                         "see the test-host view")
    return frozenset(named)


VIEW_TITLES = {"off": "no contracts", "qualified": "qualified only (checked on tested runs, not proved for all)",
               "production": "all contracts (production)", "test-host": "test host (informational)"}
# Recognised line shapes, in match order. Unrecognised lines count as "other".
_SCOPE_PATTERNS = [
    (re.compile(r": unproved (.+) at statements "), None),
    (re.compile(r": \d+ uncovered invocations "), "uncovered invocations"),
    (re.compile(r": unresolved word settlement "), "word settlement"),
    (re.compile(r": incomplete typing$"), "incomplete typing"),
    (re.compile(r": unproved whole-program semantic typing$"), "whole-program semantic typing"),
    (re.compile(r": missing paired source proof "), "missing paired source proof"),
    (re.compile(r": invalid operation coverage "), "invalid operation coverage"),
    (re.compile(r": missing bridge$"), "missing bridge"),
    (re.compile(r": missing complete native replay$"), "native replay"),
    (re.compile(r": native replay differs "), "native replay"),
    (re.compile(r": unresolved "), "replay issue"),
    (re.compile(r"^contract qualification: "), "contract qualification"),
]


def line_scope(line):
    for pattern, scope in _SCOPE_PATTERNS:
        found = pattern.search(line)
        if found:
            return scope or found.group(1)
    return "other"


def line_version(line):
    head = line.split("/", 1)[0]
    return head if re.fullmatch(r"\d+\.\d+\.\d+", head) else "unversioned"


def scope_table(named):
    """Per-version, per-scope counts of each view's open lines."""
    counts = {}
    for name, lines in named.items():
        for line in lines:
            key = (line_version(line), line_scope(line))
            counts.setdefault(key, dict.fromkeys(named, 0))[name] += 1
    out = ["version | scope | " + " | ".join(VIEW_TITLES.get(n, n) for n in named)]
    for (version, scope) in sorted(counts):
        out.append(f"{version} | {scope} | " + " | ".join(str(counts[(version, scope)][n]) for n in named))
    out.append("total | | " + " | ".join(str(len(named[n])) for n in named))
    return out


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("coverage", type=Path)
    parser.add_argument("checker", type=Path)
    parser.add_argument("--assume", action="append", default=[], metavar="ID[,ID]",
                        help="count rows that depend only on these declared production contracts")
    parser.add_argument("--assume-all", action="store_true",
                        help="count rows under every declared production contract")
    parser.add_argument("--view", choices=auto.trust_policy_v2.VIEWS,
                        help="decide the exit status by this view instead of --assume (default: off)")
    parser.add_argument("--qualification", type=Path, default=None,
                        help="blocking runtime contract report (default: contract-qualification.json "
                             "next to the coverage file, if present)")
    args = parser.parse_args()
    if args.view and (args.assume or args.assume_all):
        raise SystemExit("--view and --assume select the exit policy; give only one")
    assumed = assumed_contracts(args.assume, args.assume_all)
    policy = auto.trust_policy_v2.load(auto.TRUST_POLICY)
    catalog = json.loads(math.CATALOG.read_bytes())
    inventory = math.lean_inventory()
    evidence = math.report(catalog, inventory)
    math.check_snapshot(evidence, math.REPORT.read_text())
    rules = {name: group["rules"] for group in inventory["groups"] for name in group["witnesses"]}
    raw_coverage = args.coverage.read_bytes()
    coverage = json.loads(raw_coverage)
    qpath = args.qualification or args.coverage.parent / "contract-qualification.json"
    qualification, failures = auto.trust_policy_v2.load_qualification(
        qpath, sha256(raw_coverage).hexdigest())
    if qualification is None and qpath.is_file():
        print(f"Contract report {qpath} is for another coverage file and qualifies nothing", file=sys.stderr)
    if qualification is not None:
        for defect in (defects := check_contracts.review(qualification, coverage, policy)):
            print(f"Contract report qualifies nothing: {defect}", file=sys.stderr)
        qualification = None if defects else qualification
    views = auto.trust_policy_v2.views(policy, qualification)
    replays = replay_gaps(coverage, args.coverage.parent)
    # Always report every view. The selected policy decides the exit status.
    order = list(auto.trust_policy_v2.VIEWS)
    by_version = qualified_policy(policy, qualification)
    policies = [frozenset(), assumed] + [by_version if name == "qualified" else views[name] for name in order]
    found = policy_gaps(coverage, catalog, evidence, args.checker, rules, policies)
    # A failed runtime contract check blocks in every view.
    off, on, *rest = [lines + replays + failures for lines in found]
    named = dict(zip(order, rest))
    names = ",".join(sorted(assumed)) or "none"
    print(f"Trust policy off: {len(off)} open lines", file=sys.stderr)
    print(f"Trust policy on ({names}): {len(on)} open lines", file=sys.stderr)
    for name in order:
        ids = ",".join(sorted(views[name])) or "none"
        print(f"View {VIEW_TITLES[name]} ({ids}): {len(named[name])} open lines", file=sys.stderr)
    for version, ids in by_version.items():
        print(f"Qualified for {version}: {','.join(sorted(ids)) or 'none'}", file=sys.stderr)
    for row in scope_table(named):
        print(row, file=sys.stderr)
    if args.view:
        issues, chosen = named[args.view], views[args.view]
    else:
        issues, chosen = on, assumed
    if issues:
        raise SystemExit("Open coverage obligations\n" + "\n".join(issues))
    if args.view == "test-host":
        print("Coverage preflight passed under the test-host view only. It never qualifies a production release.")
    elif args.view == "qualified" and chosen:
        print(f"Coverage preflight passed under contracts checked on the tested runs only: {','.join(sorted(chosen))}. "
              "That is evidence for those runs, not a proof for all runs. "
              "Class-level preservation and release review remain separate.")
    elif chosen:
        print(f"Coverage preflight passed under trusted contracts: {','.join(sorted(chosen))}. "
              "Class-level preservation and release review remain separate.")
    else:
        print("Coverage preflight passed. Class-level preservation and release review remain separate.")


if __name__ == "__main__":
    try:
        main()
    except (KeyError, IndexError, TypeError, ValueError, OSError) as exc:
        raise SystemExit(f"Invalid coverage evidence ({exc})") from None
