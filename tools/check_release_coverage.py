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


def contract_holds(report, sites=None, makers=None):
    """The receipt's allocator contract is verified for this artifact.

    Requires a verified, pinned receipt (auto.inspect_ownership) whose contract
    is verified, and whose allocation sites and makers equal those recomputed
    from the CASM when it is available (`sites`, `makers`)."""
    receipt = report["ownership"]
    contract = receipt["contract"]
    _, theorem, premise = auto.trust_policy()[auto.ALLOCATOR]
    auto.ensure(theorem == contract["theorem"] and premise == contract["premise"],
                "ownership receipt contract differs from the trust policy")
    if not (receipt["verified"] and contract["verified"] and contract["sites"] is not None
            and contract["makers"] is not None):
        return False
    return ((sites is None or sorted(contract["sites"]) == sites)
            and (makers is None or sorted(contract["makers"]) == makers))


def arena_closed(report, assumed):
    """The dictionary statements closed under the opt-in arena condition only.

    A verified `arena` field means that Dictionaries.run_sound applies: every
    run from the listed entries has one ledger that explains every dictionary
    statement, if the caller checked the arena. Each statement closes in its
    own scope. The theorem's other outcome, an ill-typed execution, keeps its
    own line (whole-program semantic typing)."""
    if auto.ARENA not in assumed:
        return set()
    scopes, theorem, premise = auto.trust_policy()[auto.ARENA]
    arena = report["ownership"]["arena"]
    auto.ensure(theorem == arena["theorem"] and premise == arena["premise"]
                and scopes == set(auto.ARENA_SITES.values()),
                "ownership receipt arena differs from the trust policy")
    if not arena["verified"]:
        return set()
    return {(i, auto.ARENA_SITES[report["rows"][i][1]]) for i in arena["sites"]}


def contract_closed(report, assumed, sites=None, makers=None):
    """The (statement, scope) pairs closed under the opt-in policy only.

    `alloc.segments` closes the scopes it declares at every into_box,
    array_new and blake2s (Memory.writes_sound). Array ownership needs
    `alloc.provenance` as well, and a verified append check: Memory.memory_sound
    then covers every array_append and array_new of one run. With `alloc.entry`
    as well, a verified calls check does the same for arrays that cross calls
    (Memory.calls_sound). Both checks refuse blake2s programs. `alloc.provenance`
    and `alloc.entry` close nothing without the ids they require.
    `arena.validated` is independent of both (arena_closed). With the default
    empty policy this set is empty."""
    arena = arena_closed(report, assumed)
    if auto.ALLOCATOR not in assumed or not contract_holds(report, sites, makers):
        return arena
    policy = auto.trust_policy()
    contract, append = report["ownership"]["contract"], report["ownership"]["append"]
    closed = {(i, scope) for i in contract["fresh"] for scope in policy[auto.ALLOCATOR][0]}
    if auto.PROVENANCE in assumed:
        scopes, theorem, premise = policy[auto.PROVENANCE]
        auto.ensure(theorem == append["theorem"] and premise == append["premise"],
                    "ownership receipt append differs from the trust policy")
        blake = any(site is not None and site[1].startswith("blake2s") for site in report["rows"])
        if append["verified"] and not blake:
            arrays = [i for i in contract["fresh"] if report["rows"][i][1] == "array_new"]
            closed |= {(i, scope) for i in arrays + append["fresh"] for scope in scopes}
        if auto.ENTRY in assumed:
            calls = report["ownership"]["calls"]
            scopes, theorem, premise = policy[auto.ENTRY]
            auto.ensure(theorem == calls["theorem"] and premise == calls["premise"],
                        "ownership receipt calls differs from the trust policy")
            if calls["verified"] and not blake:
                arrays = [i for i in contract["fresh"] if report["rows"][i][1] == "array_new"]
                closed |= {(i, scope) for i in arrays + calls["fresh"] for scope in scopes}
    return closed | arena


def premise_gaps(version, name, route, report, paired, assumed=frozenset(), sites=None, makers=None):
    """Only an exact paired source policy can account for its indexed premises."""
    covered = auto.SOURCE_OBLIGATIONS.get(name) if paired else None
    by_scope = {}
    if covered is None or json.dumps(covered) != json.dumps(report["obligations"]):
        for index, scope in report["obligations"]:
            by_scope.setdefault(scope, []).append(index)
    # All or nothing: a line closes only when every listed statement of that
    # scope is closed. Under the allocator contract (opt-in `alloc.segments`)
    # Memory.writes_sound proves the write obligation of every into_box,
    # array_new and blake2s.
    # A descriptor equation alone cannot establish that the physical write
    # is fresh, nonwrapping, exclusive or in the same composed execution.
    # Memory.memory_sound proves it for every array_new and array_append of a
    # program, in one run, only under alloc.segments and alloc.provenance together,
    # and Memory.calls_sound when arrays cross calls, only with alloc.entry as well.
    for i, site in enumerate(report["rows"]):
        if site is not None and site[1] in ("array_new", "array_append"):
            by_scope.setdefault("array ownership", []).append(i)
    closed = contract_closed(report, assumed, sites, makers)
    by_scope = {scope: indices for scope, indices in by_scope.items()
                if not all((i, scope) in closed for i in indices)}
    return [f"{version}/{name}/{route}: unproved {scope} at statements {','.join(map(str, indices))}"
            for scope, indices in by_scope.items()]


def operation_gaps(version, base, row, raw, rules, paired, assumed=frozenset()):
    """Require the same builder and declaration at each reference and native statement.

    Returns the open lines with the trust policy off and with `assumed` on,
    in the same order. Only premise lines can differ between the views."""
    name = row["case"]
    reports = row.get("operations")
    routes = ["reference", "native"]
    auto.ensure(isinstance(reports, dict) and set(reports) == set(routes), "missing operation report")
    off, on = [], []
    for route in routes:
        if route == "native":
            auto.ensure(isinstance(row.get("native_sierra"), str), "missing native Sierra")
            raw = row["native_sierra"].encode("utf-8")
        backend = row["source_receipts"][route]["backend"] if paired else None
        _, missing = auto.inspect_operations(version, raw, reports[route], rules, backend)
        sites = makers = None
        used = auto.ALLOCATOR in assumed and reports[route]["ownership"]["contract"]["verified"]
        if route == "reference":
            path = base / name / "program.casm.json"
            auto.ensure(reports[route]["backend"]["casm_sha256"] == auto.digest(path),
                        "operation report for wrong reference CASM")
            casm = path.read_bytes() if used else None
        elif used:
            # The native CASM is not pinned, so the coverage carries its bytes.
            auto.ensure(isinstance(row.get("native_casm"), str), "missing native CASM")
            casm = row["native_casm"].encode("utf-8")
            auto.ensure(reports[route]["backend"]["casm_sha256"] == auto.sha256(casm).hexdigest(),
                        "operation report for wrong native CASM")
        if used:
            sites, makers = auto.alloc_sites(casm), auto.maker_sites(casm)
        words = word_gaps(version, name, route, reports[route], paired)
        off.extend(words)
        on.extend(words)
        off.extend(premise_gaps(version, name, route, reports[route], paired))
        on.extend(premise_gaps(version, name, route, reports[route], paired, assumed, sites, makers))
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
            off.append(line)
            on.append(line)
    return off, on


def gaps_both(coverage, catalog, evidence, checker, rules, assumed=frozenset()):
    """The open lines with the trust policy off, and with `assumed` on."""
    auto.ensure(coverage["format"] == "hc-automatic-coverage/v2" and coverage["mode"] == "metered"
                and coverage["production"] is False and coverage["checker_sha256"] == auto.digest(checker)
                and set(coverage["profiles"]) == set(auto.MANIFESTS), "missing or stale checker or profile")
    issues, issues_on = [], []

    def both(line):
        issues.append(line)
        issues_on.append(line)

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
                off, on = operation_gaps(version, base, row, raw, rules, paired, assumed)
                issues.extend(off)
                issues_on.extend(on)
            except (KeyError, TypeError, ValueError) as exc:
                both(f"{version}/{name}: invalid operation coverage ({exc})")
    ids = math.names("catalog", catalog["ids"])
    proved = math.names("constructive witnesses", evidence["disjoint_groups"]["bridge_and_local_witness"])
    auto.ensure(catalog["upstream"] == evidence["upstream"] == math.VERSION and
                len(ids) == 288 and proved <= ids, "wrong mathematical inventory")
    bridges = [f"{name}: missing bridge" for name in sorted(ids - proved)]
    return issues + bridges, issues_on + bridges


def gaps(coverage, catalog, evidence, checker, rules, assumed=frozenset()):
    """The open lines under `assumed` (the default empty policy is the off view)."""
    return gaps_both(coverage, catalog, evidence, checker, rules, assumed)[1]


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
    """The opt-in policy: explicitly named declared ids only. Default off."""
    declared = set(auto.trust_policy())
    if assume_all:
        return frozenset(declared)
    named = {ident for group in assume for ident in group.split(",") if ident}
    unknown = sorted(named - declared)
    if unknown:
        raise SystemExit(f"unknown trusted contract {', '.join(unknown)}; declared: {', '.join(sorted(declared))}")
    return frozenset(named)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("coverage", type=Path)
    parser.add_argument("checker", type=Path)
    parser.add_argument("--assume", action="append", default=[], metavar="ID[,ID]",
                        help="count rows that depend only on these declared trusted contracts")
    parser.add_argument("--assume-all", action="store_true",
                        help="count rows under every declared trusted contract")
    parser.add_argument("--summary", type=Path, help="write both views' open lines as JSON")
    args = parser.parse_args()
    assumed = assumed_contracts(args.assume, args.assume_all)
    catalog = json.loads(math.CATALOG.read_bytes())
    inventory = math.lean_inventory()
    evidence = math.report(catalog, inventory)
    math.check_snapshot(evidence, math.REPORT.read_text())
    rules = {name: group["rules"] for group in inventory["groups"] for name in group["witnesses"]}
    coverage = json.loads(args.coverage.read_bytes())
    replays = replay_gaps(coverage, args.coverage.parent)
    # Always report both views. The selected policy decides the exit status.
    off, on = gaps_both(coverage, catalog, evidence, args.checker, rules, assumed)
    off, on = off + replays, on + replays
    names = ",".join(sorted(assumed)) or "none"
    print(f"Trust policy off: {len(off)} open lines", file=sys.stderr)
    print(f"Trust policy on ({names}): {len(on)} open lines", file=sys.stderr)
    if assumed:
        for ident in sorted(assumed):
            print(f"{ident} is {auto.POLICY_STATUS[ident]}. A line closed under it is closed only for "
                  "runs that meet it.", file=sys.stderr)
            for clause in auto.POLICY_ASSUMES.get(ident, ()):
                print(f"  {ident} assumes {clause}", file=sys.stderr)
    if args.summary:
        args.summary.write_text(json.dumps(
            {"assumed": sorted(assumed), "status": {ident: auto.POLICY_STATUS[ident] for ident in sorted(assumed)} or None,
             "assumes": {ident: auto.POLICY_ASSUMES[ident] for ident in sorted(assumed & auto.POLICY_ASSUMES.keys())},
             "off": off, "on": on}, indent=1))
    if on:
        raise SystemExit("Open coverage obligations\n" + "\n".join(on))
    if assumed:
        print(f"Coverage preflight passed under trusted contracts: {names}. None is enforced by a proof. "
              "Class-level preservation and release review remain separate.")
    else:
        print("Coverage preflight passed. Class-level preservation and release review remain separate.")


if __name__ == "__main__":
    try:
        main()
    except (KeyError, IndexError, TypeError, ValueError, OSError) as exc:
        raise SystemExit(f"Invalid coverage evidence ({exc})") from None
