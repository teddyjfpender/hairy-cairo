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


# Opt-in weaker typing contracts. Every policy defaults off and is enabled only
# by name with --policy. These are weaker claims, not trusted assumptions: a
# switch that accepts trusted external contracts must never enable one of them.
# A policy never mints a receipt. It reads the exactness field that the checker
# derived from its proof and that semantic.verify has already compared with the
# complete expected receipt. Rows it discharges are reported apart from the
# remaining issues (docs/spec/02-trust-base.md).
WEAKER = {"typed-family": auto.semantic.UP_TO_ALLOCATION}
ROUTES = ("reference", "native")


def exactness(row):
    """The checker's own strength for each route, or None for an explicit refusal."""
    auto.ensure(set(row["semantics"]) == set(ROUTES), "missing semantic route")
    return {route: None if isinstance(result, dict) and "refusal" in result else auto.semantic.exactness(result)
            for route, result in row["semantics"].items()}


# Declared identities of the only payload tuple. AutomaticRegistry.layoutOf
# compares the same IDs. A debug name is untrusted and is never read.
TUPLE_ID = [1380714691, 777545161, 640624565, 3564344830, 2506258596, 2515665124, 462026948, 49159723]
PANIC_ID = [2208749170, 1797821712, 129214108, 2539384922, 764199911, 1378060934, 2080739472, 23743629]


def member(argument, kind):
    """The sole payload of a generic argument of this kind, or None. Never coerces."""
    if not isinstance(argument, dict) or set(argument) != {kind} or not isinstance(argument[kind], dict):
        return None
    identity = argument[kind].get("id")
    if kind == "Type":
        return identity if type(identity) is int else None
    exact = isinstance(identity, list) and all(type(limb) is int for limb in identity)
    return identity if exact else None


def panic_payload(types, number):
    """Whether a type is exactly Tuple<core::panics::Panic, Array<felt252>>."""
    def arguments(n, generic, count):
        declared = types.get(n)
        if declared is None or declared["generic_id"] != generic or len(declared["generic_args"]) != count:
            return None
        return declared["generic_args"]
    payload = arguments(number, "Struct", 3)
    if payload is None or member(payload[0], "UserType") != TUPLE_ID:
        return False
    marker = arguments(member(payload[1], "Type"), "Struct", 1)
    array = arguments(member(payload[2], "Type"), "Array", 1)
    return (marker is not None and member(marker[0], "UserType") == PANIC_ID
            and array is not None and arguments(member(array[0], "Type"), "felt252", 0) is not None)


def family_signatures(program, refusals):
    """Every refused deterministic signature is a panic payload helper's own result.

    program and refusals must belong to the same route. Accepted.signatures
    proves that a family receipt covers every declared signature, and that all
    parameters decode. The reviewed programs need this only for functions whose
    single result is the (Panic, Array<felt252>) tuple. That result must be the
    only refused type in the signature. Anything else, including a malformed
    report, keeps the row open.
    """
    types = {t["id"]["id"]: t["long_id"] for t in program["type_declarations"]}
    entries = [f["entry_point"] for f in program["funcs"]]
    if not isinstance(refusals, list) or len(types) != len(program["type_declarations"]):
        return False
    seen = set()
    for refusal in refusals:
        if (not isinstance(refusal, dict) or set(refusal) != {"entry", "gas_only", "domains", "types"}
                or refusal["gas_only"] is not False or refusal["domains"] != ["Struct"]
                or type(refusal["entry"]) is not int or refusal["entry"] in seen
                or entries.count(refusal["entry"]) != 1):
            return False
        seen.add(refusal["entry"])
        signature = program["funcs"][entries.index(refusal["entry"])]["signature"]
        results = [t["id"] for t in signature["ret_types"]]
        # The probe lists refused parameters too, so equality leaves none.
        if (len(results) != 1 or auto.semantic.encoded(refusal["types"]) != auto.semantic.encoded(results)
                or not panic_payload(types, results[0])):
            return False
    return True


def route_signatures(level, program, refusals):
    """A deterministic route admits no refusal. A family route admits only its panic payload."""
    if level == auto.semantic.DETERMINISTIC:
        return refusals == []
    return level == WEAKER["typed-family"] and family_signatures(program, refusals)


def typed_family(name, row, programs, levels):
    """Both routes carry an all-functions receipt that is at least exact up to allocation."""
    for route, level in levels.items():
        result = row["semantics"][route]
        policy = auto.semantic.policy(name, route, auto.TYPED_FLOOR, auto.OUTCOME_FLOOR)
        if (level is None or policy is None or auto.semantic.EXACTNESS[policy][0] != level
                or result.get("scope") != "all-functions"
                or result.get("theorem") != "HairyCairoChecker.V1.Semantic.Accepted.sound"
                or not route_signatures(level, programs[route], row[auto.SIGNATURE_REFUSALS[route]])):
            return False
    expected = {auto.semantic.DETERMINISTIC: "typed", WEAKER["typed-family"]: "conditional"}
    return row["status"] == expected[levels["reference"]]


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


def gaps(coverage, catalog, evidence, checker, rules, policies=frozenset(), weaker=None):
    """Open obligations. Rows discharged only by an opt-in policy go to `weaker`."""
    auto.ensure(set(policies) <= set(WEAKER), "unknown weaker typing policy")
    weaker = [] if weaker is None else weaker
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
            # A typed row also needs a deterministic receipt on every proved
            # route. The weaker label never counts as complete by default.
            levels = exactness(row)
            weak = [route for route in ROUTES if levels[route] == auto.semantic.UP_TO_ALLOCATION]
            # Native refusals of a weak native route are reported with that route.
            refused = [route for route in ROUTES if row[auto.SIGNATURE_REFUSALS[route]] != []]
            unproved = row["status"] != "typed" or not set(refused) <= set(weak)
            if unproved or weak:
                programs = dict(reference=program, native=json.loads(row["native_sierra"]))
                if "typed-family" in policies and typed_family(name, row, programs, levels):
                    weaker.append(f"{version}/{name}: incomplete typing discharged by opt-in typed-family "
                                  f"(exactness={WEAKER['typed-family']} on {','.join(weak)})")
                elif unproved:
                    issues.append(f"{version}/{name}: incomplete typing")
                else:
                    issues.append(f"{version}/{name}: incomplete typing (only {auto.semantic.UP_TO_ALLOCATION} "
                                  f"on {','.join(weak)})")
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
    parser.add_argument("--policy", action="append", choices=sorted(WEAKER), default=[],
                        help="opt in to a weaker typing contract (default: none)")
    args = parser.parse_args()
    catalog = json.loads(math.CATALOG.read_bytes())
    inventory = math.lean_inventory()
    evidence = math.report(catalog, inventory)
    math.check_snapshot(evidence, math.REPORT.read_text())
    rules = {name: group["rules"] for group in inventory["groups"] for name in group["witnesses"]}
    coverage = json.loads(args.coverage.read_bytes())
    weaker = []
    issues = gaps(coverage, catalog, evidence, args.checker, rules, frozenset(args.policy), weaker)
    issues.extend(replay_gaps(coverage, args.coverage.parent))
    if weaker:
        print("Discharged only under opt-in weaker policies " + ",".join(sorted(args.policy)) + "\n"
              + "\n".join(weaker))
    if issues:
        raise SystemExit("Open coverage obligations\n" + "\n".join(issues))
    if weaker:
        raise SystemExit("Coverage holds only under opt-in weaker typing policies; the default gate fails.")
    print("Coverage preflight passed. Class-level preservation and release review remain separate.")


if __name__ == "__main__":
    try:
        main()
    except (KeyError, IndexError, TypeError, ValueError, OSError) as exc:
        raise SystemExit(f"Invalid coverage evidence ({exc})") from None
