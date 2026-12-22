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


# Opt-in weaker typing contracts. Every policy defaults off and is enabled only
# by name with --policy. These are weaker claims, not trusted assumptions: a
# switch that accepts trusted external contracts must never enable one of them.
# A policy never mints a receipt. It reads the exactness field that the checker
# derived from its proof and that semantic.verify has already compared with the
# complete expected receipt. Rows it discharges are reported apart from the
# remaining issues (docs/spec/02-trust-base.md).
WEAKER = {"typed-family": auto.semantic.UP_TO_ALLOCATION}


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


def word_gap_items(version, name, route, report, paired, assumed=frozenset()):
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
    return [Gap("word", version, name, route, (("word settlement", 0),),
                f"{version}/{name}/{route}: unresolved word settlement at statement {i}")
            for i in producers if i not in settled]


def word_gaps(version, name, route, report, paired, assumed=frozenset()):
    return [gap.text for gap in word_gap_items(version, name, route, report, paired, assumed)]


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


# Rows of the gas_metadata premise removed by a validated whole-program
# composition receipt, and the recorded reasons where the receipt is open.
COMPOSED = []
COMPOSITION_REFUSALS = []
# The named host contract STARKNET-SYSCALL-GAS-HOST (a syscall's response gas
# does not exceed its request gas) is the trust-policy id auto.GAS_HOST_POLICY
# (starknet_os.syscall_gas). Off by default: a receipt proved under it stays an
# open gas_metadata row unless the gate runs with --assume naming that id.
# Rows proved under it are reported separately, whether or not they are counted.
COMPOSED_HOST = []
HOST_PENDING = []


def reset_ledger():
    """Forget the composition tallies of an earlier pass (the gate runs one per view)."""
    for tally in (COMPOSED, COMPOSITION_REFUSALS, COMPOSED_HOST, HOST_PENDING):
        tally.clear()


def composed_gas(version, name, route, report, indices, assumed=frozenset()):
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
        if auto.GAS_HOST_POLICY not in assumed:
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


def open_premises(report, assumed=frozenset()):
    """The indexed premises left open for this artifact under the trust policy `assumed`.

    Range-check rows leave only through the kernel's own range-segment verdict
    and only under the opt-in policy `air.range_check` (default off):
    `range_segment.discharged` is `Report.rcSegment`, so V1.check_rc derives
    every per-site range-check premise from the trusted AIR builtin contract
    named in `range_segment.assumption` (V1.RcAir, with a run shorter than
    2^64 steps and code loaded 2^32 below 2^64), and `open_obligations` is
    `Report.openUses` (V1.check_range_open). inspect_range_segment re-derives
    that list from the indexed obligations and the exact theorem and
    assumption names, so a forged or detached verdict fails closed even with
    the policy off. With the policy off, or without a verdict, every indexed
    obligation stays open.
    """
    uses = report["obligations"]
    if "range_segment" not in report:
        return uses
    auto.inspect_range_segment(uses, report["range_segment"])
    if auto.RANGE_POLICY not in assumed:
        return uses
    return report["range_segment"]["open_obligations"]


def contract_holds(report, sites=None, makers=None):
    """The receipt's allocator contract is verified for this artifact.

    Requires a verified, pinned receipt (auto.inspect_ownership) whose contract
    is verified, and whose allocation sites and makers equal those recomputed
    from the CASM when it is available (`sites`, `makers`)."""
    if "ownership" not in report:
        # Without a receipt nothing holds (inspect_operations requires one in real reports).
        return False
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
    if auto.ARENA not in assumed or "ownership" not in report:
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
    then covers every array_append and array_new of one run. The append check
    refuses blake2s programs. `alloc.provenance` alone closes nothing.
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
    return closed | arena


def premise_gap_items(version, name, route, report, paired, assumed=frozenset(), sites=None,
                      makers=None):
    """Only an exact paired source policy can account for its indexed premises.

    The other discharges: the gas_metadata scope of a program whose validated
    composition receipt (HairyCairoChecker.Gas.Compose.Composed.discharges,
    with the machine cost checked by HairyCairoChecker.Gas.Tariff.Tariffed.within)
    covers every one of its gas_metadata sites (a receipt proved under
    STARKNET-SYSCALL-GAS-HOST only when `assumed` names starknet_os.syscall_gas),
    the range_check rows of the kernel's range-segment verdict under
    air.range_check (open_premises), the allocation rows of into_box, array_new
    and blake2s under alloc.segments, the array ownership rows under
    alloc.segments and alloc.provenance together, and the dictionary rows under
    arena.validated (contract_closed; `sites` and `makers` are recomputed from
    the CASM of the route). In-model discharges (proved.*) always count; AIR,
    Starknet OS, runtime and host contract rows count only when `assumed` names
    every id of the row.
    """
    covered = (auto.route_policy(auto.SOURCE_OBLIGATIONS, name, route)
               if paired and auto.registered(version, name) else None)
    by_scope = {}
    if covered is None or json.dumps(covered) != json.dumps(report["obligations"]):
        for index, scope in open_premises(report, assumed):
            by_scope.setdefault(scope, []).append(index)
    if "gas_metadata" in by_scope:
        kind = composed_gas(version, name, route, report, by_scope["gas_metadata"], assumed)
        if kind is not None:
            (COMPOSED if kind == "plain" else COMPOSED_HOST).append(f"{version}/{name}/{route}")
            del by_scope["gas_metadata"]
    # All or nothing: a line closes only when every listed statement of that
    # scope is closed. A partial discharge keeps the whole line. In-model
    # discharges (V1.Discharge) count without any policy; AIR, runtime and host
    # contract rows only when every id is assumed. Under the allocator contract
    # (opt-in `alloc.segments`) Memory.writes_sound proves the write obligation
    # of every into_box, array_new and blake2s.
    # A descriptor equation alone cannot establish that the physical write
    # is fresh, nonwrapping, exclusive or in the same composed execution.
    # Memory.memory_sound proves it for every array_new and array_append of a
    # program, in one run, only under alloc.segments and alloc.provenance together.
    for i, site in enumerate(report["rows"]):
        if site is not None and site[1] in ("array_new", "array_append"):
            by_scope.setdefault("array ownership", []).append(i)
    closed = (discharged_scopes(report) | contract_scopes(report, assumed)
              | contract_closed(report, assumed, sites, makers))
    by_scope = {scope: indices for scope, indices in by_scope.items()
                if not all((i, scope) in closed for i in indices)}
    return [Gap("premise", version, name, route, (("scope:" + scope, 0),),
                f"{version}/{name}/{route}: unproved {scope} at statements {','.join(map(str, indices))}")
            for scope, indices in by_scope.items()]


def premise_gaps(version, name, route, report, paired, assumed=frozenset(), sites=None, makers=None):
    return [gap.text for gap in premise_gap_items(version, name, route, report, paired, assumed, sites, makers)]


def operation_gap_items(version, base, row, raw, rules, paired, tally=None, assumed=frozenset()):
    """Require the same builder and declaration at each reference and native statement.

    tally, when given, receives (route, invocation sites, uncovered invocations).
    `assumed` is the trust policy: only premise and word lines depend on it.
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
        total = sum(counts.values()) + sum(missing.values())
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
        issues.extend(word_gap_items(version, name, route, reports[route], paired, assumed))
        issues.extend(premise_gap_items(version, name, route, reports[route], paired, assumed, sites, makers))
        if paired:
            receipt = row["source_receipts"][route]
            pairs = auto.check_calls(name, route, json.loads(raw), receipt)
            marked = [i for i, site in enumerate(reports[route]["rows"]) if site and site[1] == PAIRED_CALL]
            auto.ensure(marked == [i for i, _ in pairs] and missing[PAIRED_CALL] == len(marked),
                        "direct and local coverage must be disjoint")
            del missing[PAIRED_CALL]
        if tally is not None:
            tally.append((route, total, sum(missing.values())))
        if missing:
            issues.append(Gap("operations", version, name, route, tuple(sorted(missing.items())),
                              f"{version}/{name}/{route}: {sum(missing.values())} uncovered invocations "
                              f"across {len(missing)} operation IDs"))
    return issues


def operation_gaps(version, base, row, raw, rules, paired, assumed=frozenset()):
    return [gap.text for gap in operation_gap_items(version, base, row, raw, rules, paired, assumed=assumed)]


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


def typing_gap_items(version, row, program, policies=frozenset(), weaker=None):
    """The one typing line of a row, unless every proved route is deterministic.

    The default gate needs a typed row with a deterministic receipt on every
    proved route and no refused signature on either route. The weaker label
    never counts as complete by default. A row that only an opted-in weaker
    policy discharges goes to `weaker`, never to silence. program is the
    reference Sierra. The native one is read from the row, under the policy only.
    """
    name = row["case"]
    levels = exactness(row)
    weak = [route for route in ROUTES if levels[route] == auto.semantic.UP_TO_ALLOCATION]
    # Native refusals of a weak native route are reported with that route.
    refused = [route for route in ROUTES if row[auto.SIGNATURE_REFUSALS[route]] != []]
    unproved = row["status"] != "typed" or not set(refused) <= set(weak)
    if not unproved and not weak:
        return []
    if weaker is not None and "typed-family" in policies:
        programs = dict(reference=program, native=json.loads(row["native_sierra"]))
        if typed_family(name, row, programs, levels):
            weaker.append(f"{version}/{name}: incomplete typing discharged by opt-in typed-family "
                          f"(exactness={WEAKER['typed-family']} on {','.join(weak)})")
            return []
    text = f"{version}/{name}: incomplete typing"
    if not unproved:
        text += f" (only {auto.semantic.UP_TO_ALLOCATION} on {','.join(weak)})"
    return [Gap("typing", version, name, None, (("typing", 0),), text)]


def paired_gap_items(version, base, row):
    """Return the gap, if any, and whether the exact paired source proof holds."""
    try:
        auto.verify_source_evidence(version, base, row, paired=True)
    except ValueError as exc:
        return [Gap("paired", version, row["case"], None, (("paired source proof", 0),),
                    f"{version}/{row['case']}: missing paired source proof ({exc})")], False
    return [], True


def row_gap_items(version, base, row, rules, tally=None, assumed=frozenset(), policies=frozenset(), weaker=None):
    """Every gap of one program row, in printed order.

    tally, when given, receives (version, name, route, sites, uncovered) for each
    route whose operation report was valid.
    """
    name = row["case"]
    raw = (base / name / "program.sierra.json").read_bytes()
    program = json.loads(raw)
    auto.ensure((row["functions"], row["statements"]) ==
                (len(program["funcs"]), len(program["statements"])), f"{name} scope differs")
    issues = typing_gap_items(version, row, program, policies, weaker)
    for route, result in row["semantics"].items():
        if "refusal" in result:
            issues.append(Gap("semantic", version, name, route, (("semantic typing", 0),),
                              f"{version}/{name}/{route}: unproved whole-program semantic typing"))
    missing, paired = paired_gap_items(version, base, row)
    issues.extend(missing)
    routes = []
    try:
        issues.extend(operation_gap_items(version, base, row, raw, rules, paired, routes, assumed))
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


def gap_items(coverage, catalog, evidence, rules, review=None, tally=None, assumed=frozenset(),
              policies=frozenset(), weaker=None):
    """All per-row and bridge gaps in printed order under the trust policy `assumed`
    and the weaker typing `policies` (both default off). review(version, base, profile) runs the aggregate checks before
    each profile's rows."""
    issues = []
    for version, profile in release_profiles(coverage).items():
        base = auto.CURRENT
        if review is not None:
            review(version, base, profile)
        for row in profile["cases"]:
            issues.extend(row_gap_items(version, base, row, rules, tally, assumed, policies, weaker))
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
    auto.check_range_segments(version, rows)
    auto.check_discharge_sites(version, rows)
    auto.check_contract_sites(version, rows)
    verified = auto.semantic.verify(version, rows, auto.TYPED_FLOOR, auto.OUTCOME_FLOOR, True)
    auto.ensure(auto.semantic.encoded(profile["summary"]["semantics"]) == auto.semantic.encoded(verified),
                f"{version}: semantic summary differs from checked routes")
    executions = auto.entry_coverage.review(version, rows, True, auto.source_cases(version))
    auto.ensure(auto.semantic.encoded(profile["summary"]["entry_runs"]) == auto.semantic.encoded(executions),
                f"{version}: execution summary differs from checked routes")
    funded = auto.funded_coverage.review(version, base, rows, True)
    auto.check_funded_policy()
    charged = auto.charged_runs.review(version, rows, True)
    network = auto.charged_network.review(version, rows, True)
    for key, checked in [("funded", funded), ("charged_executions", charged), ("network_executions", network)]:
        auto.ensure(auto.semantic.encoded(profile["summary"].get(key)) == auto.semantic.encoded(checked),
                    f"{version}: {key} summary differs from checked routes")


def gaps_both(coverage, catalog, evidence, checker, rules, assumed=frozenset(), policies=frozenset(),
              weaker=None):
    """The open lines with every policy off, and with `assumed` and `policies` on.

    Rows of the second view discharged only by a weaker typing policy go to
    `weaker`. The two kinds of opt-in are independent: no trusted contract
    enables a weaker typing policy.
    The aggregate checks run once, in the off pass. The composition tallies
    describe the last pass, which is the selected view."""
    auto.ensure(set(policies) <= set(WEAKER), "unknown weaker typing policy")
    weaker = [] if weaker is None else weaker
    check_header(coverage, checker)
    auto.check_source_policy()
    reset_ledger()
    off = [gap.text for gap in gap_items(coverage, catalog, evidence, rules, review_profile)]
    reset_ledger()
    on = [gap.text for gap in gap_items(coverage, catalog, evidence, rules, assumed=assumed,
                                           policies=policies, weaker=weaker)]
    return off, on


def gaps(coverage, catalog, evidence, checker, rules, assumed=frozenset(), policies=frozenset(), weaker=None):
    """The open lines under `assumed` and `policies` (the default empty policies are the off view)."""
    return gaps_both(coverage, catalog, evidence, checker, rules, assumed, policies, weaker)[1]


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
        if auto.registered(version, name):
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


def assumed_contracts(assume, assume_all):
    """The opt-in policy: explicitly named declared ids only. Default off.

    An unknown name is refused even beside --assume-all. A weaker typing policy
    is not a contract, so its name is unknown here."""
    declared = set(auto.trust_policy())
    named = {ident for group in assume for ident in group.split(",") if ident}
    unknown = sorted(named - declared)
    if unknown:
        raise SystemExit(f"unknown trusted contract {', '.join(unknown)}; declared: {', '.join(sorted(declared))}")
    return frozenset(declared if assume_all else named)


def range_rows(lines):
    """The number of range_check statements named by open lines."""
    marker = ": unproved range_check at statements "
    return sum(len(line.split(marker, 1)[1].split(",")) for line in lines if marker in line)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("coverage", type=Path)
    parser.add_argument("checker", type=Path)
    parser.add_argument("--assume", action="append", default=[], metavar="ID[,ID]",
                        help="count rows that depend only on these declared trusted contracts "
                             "(tools/trust-policy.json, docs/spec/02-trust-base.md); off by default")
    parser.add_argument("--assume-all", action="store_true",
                        help="count rows under every declared trusted contract")
    parser.add_argument("--summary", type=Path, help="write both views' open lines as JSON")
    parser.add_argument("--policy", action="append", choices=sorted(WEAKER), default=[],
                        help="opt in to a weaker typing contract (default: none). Not a trusted "
                             "contract: --assume-all does not enable it")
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
    policies, weaker = frozenset(args.policy), []
    off, on = gaps_both(coverage, catalog, evidence, args.checker, rules, assumed, policies, weaker)
    off, on = off + replays, on + replays
    names = ",".join(sorted(assumed)) or "none"
    print(f"Trust policy off: {len(off)} open lines, {range_rows(off)} range_check rows", file=sys.stderr)
    print(f"Trust policy on ({names}): {len(on)} open lines, {range_rows(on)} range_check rows", file=sys.stderr)
    for ident in sorted(assumed & set(auto.POLICY_STATUS)):
        print(f"{ident} is {auto.POLICY_STATUS[ident]}. A line closed under it is closed only for "
              "runs that meet it.", file=sys.stderr)
    if policies:
        print(f"Weaker typing policies on ({','.join(sorted(policies))}): {len(weaker)} rows discharged apart",
              file=sys.stderr)
    if args.summary:
        args.summary.write_text(json.dumps(
            {"assumed": sorted(assumed),
             "status": {ident: auto.POLICY_STATUS[ident] for ident in sorted(assumed & set(auto.POLICY_STATUS))} or None,
             "policies": sorted(policies), "off": off, "on": on, "weaker": weaker},
            indent=1))
    print(f"gas metadata discharged by composition: {len(COMPOSED)} rows")
    print(f"gas metadata proved under {auto.GAS_HOST_ASSUMPTION} ({auto.GAS_HOST_POLICY}): "
          f"{len(COMPOSED_HOST) + len(HOST_PENDING)} rows, "
          + (f"{len(COMPOSED_HOST)} counted (--assume {auto.GAS_HOST_POLICY})" if auto.GAS_HOST_POLICY in assumed
             else f"not counted ({len(HOST_PENDING)} remain open; opt in with --assume {auto.GAS_HOST_POLICY})"))
    for row in COMPOSED_HOST:
        print(f"gas composition accepted under {auto.GAS_HOST_ASSUMPTION}: {row}")
    for row in HOST_PENDING:
        print(f"gas composition awaiting {auto.GAS_HOST_POLICY} opt-in: {row}")
    for refusal in COMPOSITION_REFUSALS:
        print(f"gas composition open: {refusal}")
    if weaker:
        print("Discharged only under opt-in weaker policies " + ",".join(sorted(policies)) + "\n"
              + "\n".join(weaker))
    if on:
        raise SystemExit("Open coverage obligations\n" + "\n".join(on))
    if weaker:
        raise SystemExit("Coverage holds only under opt-in weaker typing policies; the default gate fails.")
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
