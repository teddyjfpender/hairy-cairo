"""Fail closed on missing proofs, detached execution or unresolved VM differences.

Run through make production-preflight, which rebuilds the coverage report
first. Cairo 2.22.0 is the only release profile: the report must be labelled as
the 2.22.0 release report and contain exactly that profile. The legacy 2.19.6
profile is outside the release gate, and a report that includes it is refused.
This is a necessary coverage condition only. Passing cannot mint a source,
class or deployment certificate.
"""
import argparse
from collections import Counter, namedtuple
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
import returned_calls  # noqa: E402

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


# Contracts whose row alone does not settle the obligation it names. The squash
# result (Host.guarded_squash) also needs the range-check interval of the squash
# (Squash.Checked). SquashRuntime leaves that to the range_check scope, but a
# squash is no range_check site, so no other line reports it, and no theorem yet
# derives it at a reached squash from V1.check_rc. The line stays open under
# every policy until one does.
UNCOMPOSED = frozenset({"runtime.dict_squash"})


def contract_scopes(report, assumed):
    """Obligations closed by a contract row whose every id is assumed.

    Validated by auto.inspect_contracts. Rows count only under an explicit
    opt-in policy; with the default empty policy this set is empty. A row that
    rests on an UNCOMPOSED contract never closes its line."""
    return {(i, scope) for i, scope, ids in report.get("contract_discharges", [])
            if ids and set(ids) <= assumed and not set(ids) & UNCOMPOSED}


# Rows of the gas_metadata premise removed by a validated whole-program
# composition receipt, and the recorded reasons where the receipt is open.
COMPOSED = []
COMPOSITION_REFUSALS = []
# The named contracts a conditional receipt may rely on: STARKNET-SYSCALL-GAS-HOST
# (a syscall's response gas does not exceed its request gas) and
# SEGMENT-ARENA-VALIDATED (the segment arena's table is validated and each reached
# dictionary allocation and squash uses a row of it). Each is its own trust-policy
# id (CONTRACT_IDS), off by default. A receipt stays an open gas_metadata row unless
# the gate runs with --assume naming the id of every contract it needs. Rows proved
# under contracts are reported separately, by the exact set, whether or not counted.
COMPOSED_HOST = []
HOST_PENDING = []
CONTRACT_IDS = {auto.GAS_HOST_ASSUMPTION: auto.GAS_HOST_POLICY,
                auto.GAS_ARENA_ASSUMPTION: auto.GAS_ARENA_POLICY}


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


# Direct calls of each program route in the last pass: (version/program/route, calls accounted for by the
# paired source proof, calls counted as proved to return, open calls, typing policy).
DIRECT_CALLS = []


def reset_ledger():
    """Forget the composition tallies of an earlier pass (the gate runs one per view)."""
    for tally in (COMPOSED, COMPOSITION_REFUSALS, COMPOSED_HOST, HOST_PENDING, DIRECT_CALLS):
        tally.clear()


def composed_gas(version, name, route, report, indices, assumed=frozenset()):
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
        if any(CONTRACT_IDS[contract] not in assumed for contract in named):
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


def open_premises(report, assumed=frozenset()):
    """The indexed premises left open for this artifact under the trust policy `assumed`.

    Range-check rows leave only through the kernel's own range-segment verdict
    and only under the opt-in policy `air.range_check` (default off):
    `range_segment.discharged` is `Report.rcSegment`, so V1.check_rc derives
    every per-site range-check premise from the trusted AIR builtin contract
    named in `range_segment.assumption` (V1.RcAir, with a run shorter than
    2^64 steps and code loaded 2^32 below 2^64), and `open_obligations` is
    `Report.openUses` (V1.check_range_open). An artifact that calls the
    runner's return word after the bytecode (a runtime_return row) also needs
    the separate policy `starknet_os.program_tail` (V1.RcTail): with
    `air.range_check` alone its range_check rows stay open. inspect_range_segment re-derives
    that list from the indexed obligations and the exact theorem and
    assumption names, so a forged or detached verdict fails closed even with
    the policy off. With the policy off, or without a verdict, every indexed
    obligation stays open.
    """
    uses = report["obligations"]
    if "range_segment" not in report:
        return uses
    auto.inspect_range_segment(uses, report["range_segment"])
    if not auto.range_policies(report["range_segment"]) <= assumed:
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


# Rules over the two-cell array descriptor. None of them proves that the
# descriptor is well formed or that the program owns the segment.
DESCRIPTOR_OPERATIONS = frozenset({"array_new", "array_append", *math.ARRAY_READS,
                                   *math.RELATIONS["hc-math/array-span/v1"]})


def arena_closed(report, assumed):
    """The dictionary statements closed under the opt-in arena condition only.

    A verified `arena` field means that Dictionaries.run_sound applies: every
    run from the listed entries has one ledger that explains every dictionary
    statement, if the caller checked the arena. Each statement closes in its
    own scope. The theorem's other outcome, an ill-typed execution, keeps its
    own line (whole-program semantic typing)."""
    if auto.ARENA not in assumed or "ownership" not in report:
        # As contract_holds: without a receipt nothing closes (inspect_operations requires one).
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
    empty policy this set is empty. An array read is never listed: the
    theorem places each read cell in one allocation (Located), but not in the
    array whose descriptor the read was given."""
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


def premise_gap_items(version, name, route, report, paired, assumed=frozenset(), sites=None,
                      makers=None):
    """Only an exact paired source policy can account for its indexed premises.

    The other discharges: the gas_metadata scope of a program whose validated
    composition receipt (HairyCairoChecker.Gas.Compose.Composed.discharges,
    with the machine cost checked by HairyCairoChecker.Gas.Tariff.Tariffed.total)
    covers every one of its gas_metadata sites (a receipt proved under named
    contracts only when `assumed` names the id of each, see CONTRACT_IDS),
    the range_check rows of the kernel's range-segment verdict under
    air.range_check (open_premises), the allocation rows of into_box,
    array_new and blake2s under alloc.segments, the array ownership rows of
    array_new and array_append under alloc.segments and alloc.provenance
    together, with alloc.entry when arrays cross calls, and the dictionary rows
    under arena.validated (contract_closed; `sites` and `makers` are recomputed from the
    CASM of the route). In-model discharges
    (proved.*) always count; AIR, Starknet OS, runtime and host contract rows
    count only when `assumed` names every id of the row.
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
            row = f"{version}/{name}/{route}"
            COMPOSED.append(row) if kind == "plain" else COMPOSED_HOST.append((kind, row))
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
    # program, in one run, only under alloc.segments and alloc.provenance
    # together, and Memory.calls_sound when arrays cross calls, only with
    # alloc.entry as well. A read of an input descriptor has the same open premise
    # without a write, and no contract closes it, so a line that lists a read stays open.
    for i, site in enumerate(report["rows"]):
        if site is not None and site[1] in DESCRIPTOR_OPERATIONS:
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
        returned_calls.check_typing(reports[route], row["semantics"][route])
        missing = Counter(missing)
        calls = missing[PAIRED_CALL]
        # A call that is proved to return needs no other evidence at the operation level. The
        # program's missing paired source proof has its own line, which no call can close.
        proved = [] if paired else returned_calls.counted(reports[route])
        auto.ensure(len(proved) <= calls, "counted calls outside the uncovered calls")
        if calls:
            DIRECT_CALLS.append((f"{version}/{name}/{route}", calls if paired else 0, len(proved),
                                 0 if paired else calls - len(proved), reports[route]["counted_calls"]["typing"]))
        missing = +(missing - Counter({PAIRED_CALL: len(proved)}))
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
            missing = +(missing - Counter({PAIRED_CALL: len(marked)}))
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
    auto.check_counted_calls(version, rows)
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


def qualified_policy(policy, qualification):
    """The qualified view of the release. A runtime report of another Cairo
    version is no evidence here: then only the other routes can qualify."""
    ran = qualification.get("version") if qualification else None
    return auto.trust_policy_v2.qualified(policy, qualification if ran == auto.RELEASE else None)


def gaps_by_policy(coverage, catalog, evidence, checker, rules, assumed=frozenset(), policies=frozenset(),
                   weaker=None, views=()):
    """The open lines with every policy off, with `assumed` and `policies` on,
    and under each contract set in `views` (without any weaker typing policy).

    Rows of the second result discharged only by a weaker typing policy go to
    `weaker`. The two kinds of opt-in are independent: no trusted contract
    enables a weaker typing policy.
    The aggregate checks run once, in the off pass. The composition tallies
    describe the last pass, which is the selected policy."""
    auto.ensure(set(policies) <= set(WEAKER), "unknown weaker typing policy")
    weaker = [] if weaker is None else weaker
    check_header(coverage, checker)
    auto.check_source_policy()

    def lines(**options):
        reset_ledger()
        return [gap.text for gap in gap_items(coverage, catalog, evidence, rules, **options)]
    found = {frozenset(): lines(review=review_profile)}
    for view in views:
        if view not in found:
            found[view] = lines(assumed=view)
    on = lines(assumed=assumed, policies=policies, weaker=weaker)
    return found[frozenset()], on, [found[view] for view in views]


def gaps_both(coverage, catalog, evidence, checker, rules, assumed=frozenset(), policies=frozenset(),
              weaker=None):
    """The open lines with every policy off, and with `assumed` and `policies` on."""
    return gaps_by_policy(coverage, catalog, evidence, checker, rules, assumed, policies, weaker)[:2]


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

    --assume-all means every production contract. An unknown name is refused
    even beside it. A weaker typing policy is not a contract, so its name is
    unknown here. A test-only host (host.cheatcode) never counts here; it
    appears only in the informational test-host view. A caller requirement
    (host.returned_block, alloc.entry, arena.validated) counts only when named:
    --assume-all leaves it out."""
    declared = set(auto.trust_policy())
    policy = auto.trust_policy_v2.load(auto.TRUST_POLICY)
    production = auto.trust_policy_v2.production_ids(policy)
    named = {ident for group in assume for ident in group.split(",") if ident}
    unknown = sorted(named - declared)
    if unknown:
        raise SystemExit(f"unknown trusted contract {', '.join(unknown)}; declared: {', '.join(sorted(declared))}")
    test_only = sorted(named - production - auto.trust_policy_v2.caller_requirements(policy))
    if test_only:
        raise SystemExit(f"test-only contract {', '.join(test_only)} never counts for a production release; "
                         "see the test-host view")
    return frozenset(named | production if assume_all else named)


def caller_sites(ident, report):
    """The statements of one route whose discharge needs this caller requirement.

    `alloc.entry` and `arena.validated` have no contract row. Their statements
    come from the ownership receipt, and only when its check is verified.
    An array that the append check already covers needs no promise of the caller."""
    sites = {i for i, _, ids in report.get("contract_discharges", []) if ident in ids}
    receipt = report.get("ownership")
    if receipt is not None and ident == auto.ARENA and receipt["arena"]["verified"]:
        sites |= set(receipt["arena"]["sites"])
    if receipt is not None and ident == auto.ENTRY and receipt["calls"]["verified"] \
            and not receipt["append"]["verified"]:
        sites |= set(receipt["calls"]["fresh"])
    return sorted(sites)


def caller_rows(coverage, policy):
    """Per caller requirement, the statements that rest on it, as program/route lists.

    These are obligations on whoever calls the entry. The gate lists them in
    every run, because no production view counts or mentions them otherwise."""
    found = {ident: [] for ident in sorted(auto.trust_policy_v2.caller_requirements(policy))}
    for version, profile in coverage["profiles"].items():
        for row in profile["cases"]:
            for route in ROUTES:
                for ident, out in found.items():
                    if sites := caller_sites(ident, row["operations"][route]):
                        out.append(f"{version}/{row['case']}/{route}: statements {','.join(map(str, sites))}")
    return found


def honest_only(open_lines, without):
    """The lines that only the contracts about honest runs close.

    `without` lists the open lines of the same policy without auto.HONEST_CLAUSES. A line
    that is open there and not in `open_lines` is true for honest VM runs only: no
    proof makes a prover follow those contracts."""
    kept = set(open_lines)
    auto.ensure(kept <= set(without), "a contract about honest runs opened a line")
    return [line for line in without if line not in kept]


def call_lines(calls):
    """The section about direct calls. The gate prints it under every policy, because none changes it."""
    paired, proved, left = (sum(row[k] for row in calls) for k in (1, 2, 3))
    out = [f"direct calls counted as proved to return ({returned_calls.COUNTED_CLAIM}): {proved} calls on "
           f"{sum(row[2] > 0 for row in calls)} program routes. {paired} other calls belong to a paired source "
           f"proof and {left} stay open",
           "  A counted call has no ill-typed and no endless Sierra execution on arguments of the declared types. "
           "This constructs no machine run and says nothing about the Cairo source: the paired source line of "
           "each program stays open."]
    return out + [f"  counted: {row}: {n} calls, typing {typing}" for row, _, n, _, typing in calls if n]


def range_rows(lines):
    """The number of range_check statements named by open lines."""
    marker = ": unproved range_check at statements "
    return sum(len(line.split(marker, 1)[1].split(",")) for line in lines if marker in line)


VIEW_TITLES = {"off": "no contracts", "qualified": "qualified only (checked on tested runs, not proved for all)",
               "production": "all contracts (production)", "test-host": "test host (informational)"}
# Recognised line shapes, in match order. Unrecognised lines count as "other".
_SCOPE_PATTERNS = [
    (re.compile(r": unproved (.+) at statements "), None),
    (re.compile(r": \d+ uncovered invocations "), "uncovered invocations"),
    (re.compile(r": unresolved word settlement "), "word settlement"),
    (re.compile(r": incomplete typing( \(only [^)]*\))?$"), "incomplete typing"),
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
                        help="count rows that depend only on these declared production contracts "
                             "(tools/trust-policy.json, docs/spec/02-trust-base.md); off by default")
    parser.add_argument("--assume-all", action="store_true",
                        help="count rows under every declared production contract; never a test-only host "
                             "or a caller requirement")
    parser.add_argument("--view", choices=auto.trust_policy_v2.VIEWS,
                        help="decide the exit status by this view's contracts instead of --assume (default: off)")
    parser.add_argument("--qualification", type=Path, default=None,
                        help="blocking runtime contract report (default: contract-qualification.json "
                             "next to the coverage file, if present)")
    parser.add_argument("--o2-run", type=Path, default=None,
                        help="the o2-run binary the contract report must come from; without it the "
                             "report qualifies nothing (its failures still block)")
    parser.add_argument("--summary", type=Path, help="write every view's open lines as JSON")
    parser.add_argument("--policy", action="append", choices=sorted(WEAKER), default=[],
                        help="opt in to a weaker typing contract (default: none). Not a trusted "
                             "contract: neither --assume-all nor --view enables it")
    parser.add_argument("--show-returned-calls", action="store_true",
                        help="also print what returned direct calls would close (docs/spec/call-sites.md). "
                             "Off by default. It never changes the verdict or the open lines")
    args = parser.parse_args()
    if args.view and (args.assume or args.assume_all):
        raise SystemExit("--view and --assume select the exit policy; give only one")
    assumed = assumed_contracts(args.assume, args.assume_all)
    policy = auto.trust_policy_v2.load(auto.TRUST_POLICY)
    catalog = json.loads(math.CATALOG.read_bytes())
    inventory = math.lean_inventory()
    evidence = math.report(catalog, inventory)
    math.check_snapshot(evidence, math.REPORT.read_text())
    rules = math.site_rules(inventory)
    raw_coverage = args.coverage.read_bytes()
    coverage = json.loads(raw_coverage)
    qpath = args.qualification or args.coverage.parent / "contract-qualification.json"
    qualification, failures = auto.trust_policy_v2.load_qualification(qpath, sha256(raw_coverage).hexdigest())
    if qualification is None and qpath.is_file():
        print(f"Contract report {qpath} is for another coverage file and qualifies nothing", file=sys.stderr)
    if qualification is not None:
        for defect in (defects := check_contracts.review(qualification, coverage, policy, args.o2_run)):
            print(f"Contract report qualifies nothing: {defect}", file=sys.stderr)
        qualification = None if defects else qualification
    views = dict(auto.trust_policy_v2.views(policy), qualified=qualified_policy(policy, qualification))
    if args.view:
        assumed = views[args.view]
    # The same policies without the contracts about honest runs show which lines rest on those.
    strict = [ids - auto.HONEST_CLAUSES for ids in (assumed, *views.values())]
    replays = replay_gaps(coverage, args.coverage.parent)
    # Always report every view. The selected policy decides the exit status.
    policies, weaker = frozenset(args.policy), []
    off, on, found = gaps_by_policy(coverage, catalog, evidence, args.checker, rules, assumed, policies, weaker,
                                    [*views.values(), *strict])
    found, without = found[:len(views)], found[len(views):]
    # The selected policy may include a weaker typing policy, which closes typing lines only.
    typed = [line for line in off if line not in on and line_scope(line) == "incomplete typing"] if policies else []
    honest_lines = honest_only(on, [line for line in without[0] if line not in typed])
    honest_views = {name: honest_only(lines, rest) for name, lines, rest in zip(views, found, without[1:], strict=True)}
    # A failed runtime contract check blocks in every view.
    off, on, *found = [lines + replays + failures for lines in (off, on, *found)]
    named = dict(zip(views, found, strict=True))
    names = ",".join(sorted(assumed)) or "none"
    print(f"Trust policy off: {len(off)} open lines, {range_rows(off)} range_check rows", file=sys.stderr)
    print(f"Trust policy on ({names}): {len(on)} open lines, {range_rows(on)} range_check rows", file=sys.stderr)
    if honest := assumed & auto.HONEST_RUN:
        print(f"{','.join(sorted(honest))}: {auto.CONTRACT_STATUS}. A line closed under them is closed "
              "for honest runs only.", file=sys.stderr)
    for ident in sorted(assumed & set(auto.POLICY_ASSUMES)):
        print(f"{ident}: {auto.POLICY_STATUS[ident]}. A line closed under it is closed only for runs that meet "
              "every clause.", file=sys.stderr)
        for clause in auto.POLICY_ASSUMES[ident]:
            print(f"  {ident} assumes {clause}", file=sys.stderr)
    if policies:
        print(f"Weaker typing policies on ({','.join(sorted(policies))}): {len(weaker)} rows discharged apart",
              file=sys.stderr)
    # The views count contracts only: no weaker typing policy applies to them.
    for name, ids in views.items():
        print(f"View {VIEW_TITLES[name]} ({','.join(sorted(ids)) or 'none'}): {len(named[name])} open lines",
              file=sys.stderr)
    for row in scope_table(named):
        print(row, file=sys.stderr)
    callers = caller_rows(coverage, policy)
    for ident, rows in callers.items():
        print(f"Caller requirement {ident} ({'assumed by name' if ident in assumed else 'not counted'}): "
              f"{len(rows)} program routes rest on it", file=sys.stderr)
        for row in rows:
            print(f"  {row}", file=sys.stderr)
    if args.summary:
        args.summary.write_text(json.dumps(
            {"assumed": sorted(assumed), "honest_runs_only": sorted(assumed & auto.HONEST_CLAUSES),
             "status": {ident: auto.POLICY_STATUS[ident] for ident in sorted(assumed & set(auto.POLICY_STATUS))},
             "assumes": {ident: auto.POLICY_ASSUMES[ident] for ident in sorted(assumed & set(auto.POLICY_ASSUMES))},
             "closed_for_honest_runs_only": honest_lines,
             "views_closed_for_honest_runs_only": honest_views,
             "direct_calls": [dict(zip(("row", "paired", "counted", "open", "typing"), row)) for row in DIRECT_CALLS],
             "policies": sorted(policies), "off": off, "on": on, "weaker": weaker,
             "caller_requirements": callers,
             "views": {name: dict(assumed=sorted(views[name]), open=lines) for name, lines in named.items()}},
            indent=1))
    print(f"gas metadata discharged by composition: {len(COMPOSED)} rows")
    for kind in sorted({k for k, _ in COMPOSED_HOST + HOST_PENDING}):
        ids = ",".join(CONTRACT_IDS[name] for name in kind.split(" + "))
        counted = sum(k == kind for k, _ in COMPOSED_HOST)
        waiting = sum(k == kind for k, _ in HOST_PENDING)
        print(f"gas metadata proved under {kind}: {counted + waiting} rows, "
              + (f"{counted} counted (--assume {ids})" if counted
                 else f"not counted ({waiting} remain open; opt in with --assume {ids})"))
    for kind, row in COMPOSED_HOST:
        print(f"gas composition accepted under {kind}: {row}")
    for kind, row in HOST_PENDING:
        print(f"gas composition awaiting {kind} opt-in: {row}")
    for refusal in COMPOSITION_REFUSALS:
        print(f"gas composition open: {refusal}")
    if weaker:
        print("Discharged only under opt-in weaker policies " + ",".join(sorted(policies)) + "\n"
              + "\n".join(weaker))
    print("\n".join(call_lines(DIRECT_CALLS)))
    for name, lines in honest_views.items():
        if views[name] & auto.HONEST_CLAUSES:
            print(f"View {VIEW_TITLES[name]}: {len(lines)} lines are closed for honest runs only")
    if assumed & auto.HONEST_CLAUSES:
        print(f"Closed for honest runs only, under {','.join(sorted(assumed & auto.HONEST_CLAUSES))}: "
              f"{len(honest_lines)} lines. No proof makes a prover follow these contracts")
        print("\n".join("  honest runs only: " + line for line in honest_lines))
    if args.show_returned_calls:
        print(returned_calls.display(returned_calls.view(coverage, off)))
    if on:
        raise SystemExit("Open coverage obligations\n" + "\n".join(on))
    if weaker:
        raise SystemExit("Coverage holds only under opt-in weaker typing policies; the default gate fails.")
    if args.view == "test-host":
        print("Coverage preflight passed under the test-host view only. It never qualifies a production release.")
    elif args.view == "qualified" and assumed:
        print(f"Coverage preflight passed under contracts checked on the tested runs only: {names}. "
              "That is evidence for those runs, not a proof for all runs. "
              "Class-level preservation and release review remain separate.")
    elif assumed:
        required = ",".join(sorted(assumed & set(callers)))
        print(f"Coverage preflight passed under trusted contracts: {names}. "
              + (f"{','.join(sorted(honest))}: {auto.CONTRACT_STATUS}. " if honest else "")
              + (f"Every caller must also meet {required}. " if required else "") +
              "Class-level preservation and release review remain separate.")
    else:
        print("Coverage preflight passed. Class-level preservation and release review remain separate.")

if __name__ == "__main__":
    try:
        main()
    except (KeyError, IndexError, TypeError, ValueError, OSError) as exc:
        raise SystemExit(f"Invalid coverage evidence ({exc})") from None
