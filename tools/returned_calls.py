"""Read the two receipt fields for direct calls and build the view of the uncounted ones.

The field `returned_calls` of an operation report carries the claim
hc-call/returned/v1 (docs/spec/call-sites.md): IF the callee returns, the caller
holds results of the callee's own Sierra body. It promises no return. The release
gate never counts it.

The field `counted_calls` carries the stronger claim hc-call/terminating/v1. It
exists only where a typing policy accepts the whole program: on arguments of the
declared types no execution of the callee is ill-typed, every one ends, and one
returns. The release gate counts exactly these calls (counted()). It says nothing
about the Cairo source, so the missing paired source proof of the program stays
open, and it does not construct a machine run.

inspect() refuses a field that differs from the program, with or without the view.
view() only reports what the gate's own lines would be if the weaker claim counted
too. It is off by default, it is not a trusted contract, and no switch for
contracts enables it.
"""
from collections import Counter
import json
import re

CLAIM = "hc-call/returned/v1"
CALL = "function_call"
ROUTES = ("reference", "native")
THEOREM = "HairyCairoChecker.V1.CallReceipt.Receipt.returned"
TYPED_THEOREM = "HairyCairoChecker.V1.CallReceipt.Receipt.typed"
PREMISES = ["callee-returns-within-code", "code-loaded-below-2^64", "memory-total", "argument-cells-on-stack",
            "ap-below-2^64-during-callee", "range-check-cells-valid-during-callee",
            "caller-frame-below-2^64"]
TYPING = ("unique-raw", "exact-family")
COUNTED_CLAIM = "hc-call/terminating/v1"
PROVED, OPEN = "proved-to-return", "open"
COUNTED_THEOREMS = dict(theorem="HairyCairoChecker.V1.CallCounted.Evidence.sound",
                        reached_theorem="HairyCairoChecker.V1.CallCounted.Evidence.reached",
                        machine_theorem="HairyCairoChecker.V1.CallCounted.Evidence.machine")
COUNTED_PREMISES = ["arguments-of-the-declared-types", "gas-amounts-of-the-bound-metadata"]
UNCOVERED = re.compile(r"(\d+) uncovered invocations across (\d+) operation IDs")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def encoded(value):
    # A number 1 must never count as Boolean true.
    return json.dumps(value, sort_keys=True)


def field(pairs, typing=None, unresolved=()):
    """The complete field that an honest checker prints for these calls."""
    require(typing is None or typing in TYPING, "unknown typing policy for returned calls")
    return dict(claim=CLAIM, theorem=THEOREM, sites=[p for p in pairs if p[0] not in unresolved],
                unresolved=list(unresolved), premises=PREMISES,
                ill_typed="possible" if typing is None else "excluded-for-admissible-arguments",
                typing=typing, typed_theorem=None if typing is None else TYPED_THEOREM,
                termination=False, machine_existence=False, source_preservation=False)


def counted_field(pairs, typing=None):
    """The complete field for the calls that are proved to return. Without a typing policy it lists none."""
    require(typing is None or typing in TYPING, "unknown typing policy for counted calls")
    require(typing is not None or not pairs, "a call counts only under a typing policy")
    return dict(claim=COUNTED_CLAIM, status=OPEN if typing is None else PROVED, sites=list(pairs), typing=typing,
                **(dict.fromkeys(COUNTED_THEOREMS) if typing is None else COUNTED_THEOREMS),
                premises=COUNTED_PREMISES, machine_premises=PREMISES,
                termination=None if typing is None else "every-sierra-execution-of-the-callee",
                machine_existence=False, source_preservation=False)


def fields(pairs, typing=None):
    """Both fields of an honest checker when every call has evidence."""
    return dict(returned_calls=field(pairs, typing), counted_calls=counted_field(pairs if typing else [], typing))


def inspect_counted(report):
    """The counted calls must be listed calls of the same report, under the same typing policy."""
    got, listed = report.get("counted_calls"), report["returned_calls"]
    require(isinstance(got, dict) and isinstance(got.get("sites"), list), "missing counted call evidence")
    require([encoded(p) for p in got["sites"]] == [encoded(p) for p in listed["sites"] if p in got["sites"]],
            "counted call without evidence for its return")
    require(got.get("typing") == listed["typing"], "counted call under another typing policy")
    require(encoded(got) == encoded(counted_field(got["sites"], got["typing"])), "wrong counted call evidence")


def counted(report):
    """The statements of the calls that the release gate counts. Callers inspect the report first."""
    got = report["counted_calls"]
    return [i for i, _ in got["sites"]] if got["status"] == PROVED else []


def uncovered(report):
    """The invocations by operation that neither a standalone rule nor a counted call covers."""
    left, proved = Counter(site[1] for site in report["rows"] if site and site[2] is None), len(counted(report))
    require(proved <= left[CALL], "counted calls outside the uncovered calls")
    return +(left - Counter({CALL: proved}))


def inspect(report, pairs):
    """Compare the field with the calls that `pairs` lists from the Sierra bytes alone."""
    got = report.get("returned_calls")
    require(isinstance(got, dict) and isinstance(got.get("unresolved"), list), "missing returned call evidence")
    calls = [i for i, _ in pairs]
    left = got["unresolved"]
    require(all(type(i) is int for i in left) and left == [i for i in calls if i in left],
            "unresolved returned calls outside the program")
    require(encoded(got) == encoded(field(pairs, got.get("typing"), left)), "wrong returned call evidence")
    # The weaker claim and a local rule must stay apart: no call has a rule.
    require(calls == [i for i, site in enumerate(report["rows"]) if site and site[1] == CALL]
            and all(report["rows"][i][2] is None for i in calls), "returned call counted as a covered operation")
    inspect_counted(report)


def check_typing(report, result):
    """The typing policy of both fields must be the one of the semantic receipt for the same artifact.

    That receipt comes from its own run of the checker. The weakest level (safe typed
    returns) is a refusal here: it does not prove that a call returns."""
    accepted = None if "refusal" in result else result.get("returns")
    require(report["returned_calls"]["typing"] == accepted, "returned call typing differs from the semantic receipt")
    require(report["counted_calls"]["typing"] == accepted, "counted call typing differs from the semantic receipt")


def subject(line):
    """(version, program, route or None) of a gate line, or None for a global one."""
    head = line.partition(": ")[0].split("/")
    if len(head) < 2:
        return None
    if len(head) == 3 and head[2] in ROUTES:
        return tuple(head)
    return head[0], head[-1], None


def view(coverage, lines):
    """What the gate's lines for `coverage` become if every returned call counted as covered.

    The calls that the gate counts already are not part of its lines, nor of this view.
    Every line of the gate is kept except those about uncovered invocations. Such
    a line goes away only if all its invocations are listed calls.
    """
    out = {}
    for version, profile in coverage["profiles"].items():
        rows = {(row["case"], route): row["operations"][route] for row in profile["cases"] for route in ROUTES}
        closed, reduced, kept, sites = [], [], [], Counter()
        blocked = {key: Counter() for key in rows}
        for line in lines:
            where = subject(line)
            if where is None or where[0] != version:
                continue
            _, name, route = where
            match = UNCOVERED.fullmatch(line.partition(": ")[2])
            after = line
            if match:
                require((name, route) in rows, f"uncovered invocations outside the report: {line}")
                report = rows[name, route]
                missing = uncovered(report)
                require((sum(missing.values()), len(missing)) == tuple(map(int, match.groups())),
                        f"uncovered operations differ from the gate: {line}")
                evidence = report["returned_calls"]
                calls = len(evidence["sites"]) - len(counted(report))
                if calls:
                    require(calls <= missing[CALL], f"listed calls differ from the gate: {line}")
                    missing = +(missing - Counter({CALL: calls}))
                    sites.update({"calls": calls, route: calls, evidence["ill_typed"]: calls})
                    note = (f"{version}/{name}/{route}: {calls} returned direct calls only, "
                            f"ill-typed alternative {evidence['ill_typed']}")
                    after = (f"{version}/{name}/{route}: {sum(missing.values())} uncovered invocations "
                             f"across {len(missing)} operation IDs") if missing else None
                    (reduced if missing else closed).append(note)
            if after is not None:
                kept.append(after)
            for key in rows:
                if key[0] == name and route in (None, key[1]):
                    blocked[key]["default"] += 1
                    blocked[key]["view"] += after is not None
                    if match:
                        blocked[key]["invocations"] += 1
                        blocked[key]["invocations in view"] += after is not None
        cases = {name for name, _ in rows}

        def free(key):
            return sum(all(not blocked[name, route][key] for route in ROUTES) for name in cases)

        out[version] = dict(
            claim=CLAIM, counted=False, sites=dict(sites), closed=closed, reduced=reduced, open=kept,
            programs=dict(total=len(cases), covered=free("invocations"), covered_in_view=free("invocations in view")),
            rows=dict(total=len(rows), clean=sum(not use["default"] for use in blocked.values()),
                      clean_in_view=sum(not use["view"] for use in blocked.values())))
    return out


def display(views):
    """The section that the gate prints apart from its verdict."""
    out = [f"View returned-calls ({CLAIM}). Not counted by the gate. A call listed here has a meaning only if it",
           "returns. The claim does not promise a return and does not relate the call to the Cairo source."]
    for version, data in views.items():
        sites, programs, rows = Counter(data["sites"]), data["programs"], data["rows"]
        out += [f"{version}: {sites['calls']} uncovered calls listed ({sites['reference']} reference, "
                f"{sites['native']} native), ill-typed alternative excluded for "
                f"{sites['excluded-for-admissible-arguments']} and possible for {sites['possible']}",
                f"{version}: lines that would close {len(data['closed'])}, lines that would shrink "
                f"{len(data['reduced'])}, lines left {len(data['open'])}",
                f"{version}: programs without an uncovered invocation {programs['covered']} of "
                f"{programs['total']}, in this view {programs['covered_in_view']}",
                f"{version}: rows without an open line {rows['clean']} of {rows['total']}, "
                f"in this view {rows['clean_in_view']}",
                *("  " + line for line in data["closed"] + data["reduced"])]
    return "\n".join(out)
