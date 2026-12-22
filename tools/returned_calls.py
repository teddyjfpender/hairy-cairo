"""Read the receipt field for returned direct calls and build its separate view.

The field `returned_calls` of an operation report carries the claim
hc-call/returned/v1 (docs/spec/call-sites.md). The claim is weaker than a
covered operation: IF the callee returns, the caller holds results of the
callee's own Sierra body. It promises neither a return nor an execution, and it
says nothing about the Cairo source.

Nothing here changes what the release gate accepts. inspect() refuses a field
that differs from the program, with or without the view. view() only reports
what the gate's own lines would be if the owner accepted the claim. It is off by
default, it is not a trusted contract, and no switch for contracts enables it.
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


def check_typing(report, result):
    """The typing policy must be the one of the semantic receipt for the same artifact."""
    accepted = None if "refusal" in result else result.get("returns")
    require(report["returned_calls"]["typing"] == accepted, "returned call typing differs from the semantic receipt")


def subject(line):
    """(version, program, route or None) of a gate line, or None for a global one."""
    head = line.partition(": ")[0].split("/")
    if len(head) < 2:
        return None
    if len(head) == 3 and head[2] in ROUTES:
        return tuple(head)
    return head[0], head[-1], None


def view(coverage, lines):
    """What the gate's lines for `coverage` become if a returned call counted as covered.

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
                missing = Counter(site[1] for site in report["rows"] if site and site[2] is None)
                require((sum(missing.values()), len(missing)) == tuple(map(int, match.groups())),
                        f"uncovered operations differ from the gate: {line}")
                evidence = report["returned_calls"]
                calls = len(evidence["sites"])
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
    out = [f"View returned-calls ({CLAIM}). Not counted by the gate. A listed call has a meaning only if it",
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
