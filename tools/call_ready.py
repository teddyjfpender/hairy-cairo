"""List the programs whose only uncovered operation is function_call.

A program route is call-ready when function_call is its only operation
without standalone evidence. The release gate accepts those sites only through
the program's exact paired source proof, or where the callee is proved to return
(docs/spec/call-sites.md). The second kind does not replace the source proof, so
this stays the work list for paired source proofs. Only the 2.22.0 profile is read, as in the release gate.

The report must pass the gate's own aggregate checks. Every blocker is read
from a line that check_release_coverage.py prints, and a line of unknown form
is refused. Call sites are resolved from the exact Sierra of each route.

The priority is the order of tools/obligation_frontier.py (its rank function)
over all 2.22.0 rows. Each greedy step takes the blocker that finishes most
rows after the earlier steps, then the one with more open rows, then more
uncovered invocations, then the first name. A program's priority is the rank of
its paired proof among the call-ready programs. Operation IDs and premise
scopes count as one shared blocker each. That is a planning assumption: today
the gate discharges indexed scopes only per program, through SOURCE_OBLIGATIONS.

--show-returned-calls adds the frontier of the separate view in returned_calls.py.
It is off by default and changes neither the list nor the generated document.

This is a planning aid. It certifies nothing and does not change the gate.
"""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_release_coverage as gate  # noqa: E402
from obligation_frontier import rank  # noqa: E402
import returned_calls  # noqa: E402

auto = gate.auto
math = gate.math
VERSION = gate.readiness.UPSTREAM_VERSION
ROUTES = ("reference", "native")
CALL = "function_call"
DOC = auto.ROOT / "docs/spec/call-ready-programs.md"
BEGIN, END = "<!-- call-ready:begin -->\n", "<!-- call-ready:end -->\n"
KINDS = [
    ("paired", re.compile(r"missing paired source proof \(.*\)", re.S)),
    ("invalid", re.compile(r"invalid operation coverage \(.*\)", re.S)),
    ("typing", re.compile(r"incomplete typing( \(only exact-up-to-allocation on "
                          r"(reference,native|reference|native)\))?")),
    ("semantic", re.compile(r"unproved whole-program semantic typing")),
    ("word", re.compile(r"unresolved word settlement at statement \d+")),
    ("operations", re.compile(r"(?P<sites>\d+) uncovered invocations across (?P<ids>\d+) operation IDs")),
    ("scope", re.compile(r"unproved (?P<scope>.+) at statements (?P<at>\d+(,\d+)*)")),
    ("replay", re.compile(r"unresolved [a-z_]+|missing complete native replay|"
                          r"native replay differs from metered evidence")),
]


def read_line(line):
    """(program, route or None, kind, match) of one per-program gate line."""
    subject, _, message = line.partition(": ")
    parts = subject.split("/")
    auto.ensure(len(parts) >= 2 and parts[0] == VERSION, f"unexpected gate line: {line}")
    for kind, pattern in KINDS:
        match = pattern.fullmatch(message)
        if match:
            # Replay lines put a mode or corpus before the program and name no route.
            if kind == "replay":
                return parts[-1], None, kind, match
            route = parts[2] if len(parts) == 3 else None
            auto.ensure(len(parts) == 2 or len(parts) == 3 and route in ROUTES, f"unexpected gate line: {line}")
            return parts[1], route, kind, match
    raise ValueError(f"unclassified gate line: {line}")


def uncovered(report):
    """Operations without standalone evidence, before any paired source proof."""
    return Counter(site[1] for site in report["rows"] if site is not None and site[2] is None)


def incidence(rows, lines):
    """Blockers of every row with their uncovered invocations, and each row's gate lines."""
    blocks = {(row["case"], route): Counter() for row in rows for route in ROUTES}
    printed = {row: [] for row in blocks}
    reports = {(row["case"], route): row["operations"][route] for row in rows for route in ROUTES}
    for line in lines:
        name, route, kind, match = read_line(line)
        hit = [(name, r) for r in ROUTES if route in (None, r)]
        if kind == "replay" and hit[0] not in blocks:
            continue  # o1 loop workloads are not coverage rows.
        for row in hit:
            auto.ensure(row in blocks, f"gate line outside the report: {line}")
            printed[row].append(line)
            if kind == "operations":
                # The gate leaves out the calls that are proved to return.
                missing = returned_calls.uncovered(reports[row])
                if (sum(missing.values()), len(missing)) != (int(match["sites"]), int(match["ids"])):
                    # The gate removes the calls of a paired program first.
                    del missing[CALL]
                auto.ensure((sum(missing.values()), len(missing)) == (int(match["sites"]), int(match["ids"])),
                            f"uncovered operations differ from the gate: {line}")
                for op, sites in missing.items():
                    blocks[row]["paired @ " + name if op == CALL else "op:" + op] += sites
            elif kind == "scope":
                blocks[row]["scope:" + match["scope"]] += 0
            elif kind in ("semantic", "word"):
                blocks[row][f"{kind} @ {name}/{route}"] += 0
            else:
                blocks[row][f"{kind} @ {name}"] += 0
    return blocks, printed


def frontier_order(blocks):
    """The frontier's own order (obligation_frontier.rank) over these blockers.

    A program route is a row, and each of its remaining blockers is closed by its
    own pick, so no pick clears another blocker."""
    names = {blocker for uses in blocks.values() for blocker in uses}
    order, _ = rank({row: set(uses) for row, uses in blocks.items()}, blocks, {}, names,
                    lambda blocker, row, remaining: remaining[row] == {blocker})
    return order


def successors(program, index):
    st = program["statements"][index]
    if "Invocation" not in st:
        return []
    targets = [branch["target"] for branch in st["Invocation"]["branches"]]
    return [index + 1 if target == "Fallthrough" else target["Statement"] for target in targets]


def closure(starts, following):
    seen, todo = set(), list(starts)
    while todo:
        node = todo.pop()
        if node not in seen:
            seen.add(node)
            todo.extend(following(node))
    return seen


def call_sites(name, program):
    """Every call with its caller, callee and whether the callee can reach the caller again."""
    label = {f["entry_point"]: f["id"].get("debug_name") or f"[{f['id']['id']}]" for f in program["funcs"]}
    auto.ensure(len(label) == len(program["funcs"]), f"{name}: functions share an entry")
    owner = {}
    for entry in label:
        for index in closure([entry], lambda i: successors(program, i)):
            auto.ensure(owner.setdefault(index, entry) == entry, f"{name}: statement {index} has two functions")
    pairs = auto.direct_calls(name, program)
    auto.ensure(all(index in owner for index, _ in pairs), f"{name}: unreachable call")
    edges = {entry: {callee for index, callee in pairs if owner[index] == entry} for entry in label}
    return [dict(statement=index, caller=label[owner[index]], callee=label[callee], callee_entry=callee,
                 recursive=owner[index] in closure([callee], edges.__getitem__)) for index, callee in pairs]


def describe(row, lines, sierra):
    """One route: its uncovered operations, remaining gate lines and call sites."""
    out = {}
    for route in ROUTES:
        report = row["operations"][route]
        missing = uncovered(report)
        sites = call_sites(row["case"], json.loads(sierra[route]))
        marked = [i for i, use in enumerate(report["rows"]) if use is not None and use[1] == CALL]
        auto.ensure([s["statement"] for s in sites] == marked and missing[CALL] == len(marked),
                    f"{row['case']}/{route}: call sites differ from the operation report")
        ready = set(missing) == {CALL}
        out[route] = dict(call_ready=ready, counted_calls=len(returned_calls.counted(report)), uncovered=dict(sorted(missing.items())), call_sites=sites,
                          recursive_calls=sum(s["recursive"] for s in sites),
                          # The operation and paired lines are what the paired proof removes.
                          other_blockers=[line for line in lines[row["case"], route]
                                          if read_line(line)[2] != "paired"
                                          and not (ready and read_line(line)[2] == "operations")])
    return out


def route_differences(row, sierra, routes):
    """Facts on which the two routes differ.

    SOURCE_CALLS, SOURCE_OBLIGATIONS and TYPED_FLOOR hold one entry per route. A
    difference here means that a paired proof of the program needs a separately
    reviewed entry for each route.
    """
    facts = {route: dict(direct_calls=[[s["statement"], s["callee_entry"]] for s in routes[route]["call_sites"]],
                         obligations=row["operations"][route]["obligations"],
                         functions=len(json.loads(sierra[route])["funcs"]),
                         statements=row["operations"][route]["statements"]) for route in ROUTES}
    return [key for key, value in facts["reference"].items() if value != facts["native"][key]]


def build(rows, lines, base):
    """The list itself, from checked rows and the gate's lines for this release."""
    blocks, printed = incidence(rows, lines)
    order = frontier_order(blocks)
    step = {pick["blocker"]: (pick["step"], pick["rows_finished"]) for pick in order}
    programs, proved = [], []
    for row in rows:
        name = row["case"]
        if not any(set(uncovered(row["operations"][route])) == {CALL} for route in ROUTES):
            continue
        sierra = dict(reference=(base / name / "program.sierra.json").read_bytes(), native=row["native_sierra"])
        routes = describe(row, printed, sierra)
        item = dict(program=name, functions=row["functions"], statements=row["statements"], status=row["status"],
                    typing_refusal=row.get("reason"), signature_refusals=len(row["signature_refusals"]),
                    route_differences=route_differences(row, sierra, routes), routes=routes)
        proof = "paired @ " + name
        if proof in step:
            item.update(frontier_step=step[proof][0], rows_finished_at_step=step[proof][1])
            programs.append(item)
        else:
            proved.append(name)
    programs.sort(key=lambda item: item["frontier_step"])
    programs = [dict(priority=i, **item) for i, item in enumerate(programs, 1)]
    open_routes = [use for item in programs for use in item["routes"].values() if use["call_ready"]]
    counts = dict(programs=len(programs), routes=len(open_routes),
                  call_sites=sum(len(use["call_sites"]) for use in open_routes),
                  already_paired=len(proved), greedy_steps=len(order))
    return dict(counts=counts, programs=programs, already_paired=proved)


def summary(route):
    """Table cell: calls, or the operations that keep the route from being call-ready."""
    rest = [f"{op} {sites}" for op, sites in route["uncovered"].items() if op != CALL]
    return f"{len(route['call_sites'])}" + (f" (not ready: {', '.join(rest)})" if rest else "")


def blocker_summary(routes):
    """Blocker kinds left on the call-ready routes, apart from the paired proof."""
    kinds = set()
    for route in routes.values():
        for line in route["other_blockers"] if route["call_ready"] else []:
            _, _, kind, match = read_line(line)
            kinds.add(match["scope"] if kind == "scope" else kind)
    return ", ".join(sorted(kinds)) or "none"


def short_name(name):
    """A function's name for the table, with a constant panic shown as its message."""
    match = re.fullmatch(r"core::panic_with_const_felt252::<(\d+)>", name)
    if match:
        value = int(match[1])
        text = value.to_bytes((value.bit_length() + 7) // 8, "big")
        if text and all(32 <= c < 127 and c not in b"`|\\'" for c in text):
            return f"panic '{text.decode('ascii')}'"
    return name.removeprefix("program::program::")


def edge_summary(sites):
    """Table cell: the statements of each caller and callee pair."""
    edges = {}
    for site in sites:
        pair = (short_name(site["caller"]), short_name(site["callee"]))
        edges.setdefault(pair, []).append(str(site["statement"]))
    return ", ".join(f"`{caller}` to `{callee}` at {' '.join(at)}" for (caller, callee), at in edges.items())


def markdown(result):
    """The generated section of docs/spec/call-ready-programs.md."""
    counts = result["counts"]
    out = [f"{counts['programs']} programs have {counts['routes']} call-ready routes with "
           f"{counts['call_sites']} `function_call` sites. The paired source proofs of "
           f"{counts['already_paired']} other programs already account for their calls: "
           + ", ".join(f"`{name}`" for name in result["already_paired"]) + ".", "",
           "| Priority | Program | Reference calls | Native calls | Proved to return (reference, native) | Recursive calls (reference, native) | "
           "Other blockers on call-ready routes | Differs between routes | Greedy step | Rows finished |",
           "| ---: | --- | ---: | ---: | ---: | ---: | --- | --- | ---: | ---: |"]
    for item in result["programs"]:
        routes = item["routes"]
        out.append(f"| {item['priority']} | `{item['program']}` | {summary(routes['reference'])} | "
                   f"{summary(routes['native'])} | "
                   f"{routes['reference']['counted_calls']}, {routes['native']['counted_calls']} | "
                   f"{routes['reference']['recursive_calls']}, {routes['native']['recursive_calls']} | "
                   f"{blocker_summary(routes)} | {', '.join(item['route_differences']) or 'nothing'} | "
                   f"{item['frontier_step']} | {item['rows_finished_at_step']} |")
    out += ["", "Call sites on call-ready routes, as Sierra statement indices of that route. "
            "Names omit the `program::program::` prefix, and `panic 'text'` stands for "
            "`core::panic_with_const_felt252` of that short string.", "",
            "| Program | Route | Calls |", "| --- | --- | --- |"]
    for item in result["programs"]:
        for name, route in item["routes"].items():
            if route["call_ready"]:
                out.append(f"| `{item['program']}` | {name} | {edge_summary(route['call_sites'])} |")
    return "\n".join(out) + "\n"


def splice(text, section):
    """Replace the generated section and nothing else."""
    auto.ensure(text.count(BEGIN) == text.count(END) == 1 and text.index(BEGIN) < text.index(END),
                f"{DOC.name}: missing generated section")
    return text[:text.index(BEGIN) + len(BEGIN)] + section + text[text.index(END):]


def returned_view(coverage, lines):
    """The weaker view of returned direct calls, with the frontier of its own open lines."""
    profile = coverage["profiles"][VERSION]
    data = returned_calls.view({"profiles": {VERSION: profile}}, lines)[VERSION]
    order = {}
    for key, kept in (("default", lines), ("view", data["open"])):
        order[key] = [(pick["blocker"], pick["rows_finished"])
                      for pick in frontier_order(incidence(profile["cases"], kept)[0])]
    return dict(data, frontier={key: [list(step) for step in steps] for key, steps in order.items()},
                same_blockers={b for b, _ in order["default"]} == {b for b, _ in order["view"]},
                same_order=order["default"] == order["view"])


def run(coverage_path, checker, show_returned=False):
    """Read the report as the gate does and refuse a stale or detached one."""
    raw = coverage_path.read_bytes()
    coverage = json.loads(raw)
    catalog = json.loads(math.CATALOG.read_bytes())
    inventory = math.lean_inventory()
    evidence = math.report(catalog, inventory)
    math.check_snapshot(evidence, math.REPORT.read_text())
    auto.ensure(CALL in evidence["disjoint_groups"]["uncovered_whole_program_calls"],
                f"{CALL} is no longer a whole-program call")
    lines = gate.gaps(coverage, catalog, evidence, checker, math.site_rules(inventory))
    lines.extend(gate.replay_gaps(coverage, coverage_path.parent))
    lines = [line for line in lines if line.startswith(VERSION + "/")]
    result = build(coverage["profiles"][VERSION]["cases"], lines, auto.CURRENT)
    extra = dict(returned_calls=returned_view(coverage, lines)) if show_returned else {}
    return dict(format="hc-call-ready/v1", upstream="cairo-lang-" + VERSION, production=False,
                scope="planning-aid", report_sha256=sha256(raw).hexdigest(),
                checker_sha256=coverage["checker_sha256"], manifest_sha256=auto.MANIFESTS[VERSION][0], **result, **extra)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("coverage", type=Path, help="metered-coverage.json next to the make conform evidence")
    parser.add_argument("checker", type=Path)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--update-doc", action="store_true", help=f"rewrite the generated section of {DOC.name}")
    parser.add_argument("--show-returned-calls", action="store_true",
                        help="also report the frontier if returned direct calls counted (default: off)")
    args = parser.parse_args()
    result = run(args.coverage, args.checker, args.show_returned_calls)
    args.output.write_text(json.dumps(result, indent=2) + "\n")
    text = DOC.read_text()
    wanted = splice(text, markdown(result))
    if args.update_doc:
        DOC.write_text(wanted)
    counts = result["counts"]
    print(f"{counts['programs']} call-ready programs, {counts['routes']} routes, {counts['call_sites']} call sites")
    if args.show_returned_calls:
        data = result["returned_calls"]
        print(returned_calls.display({VERSION: data}))
        print("Frontier in this view: " + ("the same" if data["same_blockers"] else "other") + " blockers, "
              + ("same" if data["same_order"] else "another") + " greedy order.")
    auto.ensure(args.update_doc or text == wanted, f"{DOC.name} is out of date, rerun with --update-doc")


if __name__ == "__main__":
    try:
        main()
    except (KeyError, IndexError, TypeError, ValueError, OSError) as exc:
        raise SystemExit(f"Invalid call-ready evidence ({exc})") from None
