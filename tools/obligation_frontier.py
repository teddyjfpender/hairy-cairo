"""Rank the proof obligations that keep release coverage rows from being clean.

Reads an existing metered coverage report and reuses the gap functions of
tools/check_release_coverage.py, so every diagnostic here is one the gate
prints. A row is one version, program and route. A per-program gap (typing,
paired source proof, invalid operation report, replay) blocks both routes of
that program.

Blockers come in two granularities. Generic operation IDs (op:NAME) and
premise scopes (scope:NAME) are shared: one blocker stands for that ID or scope
in every program and in both versions. Every other gap kind is one obligation
per program instance, named "KIND @ VERSION/PROGRAM[/ROUTE]". Missing bridges
and replay gaps of o1 loop workloads are global and block no row.

Shared premise scopes are a planning assumption: the current gate discharges a
scope only per program, through an exact paired SOURCE_OBLIGATIONS policy.

Whole-program call IDs (uncovered_whole_program_calls in the bridge evidence)
have no standalone proof, so they are never shared blockers. The gate drops
function_call only once the program's exact paired source proof holds, so its
sites are folded into that program's paired-proof blocker. Any other
whole-program call stays one blocker per program route.

A call that is proved to return (returned_calls.counted) has no operation line in
the gate, so it is no blocker here. Its program keeps the paired-proof blocker.

The gate couples some blockers. An exact paired source proof also removes the
program's indexed premise scopes when the registered SOURCE_OBLIGATIONS policy
matches, and the bounded_guarantees word settlement. The incidence models this
through check_release_coverage.paired_relief. The credit is optimistic: it
assumes the proof's backend receipt is accepted and its direct calls check.

The self-check compares independent recounts with the tool's counts and, when
--checker is given, runs the real gate and compares its printed lines. Without
--checker the gate is not run. This is a planning aid. It certifies nothing.

--show-returned-calls adds the frontier of the uncounted view in
returned_calls.py. It is off by default, and every other number stays the same.
"""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_release_coverage as gate  # noqa: E402
import returned_calls  # noqa: E402

auto = gate.auto
math = gate.math
readiness = gate.readiness
ROUTES = gate.ROUTES
TOOLS = Path(__file__).resolve().parent
V1 = "hc-automatic-coverage/v1"
V2 = "hc-automatic-coverage/v2"
# Gap kinds a v1 report cannot express. Rows clean is then only an upper bound.
V1_UNEVALUATED = ["semantic", "operations", "premise", "word", "invalid", "replay"]
# Gap kinds whose blocker is one obligation per program instance.
PER_INSTANCE = {"typing", "paired", "paired-v1", "semantic", "word", "invalid", "replay"}
PAIRED = "paired source proof"
# Generic IDs no standalone proof can cover. Read again from the run's evidence.
WHOLE_PROGRAM_CALLS = frozenset(json.loads(math.REPORT.read_bytes())["disjoint_groups"]
                                ["uncovered_whole_program_calls"])
# Routes a per-program replay issue blocks, by readiness key. Gas issues
# compare both routes; optimized_partial names its side.
REPLAY_ROUTES = {"pinned_partial": ["reference"], "native_partial": ["native"],
                 "complete native replay": ["native"], "matching native replay": ["native"]}
SIDES = {"native": "native", "upstream": "reference"}

# An independent reading of the printed lines. The paired and invalid
# patterns come first because their exception text is free-form.
ROUTE = r"/(reference|native): "
PATTERNS = [
    ("paired", re.compile(r": missing paired source proof \(.*\)$", re.S)),
    ("paired-v1", re.compile(r": unevaluable paired source proof \(.*\)$", re.S)),
    ("invalid", re.compile(r": invalid operation coverage \(.*\)$", re.S)),
    ("typing", re.compile(r": incomplete typing( \(only exact-up-to-allocation on "
                          r"(reference,native|reference|native)\))?$")),
    ("semantic", re.compile(ROUTE + r"unproved whole-program semantic typing$")),
    ("word", re.compile(ROUTE + r"unresolved word settlement at statement \d+$")),
    ("operations", re.compile(ROUTE + r"\d+ uncovered invocations across \d+ operation IDs$")),
    ("premise", re.compile(ROUTE + r"unproved (?P<scope>.+) at statements \d+(,\d+)*$")),
    ("bridge", re.compile(r"^[^/ ]+: missing bridge$")),
    ("qualification", re.compile(r"^contract qualification: ")),
    ("replay", re.compile(r": (unresolved [a-z_]+|missing complete native replay|"
                          r"native replay differs from metered evidence)$")),
]
# Roll-up used by the PR summaries of production-preflight.
CATEGORIES = {
    "operations": "uncovered invocation groups", "premise:allocation": "allocation",
    "premise:array ownership": "array ownership", "premise:range_check": "range checks",
    "semantic": "whole-program semantic typing", "premise:gas_metadata": "gas metadata",
    "paired": "missing paired source proofs", "typing": "incomplete typing", "bridge": "missing bridges",
    "paired-v1": "paired source proofs a v1 report cannot evaluate (not a gate line)",
}
CATEGORY_ORDER = list(CATEGORIES.values()) + ["other"]


def classify(line):
    """Kind label of a printed line, from its text alone."""
    for kind, pattern in PATTERNS:
        match = pattern.search(line)
        if match:
            return "premise:" + match["scope"] if kind == "premise" else kind
    raise ValueError(f"unclassified gate line: {line}")


def label(gap):
    """Kind label of a structured gap. Must agree with classify(gap.text)."""
    if gap.kind == "premise":
        return "premise:" + gap.blockers[0][0][len("scope:"):]
    return gap.kind


def norm(kind):
    return "premise:" + kind[len("scope:"):] if kind.startswith("scope:") else kind


def category(kind):
    return CATEGORIES.get(kind, "other")


def kind_counts(kinds):
    counts = Counter(kinds)
    rolled = Counter(category(k) for k in kinds)
    return ({k: counts[k] for k in sorted(counts)},
            {c: rolled[c] for c in CATEGORY_ORDER if rolled[c]})


def replay_target(gap):
    """(program, routes, qualifier, global) of a replay gap, from readiness names.

    readiness.reconcile names native_partial issues MODE/corpus/NAME or
    MODE/o1/NAME, optimized_partial issues SIDE/NAME, gas and transition issues
    corpus/NAME or o1/NAME, and pinned_partial issues corpus/NAME. The per-row
    replay lines name the bare program. o1 loop workloads are not report rows.
    """
    key = gap.blockers[0][0][len("replay:"):]
    name, route, qualifier = gap.name, None, ""
    head, _, rest = name.partition("/")
    if head in readiness.MODES and rest:
        name, qualifier = rest, f" ({head})"
    elif key == "optimized_partial" and head in SIDES and rest:
        name, route = rest, SIDES[head]
        if name in readiness.LOOPS:
            name = "o1/" + name
    if name.startswith("o1/"):
        return name, [route] if route else [], qualifier, True
    if name.startswith("corpus/"):
        name = name[len("corpus/"):]
    return name, [route] if route else REPLAY_ROUTES.get(key, ROUTES), qualifier, False



def target(gap):
    """(program, routes, qualifier, global) that a gap names."""
    if gap.version is None:
        return None, [], "", True
    if gap.kind == "replay":
        return replay_target(gap)
    return gap.name, [gap.route] if gap.route is not None else ROUTES, "", False


def instance(base, version, name, route=None):
    return f"{base} @ {version}/{name}" + (f"/{route}" if route else "")


def blocker_ids(gap, calls=WHOLE_PROGRAM_CALLS):
    """Tool-level blockers of one gap as (ID, kind, invocations, owns the printed line)."""
    if gap.kind == "operations":
        out = []
        for name, n in gap.blockers:
            if name == gate.PAIRED_CALL:
                # Only the exact paired source proof removes these sites.
                out.append((instance(PAIRED, gap.version, gap.name), "paired", n, False))
            elif name in calls:
                out.append((instance("whole-program call " + name, gap.version, gap.name, gap.route),
                            "operations", n, True))
            else:
                out.append(("op:" + name, "operations", n, True))
        return out
    if gap.kind in PER_INSTANCE:
        name, routes, qualifier, _ = target(gap)
        route = routes[0] if len(routes) == 1 and gap.kind == "replay" else gap.route
        return [(instance(b + qualifier, gap.version, name, route), gap.kind, n, True) for b, n in gap.blockers]
    return [(b, gap.kind, n, True) for b, n in gap.blockers]  # scope:NAME, bridge:NAME


def attach(gap, universe):
    """Rows a gap blocks, and whether it is global (blocks no row by design)."""
    name, routes, _, is_global = target(gap)
    return [row for row in ((gap.version, name, r) for r in routes) if row in universe], is_global


def relief_ids(version, name, route, relieved):
    """Translate gate.paired_relief names into tool-level blocker IDs.

    function_call is folded into the paired proof itself, so it is not listed.
    """
    out = set()
    for b in relieved:
        if b == gate.PAIRED_CALL:
            continue
        if b.startswith("scope:"):
            out.add(b)
        else:
            out.add(instance(b, version, name, route))
    return out


def analyse(universe, gaps, tally=None, relief=None, calls=WHOLE_PROGRAM_CALLS):
    """Build the row x blocker incidence, blocker statistics and the greedy order.

    universe lists every (version, program, route) row. tally lists
    (version, program, route, sites, uncovered) for each valid operation report.
    relief maps a row to the blocker IDs its program's paired source proof
    would also clear.
    """
    universe = list(universe)
    members = set(universe)
    blocks = {row: set() for row in universe}
    weight = {row: Counter() for row in universe}
    stats = {}
    unmatched = []
    for gap in gaps:
        rows, is_global = attach(gap, members)
        if not is_global and not rows:
            unmatched.append(gap.text)
        for blocker, kind, invocations, owns in blocker_ids(gap, calls):
            entry = stats.setdefault(blocker, dict(kind=kind, rows=set(), units=set(), invocations=0,
                                                   lines=0))
            entry["invocations"] += invocations
            entry["lines"] += owns
            entry["rows"].update(rows)
            entry["units"].update(row[:2] for row in rows)
            for row in rows:
                blocks[row].add(blocker)
                weight[row][blocker] += invocations
    # A paired proof instance clears its relief in each of its rows.
    clears = {}
    for row, ids in sorted((relief or {}).items()):
        if row not in members:
            continue
        version, name, route = row
        proof = instance(PAIRED, version, name)
        if proof in blocks[row]:
            clears.setdefault(proof, {})[row] = (set(ids) & blocks[row]) - {proof}

    def finishes(blocker, row, current):
        rest = current[row] - {blocker} - clears.get(blocker, {}).get(row, set())
        return blocker in current[row] and not rest

    blockers = []
    for name, entry in stats.items():
        also = sorted(set().union(*clears[name].values())) if name in clears else []
        blockers.append(dict(blocker=name, kind=entry["kind"], rows_blocked=len(entry["rows"]),
                             instances=len(entry["units"]), invocations=entry["invocations"],
                             lines=entry["lines"],
                             rows_finished_if_proved=sum(finishes(name, row, blocks) for row in entry["rows"]),
                             also_clears=also, global_only=not entry["rows"]))
    blockers.sort(key=lambda b: (-b["rows_blocked"], -b["rows_finished_if_proved"], -b["invocations"],
                                 b["blocker"]))
    clean = sum(1 for bs in blocks.values() if not bs)
    greedy, discharged = rank(blocks, weight, clears, set(stats), finishes)
    sites = sum(t[3] for t in tally or [])
    uncovered = sum(t[4] for t in tally or [])
    units = Counter(entry["kind"] for entry in stats.values())
    headline = dict(rows_total=len(universe), rows_clean=clean,
                    operation_routes=len(tally or []), invocation_sites=sites, invocations_uncovered=uncovered,
                    operation_coverage=round((sites - uncovered) / sites, 6) if sites else None,
                    blockers_by_kind={k: units[k] for k in sorted(units)})
    return dict(headline=headline, blockers=blockers, greedy=greedy, discharged=discharged,
                unmatched=unmatched,
                rows=[dict(row="/".join(row), blockers=sorted(blocks[row])) for row in universe])


def rank(blocks, weight, clears, candidates, finishes):
    """Greedy cover: pick the blocker that finishes most rows given earlier picks.

    Ties go to more rows still blocked, then more invocations still uncovered
    in those rows (both residual, after earlier picks), then the name. A
    blocker that earlier picks cleared from every row it blocked is listed in
    discharged instead of the order.
    """
    remaining = {row: set(bs) for row, bs in blocks.items()}
    initially = {b for bs in blocks.values() for b in bs}
    candidates = set(candidates)
    order, discharged = [], []
    clean = sum(1 for bs in remaining.values() if not bs)
    while candidates:
        open_rows = Counter()
        open_weight = Counter()
        done = Counter()
        for row, bs in remaining.items():
            for b in bs:
                open_rows[b] += 1
                open_weight[b] += weight[row][b]
                if finishes(b, row, remaining):
                    done[b] += 1
        for b in sorted(b for b in candidates if b in initially and not open_rows[b]):
            candidates.remove(b)
            discharged.append(dict(blocker=b, after_step=len(order)))
        if not candidates:
            break
        best = min(candidates, key=lambda b: (-done[b], -open_rows[b], -open_weight[b], b))
        candidates.remove(best)
        for row, bs in remaining.items():
            if best in bs:
                bs -= {best} | clears.get(best, {}).get(row, set())
        now = sum(1 for bs in remaining.values() if not bs)
        order.append(dict(step=len(order) + 1, blocker=best, rows_finished=now - clean, rows_clean=now,
                          rows_still_blocked=open_rows[best]))
        clean = now
    return order, discharged


def closed_by_default(report):
    """(statement, scope) pairs a validated receipt closes with every policy off.

    Read straight from the operation report, not through the gate's discharge
    functions: its in-model discharge rows, and the gas_metadata sites of an
    unconditional whole-program composition that lists exactly the report's own
    gas_metadata obligations. Contract rows, the range-segment verdict, the
    allocator receipt and a composition that names a gas contract count
    only under an opt-in policy, which this tool never selects. A discharge the
    gate refuses, or one it applies beyond these, is a recount mismatch.
    """
    closed = {(i, scope) for i, scope, _ in report.get("discharges", [])}
    gas = report.get("gas_composition")
    if isinstance(gas, dict) and gas.get("status") == "discharged":
        sites = [i for i, scope in report["obligations"] if scope == "gas_metadata"]
        if [site[0] for site in gas.get("sites", [])] == sites:
            closed.update((i, "gas_metadata") for i in sites)
    return closed


def untyped_v1(row):
    """A v1 row records one status and the reference route's refused signatures."""
    return row.get("status") != "typed" or row.get("signature_refusals") != []


def untyped(row):
    """A v2 row is typed only when both routes are deterministic and refuse no signature.

    Read straight from the report, not through the gate. A refused semantic
    proof has no strength of its own, and has its own semantic line.
    """
    return (untyped_v1(row) or row.get("native_signature_refusals") != []
            or any("refusal" not in result and result.get("exactness") != "deterministic"
                   for result in row["semantics"].values()))


def recount(coverage, catalog, evidence, fmt, items=()):
    """Expected line counts per kind, read straight from the report without the gate.

    Each value is (low, high). Only kinds with a direct reading are listed.
    For a v2 report the operation, premise and word lines are recounted from
    the raw rows, given which programs the tool found paired (no paired line)
    and with a valid operation report (no invalid line). A dropped paired or
    invalid line therefore also shows up as a mismatch in those kinds. A
    premise line counts unless every one of its statements is closed by a
    discharge that holds with every policy off (closed_by_default).
    """
    rows = [(version, row) for version, profile in coverage["profiles"].items() for row in profile["cases"]]
    typing = sum(1 for _, row in rows if (untyped_v1 if fmt == V1 else untyped)(row))
    bridges = len(set(catalog["ids"]) - set(evidence["disjoint_groups"]["bridge_and_local_witness"]))
    out = {"typing": (typing, typing), "bridge": (bridges, bridges)}
    if fmt == V1:
        # No v1 row carries source receipts, so none can pass the paired check.
        out["paired+paired-v1"] = (len(rows), len(rows))
        return out
    semantic = sum(1 for _, row in rows for result in row["semantics"].values() if "refusal" in result)
    out["semantic"] = (semantic, semantic)
    # verify_source_evidence refuses every case without a registered proof
    # or without receipts. Registered cases with receipts may go either way.
    surely = sum(1 for version, row in rows if not auto.registered(version, row["case"])
                 or "source_receipts" not in row)
    out["paired"] = (surely, len(rows) if surely == len(rows) else surely + sum(
        1 for version, row in rows if auto.registered(version, row["case"]) and "source_receipts" in row))
    broken = sum(1 for _, row in rows if not isinstance(row.get("operations"), dict)
                 or set(row["operations"]) != set(ROUTES) or not isinstance(row.get("native_sierra"), str))
    out["invalid"] = (broken, len(rows))
    unpaired = {(g.version, g.name) for g in items if g.kind in ("paired", "paired-v1")}
    invalid = {(g.version, g.name) for g in items if g.kind == "invalid"}
    counts = Counter()
    for version, row in rows:
        name = row["case"]
        if (version, name) in invalid:
            continue
        paired = (version, name) not in unpaired
        for route in ROUTES:
            report = row["operations"][route]
            sites = report["rows"]
            # Read the field itself, not the gate's helper. A paired proof accounts for all calls.
            proved = {i for i, _ in report["counted_calls"]["sites"]}
            uncovered = sum(1 for i, site in enumerate(sites) if site is not None and site[2] is None
                            and not (site[1] == gate.PAIRED_CALL and (paired or i in proved)))
            counts["operations"] += uncovered > 0
            producers = [i for i, site in enumerate(sites) if site and site[1] == math.SETTLED["producer"]]
            if not (paired and name == "bounded_guarantees" and producers == [10]):
                counts["word"] += len(producers)
            policy = (auto.route_policy(auto.SOURCE_OBLIGATIONS, name, route)
                      if paired and auto.registered(version, name) else None)
            scopes = set()
            if policy is None or json.dumps(policy) != json.dumps(report["obligations"]):
                closed = closed_by_default(report)
                scopes.update(scope for i, scope in report["obligations"] if (i, scope) not in closed)
            if any(site is not None and site[1] in ("array_new", "array_append", *math.ARRAY_READS,
                                                         *math.RELATIONS["hc-math/array-span/v1"])
                   for site in sites):
                scopes.add("array ownership")
            for scope in scopes:
                counts["premise:" + scope] += 1
    for kind in ("operations", "word"):
        out[kind] = (counts[kind], counts[kind])
    for kind in sorted(k for k in counts if k.startswith("premise:")):
        out[kind] = (counts[kind], counts[kind])
    return out


# The gate's reports about its policy views, before the list of open lines.
PREAMBLE = re.compile(r"Trust policy (off|on \(.*\)): \d+ open lines.*|Weaker typing policies on \(.*|"
                      r"View .+ \(.*\): \d+ open lines|Contract report .*|version \| scope \| .*|"
                      r"Caller requirement \S+ \((not counted|assumed by name)\): \d+ program routes rest on it|"
                      r"  [^/ ]+/[^/ ]+/(reference|native): statements \d+(,\d+)*|"
                      r"\S+ \| .+( \| \d+)+|total \| \|( \| \d+| \d+)( \| \d+)*")


def parse_gate(returncode, stdout, stderr):
    """Lines the gate printed, or raise ValueError if it aborted instead."""
    head = "Open coverage obligations\n"
    if returncode == 0 and "Coverage preflight passed" in stdout:
        return []
    # The gate first prints its views on stderr. Anything else before the list is an abort.
    lines = stderr.splitlines(keepends=True)
    while lines and PREAMBLE.fullmatch(lines[0].rstrip("\n")):
        lines.pop(0)
    stderr = "".join(lines)
    if returncode != 0 and stderr.startswith(head):
        return stderr[len(head):].rstrip("\n").split("\n")
    raise ValueError(f"gate aborted without a gap list: {(stderr or stdout).strip()[:500]}")


GATE_DRIVER = """import runpy, sys
from pathlib import Path
tools, current, legacy, coverage, checker = sys.argv[1:]
sys.path.insert(0, tools)
import check_automatic_coverage as auto
if current:
    auto.CURRENT = Path(current)
if legacy:
    auto.LEGACY = Path(legacy)
sys.argv = [tools + "/check_release_coverage.py", coverage, checker]
runpy.run_path(sys.argv[0], run_name="__main__")
"""


def run_gate(coverage, checker, current=None, legacy=None):
    """Run the real gate main in a fresh interpreter. Only the corpus paths are redirected."""
    proc = subprocess.run([sys.executable, "-I", "-c", GATE_DRIVER, str(TOOLS), str(current or ""),
                           str(legacy or ""), str(coverage), str(checker)],
                          capture_output=True, text=True, check=False)
    return parse_gate(proc.returncode, proc.stdout, proc.stderr)


def self_check(model, expected, gate_lines=None, unmatched=()):
    """Compare the model with independent readings.

    consistency: each structured gap classifies, from its text alone, to its own kind.
    recount: per-kind totals equal the report's direct reading (expected).
    attachment: every per-program gap names a row of the report.
    gate: when gate_lines is given, the exact printed lines and their kinds match.
    """
    labels = [norm(label(g)) for g in model]
    counts = Counter(labels)
    checks = []
    wrong = [g.text for g, k in zip(model, labels) if classify(g.text) != k]
    checks.append(dict(name="consistency", ok=not wrong, detail=f"{len(wrong)} mislabelled"))
    seen = {k for kinds in expected for k in kinds.split("+")}
    if any(k.startswith("premise:") for k in seen):
        # A premise kind the recount did not expect is a mismatch too.
        expected = dict(expected, **{k: (0, 0) for k in counts if k.startswith("premise:") and k not in seen})
    for kinds, (low, high) in expected.items():
        got = sum(counts[k] for k in kinds.split("+"))
        checks.append(dict(name=f"recount {kinds}", ok=low <= got <= high,
                           detail=f"tool {got}, report {low}" + (f"..{high}" if high != low else "")))
    checks.append(dict(name="attachment", ok=not unmatched, detail=f"{len(unmatched)} unmatched"))
    result = dict(gate_run=gate_lines is not None, tool_lines=len(model),
                  gate_lines=None if gate_lines is None else len(gate_lines), tool_kinds=kind_counts(labels)[0])
    if gate_lines is not None:
        theirs = kind_counts([classify(line) for line in gate_lines])[0]
        same = sorted(g.text for g in model) == sorted(gate_lines)
        checks.append(dict(name="gate", ok=same and theirs == result["tool_kinds"],
                           detail=f"tool {len(model)}, gate {len(gate_lines)}, identical lines {same}"))
        result["gate_kinds"] = theirs
    result.update(ok=all(c["ok"] for c in checks), checks=checks)
    return result


def returned_items(coverage, items):
    """The gaps that remain if a returned call counted, and the data of that view.

    The calls are removed here from the structured gaps. The printed lines must then
    equal the open lines that returned_calls.view derives from the gate's text."""
    views = returned_calls.view(coverage, [gap.text for gap in items])
    reports = {(version, row["case"], route): row["operations"][route]
               for version, profile in coverage["profiles"].items() for row in profile["cases"] for route in ROUTES}
    kept = []
    for gap in items:
        if gap.kind == "operations":
            report = reports[gap.version, gap.name, gap.route]
            # The gap does not contain the calls that the gate counts already.
            listed = len(report["returned_calls"]["sites"]) - len(returned_calls.counted(report))
            left = tuple((name, n - listed if name == gate.PAIRED_CALL else n) for name, n in gap.blockers)
            left = tuple((name, n) for name, n in left if n)
            if not left:
                continue
            gap = gap._replace(blockers=left, text=f"{gap.version}/{gap.name}/{gap.route}: "
                               f"{sum(n for _, n in left)} uncovered invocations across {len(left)} operation IDs")
        kept.append(gap)
    for version, data in views.items():
        auto.ensure([gap.text for gap in kept if gap.version == version] == data["open"],
                    f"{version}: the frontier and the view of returned calls differ")
    return kept, views


def report_rules(coverage):
    """Rules from the report's own covered sites. A name can have several, as in the gate."""
    rules = {}
    for profile in coverage["profiles"].values():
        for row in profile["cases"]:
            for report in (row.get("operations") or {}).values():
                for site in report.get("rows", []):
                    if site and site[2] is not None:
                        rules.setdefault(site[1], set()).add(site[2])
    return rules


def legacy_items(coverage, catalog, evidence):
    """The gap kinds a v1 report can express, through the same gate functions."""
    items = []
    for version, profile in coverage["profiles"].items():
        base = auto.LEGACY if version == "2.19.6" else auto.CURRENT
        for row in profile["cases"]:
            name = row["case"]
            program = json.loads((base / name / "program.sierra.json").read_bytes())
            auto.ensure((row["functions"], row["statements"]) ==
                        (len(program["funcs"]), len(program["statements"])), f"{name} scope differs")
            if untyped_v1(row):
                # The gate's own reading needs both routes' receipts, which v1 rows lack.
                items.append(gate.Gap("typing", version, name, None, (("typing", 0),),
                                      f"{version}/{name}: incomplete typing"))
            try:
                missing, _ = gate.paired_gap_items(version, base, row)
            except KeyError as exc:
                # The gate would raise here. Keep the obligation, under its own kind.
                missing = [gate.Gap("paired-v1", version, name, None, (("paired source proof", 0),),
                                    f"{version}/{name}: unevaluable paired source proof (v1 report lacks {exc})")]
            items.extend(missing)
    items.extend(gate.bridge_gap_items(catalog, evidence))
    return items


def paired_relief_map(coverage, items):
    """Rows of unpaired programs with a valid operation report, mapped to their relief."""
    unpaired = {(g.version, g.name) for g in items if g.kind == "paired"}
    invalid = {(g.version, g.name) for g in items if g.kind == "invalid"}
    relief = {}
    for version, profile in coverage["profiles"].items():
        for row in profile["cases"]:
            key = (version, row["case"])
            if key not in unpaired or key in invalid:
                continue
            for route in ROUTES:
                relieved = gate.paired_relief(version, row["case"], route, row["operations"][route])
                relief[(version, row["case"], route)] = relief_ids(version, row["case"], route, relieved)
    return relief


def run(args):
    raw = args.coverage.read_bytes()
    coverage = json.loads(raw)
    if args.current_corpus:
        auto.CURRENT = args.current_corpus.resolve()
    if args.legacy_corpus:
        auto.LEGACY = args.legacy_corpus.resolve()
    catalog = json.loads(math.CATALOG.read_bytes())
    fmt = coverage.get("format")
    auto.ensure(fmt in (V1, V2) and coverage.get("mode") == "metered", f"unsupported report format {fmt}")
    notes = []
    rules = None
    if fmt == V2 and args.rules == "lean":
        # Exactly as the gate: rebuild the evidence from the live inventory.
        inventory = math.lean_inventory()
        evidence = math.report(catalog, inventory)
        math.check_snapshot(evidence, math.REPORT.read_text())
        rules = math.site_rules(inventory)
    else:
        evidence = json.loads(math.REPORT.read_bytes())
        notes.append("bridges read from the committed snapshot docs/spec/mathematical-operations-coverage.json. "
                     "The gate rebuilds it from the live Lean inventory and aborts unless they are byte-identical.")
    for version in coverage["profiles"]:
        base = auto.LEGACY if version == "2.19.6" else auto.CURRENT
        auto.pinned(version, base)
    universe = [(version, row["case"], route) for version, profile in coverage["profiles"].items()
                for row in profile["cases"] for route in ROUTES]
    tally = []
    relief = {}
    gate_lines = None
    if fmt == V1:
        items = legacy_items(coverage, catalog, evidence)
        unevaluated = list(V1_UNEVALUATED)
        notes.append("v1 report: the gate rejects it at its header check and cannot be run. Only typing, "
                     "paired source proof and bridges are evaluated, through the gate's per-row helpers. "
                     "Rows clean is an upper bound and the greedy order covers only these blockers.")
        legacy = sum(g.kind == "paired-v1" for g in items)
        if legacy:
            notes.append(f"{legacy} paired-proof obligation(s) are listed as 'unevaluable': the gate would "
                         "raise on these v1 rows instead of printing a line.")
    else:
        unevaluated = []
        if rules is None:
            rules = report_rules(coverage)
            notes.append("rules derived from the report's covered sites, not the Lean inventory.")
        items = gate.gap_items(coverage, catalog, evidence, rules, tally=tally)
        relief = paired_relief_map(coverage, items)
        if args.no_replay:
            unevaluated.append("replay")
            notes.append("replay not evaluated (--no-replay).")
        else:
            try:
                items.extend(gate.replay_gap_items(coverage, args.work or args.coverage.parent))
            except (KeyError, TypeError, ValueError, OSError) as exc:
                unevaluated.append("replay")
                notes.append(f"replay not evaluated ({type(exc).__name__}: {exc}); the gate would abort here.")
        if args.checker:
            gate_lines = run_gate(args.coverage, args.checker, args.current_corpus and auto.CURRENT,
                                  args.legacy_corpus and auto.LEGACY)
            if "replay" in unevaluated or args.work:
                gate_lines = [line for line in gate_lines if classify(line) != "replay"]
                notes.append("replay lines excluded from the gate comparison.")
            # A failed runtime contract check belongs to no program row and is not ranked.
            failed = [line for line in gate_lines if classify(line) == "qualification"]
            gate_lines = [line for line in gate_lines if classify(line) != "qualification"]
            notes.extend(f"the gate also blocks on: {line}" for line in failed)
    if gate_lines is None:
        notes.append("the release gate itself was not run (that needs --checker and a v2 report). The "
                     "self-check recounts typing and bridge lines from the report"
                     + ("" if fmt == V1 else "; semantic typing, operation, premise and word lines exactly; "
                        "paired proof and invalid operation lines within bounds; replay not recounted")
                     + ". It also classifies every line from its text.")
    calls = frozenset(evidence["disjoint_groups"]["uncovered_whole_program_calls"])
    result = analyse(universe, items, tally, relief, calls)
    if getattr(args, "show_returned_calls", False):
        auto.ensure(fmt == V2, "a v1 report has no evidence for returned calls")
        kept, views = returned_items(coverage, items)
        again = analyse(universe, kept, tally, relief, calls)
        auto.ensure(again["headline"]["rows_clean"] == result["headline"]["rows_clean"]
                    + sum(data["rows"]["clean_in_view"] - data["rows"]["clean"] for data in views.values()),
                    "clean rows differ between the frontier and the view of returned calls")
        result["returned_calls"] = dict(counted=False, views=views, diagnostic_lines=len(kept),
                                        rows_clean=again["headline"]["rows_clean"], greedy=again["greedy"],
                                        discharged=again["discharged"])
    kinds, categories = kind_counts([norm(label(g)) for g in items])
    result["headline"].update(diagnostic_lines=len(items), kinds=kinds, categories=categories)
    result["self_check"] = self_check(items, recount(coverage, catalog, evidence, fmt, items), gate_lines,
                                      result["unmatched"])
    result["source"] = dict(report=str(args.coverage), format=fmt, report_sha256=sha256(raw).hexdigest(),
                            checker_sha256=coverage.get("checker_sha256"),
                            corpora={"2.19.6": str(auto.LEGACY), "2.22.0": str(auto.CURRENT)},
                            unevaluated=unevaluated, notes=notes)
    return result


NUMERIC = {"rows blocked", "instances", "invocations", "lines", "finished if proved", "finished",
           "rows clean", "count", "blockers", "still blocked", "after step"}


def table(header, rows):
    out = ["| " + " | ".join(header) + " |",
           "| " + " | ".join("---:" if h.startswith("#") or h in NUMERIC else "---" for h in header) + " |"]
    out += ["| " + " | ".join(str(c) for c in row) + " |" for row in rows]
    return out


def human(result):
    src, head, check = result["source"], result["headline"], result["self_check"]
    cov = head["operation_coverage"]
    gate_text = (f"release gate run, {check['gate_lines']} lines" if check["gate_run"]
                 else "release gate not run; recounts and classification only")
    out = ["# Obligation frontier", "",
           f"- Report: `{src['report']}` ({src['format']}, sha256 `{src['report_sha256'][:16]}`)",
           f"- Report checker sha256: `{(src['checker_sha256'] or '')[:16]}`",
           f"- Unevaluated gap kinds: {', '.join(src['unevaluated']) or 'none'}"]
    out += [f"- Note: {n}" for n in src["notes"]]
    if result["unmatched"]:
        out += [f"- WARNING: {len(result['unmatched'])} per-program gap(s) match no report row and block nothing:"]
        out += [f"  - `{t}`" for t in result["unmatched"]]
    out += ["", "## Headline", "",
            f"- Rows fully clean: {head['rows_clean']} / {head['rows_total']}"
            + (" (upper bound)" if src["unevaluated"] else ""),
            "- Invocation-weighted operation coverage: "
            + (f"{cov:.2%} ({head['invocation_sites'] - head['invocations_uncovered']} / "
               f"{head['invocation_sites']} invocations over {head['operation_routes']} routes)"
               if cov is not None else "not available"),
            f"- Diagnostic lines (tool): {head['diagnostic_lines']}",
            f"- Self-check: {'PASS' if check['ok'] else 'FAIL'} ({gate_text})", ""]
    out += table(["check", "result", "detail"],
                 [(c["name"], "pass" if c["ok"] else "FAIL", c["detail"]) for c in check["checks"]]) + [""]
    out += table(["category", "count"], head["categories"].items()) + [""]
    out += table(["kind", "count"], head["kinds"].items()) + [""]
    out += ["Distinct blockers by kind. Operation IDs and premise scopes are shared across programs and "
            "both versions; for scopes this is a planning assumption, since the gate discharges them only per "
            "program through an exact paired SOURCE_OBLIGATIONS policy. Whole-program call IDs are never shared: "
            "function_call sites belong to the program's paired proof. Every other kind is one obligation per "
            "program instance. Paired-proof credit assumes the proof verifies against its receipts.", ""]
    out += table(["kind", "blockers"], head["blockers_by_kind"].items()) + [""]
    out += ["## Shared blockers", "",
            "The operation IDs and premise scopes from the blocker table below, listed apart. Each is one "
            "proof for every program and both versions. Scopes carry no invocation count: their lines name "
            "statements, not invocations.", ""]
    for title, prefix in (("Premise scopes", "scope:"), ("Operation IDs", "op:")):
        shared = [b for b in result["blockers"] if b["blocker"].startswith(prefix)]
        out += [f"### {title} ({len(shared)})", ""]
        out += table(["blocker", "rows blocked", "instances", "invocations", "finished if proved"],
                     [(b["blocker"], b["rows_blocked"], b["instances"], b["invocations"],
                       b["rows_finished_if_proved"]) for b in shared]) + [""]
    out += ["## Blockers", "",
            "Rows are version/program/route. Instances count version/program pairs. Finished if proved "
            "counts the rows this blocker would finish alone, including what a paired proof also clears.", ""]
    out += table(["blocker", "kind", "rows blocked", "instances", "invocations", "lines", "finished if proved",
                  "also clears"],
                 [(b["blocker"] + (" (global)" if b["global_only"] else ""), b["kind"], b["rows_blocked"],
                   b["instances"], b["invocations"], b["lines"], b["rows_finished_if_proved"],
                   ", ".join(b["also_clears"])) for b in result["blockers"]])
    out += ["", "## Greedy order", "",
            "Each step proves the blocker that finishes the most rows given the earlier steps. Ties go to "
            "rows still blocked, then invocations still uncovered, then name.", ""]
    out += table(["#", "blocker", "finished", "rows clean", "still blocked"],
                 [(g["step"], g["blocker"], g["rows_finished"], g["rows_clean"], g["rows_still_blocked"])
                  for g in result["greedy"]])
    if result["discharged"]:
        out += ["", "Cleared by earlier picks, so never chosen:", ""]
        out += table(["blocker", "after step"], [(d["blocker"], d["after_step"]) for d in result["discharged"]])
    if "returned_calls" in result:
        data = result["returned_calls"]
        out += ["", "## If the other returned direct calls counted (they do not)", "", "```",
                returned_calls.display(data["views"]), "```", "",
                f"Diagnostic lines {data['diagnostic_lines']}, rows clean {data['rows_clean']}. Greedy order:", ""]
        out += table(["#", "blocker", "finished", "rows clean", "still blocked"],
                     [(g["step"], g["blocker"], g["rows_finished"], g["rows_clean"], g["rows_still_blocked"])
                      for g in data["greedy"]])
    return "\n".join(out) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("coverage", type=Path, help="metered-coverage.json")
    parser.add_argument("--json", action="store_true", help="emit JSON instead of tables")
    parser.add_argument("--checker", type=Path, help="hc-check binary: also run the real gate for the self-check")
    parser.add_argument("--rules", choices=["lean", "report"], default="lean",
                        help="operation rules from the Lean inventory (as the gate) or the report's own sites")
    parser.add_argument("--work", type=Path, help="make conform output for replay (default: report directory)")
    parser.add_argument("--no-replay", action="store_true", help="skip replay gaps")
    parser.add_argument("--current-corpus", type=Path,
                        help="pinned 2.22.0 corpus (default build/targets/2.22.0/corpus)")
    parser.add_argument("--legacy-corpus", type=Path, help="pinned 2.19.6 corpus (default conformance/corpus)")
    parser.add_argument("--show-returned-calls", action="store_true",
                        help="also rank the blockers if returned direct calls counted (default: off)")
    args = parser.parse_args()
    result = run(args)
    if args.json:
        print(json.dumps(result, indent=2))
    else:
        sys.stdout.write(human(result))
    if not result["self_check"]["ok"]:
        failed = [f"{c['name']}: {c['detail']}" for c in result["self_check"]["checks"] if not c["ok"]]
        raise SystemExit("self-check failed: " + "; ".join(failed))


if __name__ == "__main__":
    try:
        main()
    except (KeyError, IndexError, TypeError, ValueError, OSError) as exc:
        raise SystemExit(f"Invalid coverage evidence ({exc})") from None
