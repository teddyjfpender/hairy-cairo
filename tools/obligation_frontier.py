"""Rank the proof obligations that keep release coverage rows from being clean.

Reads an existing metered coverage report and reuses the gap functions of
tools/check_release_coverage.py, so every diagnostic here is one the gate
prints. A row is one version, program and route. A per-program gap (typing,
paired source proof, invalid operation report, replay) blocks both routes of
that program. Blockers are individual operation IDs, premise scopes and the
remaining gap kinds. Missing bridges are global and block no row.

The aggregate checks that make the gate abort (pinned floors, obligation
hashes, summary equality) are skipped unless --checker is given. Then the full
gate runs as well and the self-check compares against its exact output.
This is a planning aid. It certifies nothing.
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

auto = gate.auto
math = gate.math
ROUTES = gate.ROUTES
V1 = "hc-automatic-coverage/v1"
V2 = "hc-automatic-coverage/v2"
# Gap kinds a v1 report cannot express. Rows clean is then only an upper bound.
V1_UNEVALUATED = ["semantic", "operations", "premise", "word", "invalid", "replay"]

# An independent reading of the printed lines. The paired and invalid
# patterns come first because their exception text is free-form.
ROUTE = r"/(reference|native): "
PATTERNS = [
    ("paired", re.compile(r": missing paired source proof \(.*\)$", re.S)),
    ("invalid", re.compile(r": invalid operation coverage \(.*\)$", re.S)),
    ("typing", re.compile(r": incomplete typing$")),
    ("semantic", re.compile(ROUTE + r"unproved whole-program semantic typing$")),
    ("word", re.compile(ROUTE + r"unresolved word settlement at statement \d+$")),
    ("operations", re.compile(ROUTE + r"\d+ uncovered invocations across \d+ operation IDs$")),
    ("premise", re.compile(ROUTE + r"unproved (?P<scope>.+) at statements \d+(,\d+)*$")),
    ("bridge", re.compile(r"^[^/ ]+: missing bridge$")),
    ("replay", re.compile(r": (unresolved [a-z_]+|missing complete native replay|"
                          r"native replay differs from metered evidence)$")),
]
# Roll-up used by the PR summaries of production-preflight.
CATEGORIES = {
    "operations": "uncovered invocation groups", "premise:allocation": "allocation",
    "premise:array ownership": "array ownership", "premise:range_check": "range checks",
    "semantic": "whole-program semantic typing", "premise:gas_metadata": "gas metadata",
    "paired": "missing paired source proofs", "typing": "incomplete typing", "bridge": "missing bridges",
}
CATEGORY_ORDER = list(CATEGORIES.values()) + ["other"]


def classify(line):
    """Kind label of a printed gate line, from its text alone."""
    for kind, pattern in PATTERNS:
        match = pattern.search(line)
        if match:
            return "premise:" + match["scope"] if kind == "premise" else kind
    raise ValueError(f"unclassified gate line: {line}")


def label(gap):
    """Kind label of a structured gap. Must agree with classify(gap.text)."""
    if gap.kind == "premise":
        return gap.blockers[0][0]  # "scope:<scope>"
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


def attach(gap, universe):
    """Rows a gap blocks: its route, both routes of its program, or none (global)."""
    if gap.version is None:
        return []
    name = gap.name
    if gap.kind == "replay" and name.startswith("corpus/"):
        name = name[len("corpus/"):]
    routes = [gap.route] if gap.route is not None else ROUTES
    return [row for row in ((gap.version, name, r) for r in routes) if row in universe]


def analyse(universe, gaps, tally=None):
    """Build the row x blocker incidence, blocker statistics and the greedy order.

    universe lists every (version, program, route) row. tally lists
    (version, program, route, sites, uncovered) for each valid operation report.
    """
    universe = list(universe)
    members = set(universe)
    blocks = {row: set() for row in universe}
    stats = {}
    for gap in gaps:
        rows = attach(gap, members)
        for blocker, invocations in gap.blockers:
            entry = stats.setdefault(blocker, dict(blocker=blocker, kind=gap.kind, rows=set(), invocations=0,
                                                   lines=0, global_=False))
            entry["invocations"] += invocations
            entry["lines"] += 1
            entry["rows"].update(rows)
            entry["global_"] = entry["global_"] or not rows
            for row in rows:
                blocks[row].add(blocker)
    only = Counter(next(iter(bs)) for bs in blocks.values() if len(bs) == 1)
    blockers = []
    for name, entry in stats.items():
        blockers.append(dict(blocker=name, kind=entry["kind"], rows_blocked=len(entry["rows"]),
                             invocations=entry["invocations"], lines=entry["lines"],
                             rows_finished_if_proved=only[name], global_only=not entry["rows"]))
    blockers.sort(key=lambda b: (-b["rows_blocked"], -b["rows_finished_if_proved"], -b["invocations"],
                                 b["blocker"]))
    clean = sum(1 for bs in blocks.values() if not bs)
    greedy = rank(blocks, {b["blocker"]: b for b in blockers}, clean)
    sites = sum(t[3] for t in tally or [])
    uncovered = sum(t[4] for t in tally or [])
    headline = dict(rows_total=len(universe), rows_clean=clean,
                    operation_routes=len(tally or []), invocation_sites=sites, invocations_uncovered=uncovered,
                    operation_coverage=round((sites - uncovered) / sites, 6) if sites else None)
    return dict(headline=headline, blockers=blockers, greedy=greedy,
                rows=[dict(row="/".join(row), blockers=sorted(blocks[row])) for row in universe])


def rank(blocks, stats, clean):
    """Greedy cover: pick the blocker that finishes most rows given earlier picks.

    Ties go to more rows blocked, then more invocations, then the name.
    """
    remaining = {row: set(bs) for row, bs in blocks.items()}
    candidates = set(stats)
    order = []
    while candidates:
        only = Counter(next(iter(bs)) for bs in remaining.values() if len(bs) == 1)
        best = min(candidates, key=lambda b: (-only[b], -stats[b]["rows_blocked"], -stats[b]["invocations"], b))
        candidates.remove(best)
        for bs in remaining.values():
            bs.discard(best)
        clean += only[best]
        order.append(dict(step=len(order) + 1, blocker=best, rows_finished=only[best], rows_clean=clean))
    return order


def self_check(model, reference):
    """Totals and per-kind counts of the model against the gate's printed lines."""
    ours = kind_counts([norm(label(g)) for g in model])
    theirs = kind_counts([classify(line) for line in reference])
    same_lines = sorted(g.text for g in model) == sorted(reference)
    ok = len(model) == len(reference) and ours == theirs and same_lines
    return dict(ok=ok, tool_lines=len(model), gate_lines=len(reference), same_lines=same_lines,
                tool_kinds=ours[0], gate_kinds=theirs[0])


def report_rules(coverage):
    """Rules from the report's own covered sites. Each name must map to one rule."""
    rules = {}
    for profile in coverage["profiles"].values():
        for row in profile["cases"]:
            for report in (row.get("operations") or {}).values():
                for site in report.get("rows", []):
                    if site and site[2] is not None:
                        auto.ensure(rules.setdefault(site[1], site[2]) == site[2],
                                    f"{site[1]} has more than one rule in the report")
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
            items.extend(gate.typing_gap_items(version, row))
            try:
                missing, _ = gate.paired_gap_items(version, base, row)
            except KeyError as exc:
                # A v1 row cannot carry the operation reports a paired proof needs.
                missing = [gate.Gap("paired", version, name, None, (("paired source proof", 0),),
                                    f"{version}/{name}: missing paired source proof (v1 report lacks {exc})")]
            items.extend(missing)
    items.extend(gate.bridge_gap_items(catalog, evidence))
    return items


def run(args):
    raw = args.coverage.read_bytes()
    coverage = json.loads(raw)
    if args.current_corpus:
        auto.CURRENT = args.current_corpus.resolve()
    if args.legacy_corpus:
        auto.LEGACY = args.legacy_corpus.resolve()
    catalog = json.loads(math.CATALOG.read_bytes())
    # check_snapshot requires the live Lean inventory to equal this file byte for byte.
    evidence = json.loads(math.REPORT.read_bytes())
    fmt = coverage.get("format")
    auto.ensure(fmt in (V1, V2) and coverage.get("mode") == "metered", f"unsupported report format {fmt}")
    for version in coverage["profiles"]:
        base = auto.LEGACY if version == "2.19.6" else auto.CURRENT
        auto.pinned(version, base)
    universe = [(version, row["case"], route) for version, profile in coverage["profiles"].items()
                for row in profile["cases"] for route in ROUTES]
    notes = []
    tally = []
    if fmt == V1:
        items = legacy_items(coverage, catalog, evidence)
        reference = [g.text for g in items]
        unevaluated = V1_UNEVALUATED
        notes.append("v1 report: the gate rejects it at its header check, so the comparison is with the "
                     "gate's per-row helpers for typing, paired source proof and bridges only. Semantic "
                     "typing, operations, premises, word settlement and replay are not evaluated, so "
                     "rows clean is an upper bound and the greedy order covers only these blockers.")
        legacy = sum("v1 report lacks" in g.text for g in items)
        if legacy:
            notes.append(f"{legacy} paired-proof line(s) record a v1 KeyError the gate would raise instead.")
    else:
        unevaluated = []
        rules = auto.operation_rules() if args.rules == "lean" else report_rules(coverage)
        items = gate.gap_items(coverage, catalog, evidence, rules, tally=tally)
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
            reference = gate.gaps(coverage, catalog, evidence, args.checker, rules)
            if "replay" not in unevaluated:
                reference += gate.replay_gaps(coverage, args.work or args.coverage.parent)
            notes.append("self-check against the full gate, including its aggregate checks.")
        else:
            reference = [g.text for g in gate.gap_items(coverage, catalog, evidence, rules)]
            if "replay" not in unevaluated:
                reference += gate.replay_gaps(coverage, args.work or args.coverage.parent)
            notes.append("self-check against the gate's gap functions with its aggregate checks skipped; "
                         "pass --checker to run the full gate.")
        if args.rules == "report":
            notes.append("rules derived from the report's covered sites, not the Lean inventory.")
    result = analyse(universe, items, tally)
    kinds, categories = kind_counts([norm(label(g)) for g in items])
    result["headline"].update(diagnostic_lines=len(items), kinds=kinds, categories=categories)
    result["self_check"] = self_check(items, reference)
    result["source"] = dict(report=str(args.coverage), format=fmt, report_sha256=sha256(raw).hexdigest(),
                            checker_sha256=coverage.get("checker_sha256"),
                            corpora={"2.19.6": str(auto.LEGACY), "2.22.0": str(auto.CURRENT)},
                            unevaluated=unevaluated, notes=notes)
    return result


def table(header, rows):
    out = ["| " + " | ".join(header) + " |",
           "| " + " | ".join("---:" if h.startswith("#") or h in NUMERIC else "---" for h in header) + " |"]
    out += ["| " + " | ".join(str(c) for c in row) + " |" for row in rows]
    return out


NUMERIC = {"rows blocked", "invocations", "lines", "finished if proved", "finished", "rows clean", "count"}


def human(result):
    src, head, check = result["source"], result["headline"], result["self_check"]
    cov = head["operation_coverage"]
    out = ["# Obligation frontier", "",
           f"- Report: `{src['report']}` ({src['format']}, sha256 `{src['report_sha256'][:16]}`)",
           f"- Report checker sha256: `{(src['checker_sha256'] or '')[:16]}`",
           f"- Unevaluated gap kinds: {', '.join(src['unevaluated']) or 'none'}"]
    out += [f"- Note: {n}" for n in src["notes"]]
    out += ["", "## Headline", "",
            f"- Rows fully clean: {head['rows_clean']} / {head['rows_total']}"
            + (" (upper bound)" if src["unevaluated"] else ""),
            "- Invocation-weighted operation coverage: "
            + (f"{cov:.2%} ({head['invocation_sites'] - head['invocations_uncovered']} / "
               f"{head['invocation_sites']} invocations over {head['operation_routes']} routes)"
               if cov is not None else "not available"),
            f"- Diagnostic lines: {head['diagnostic_lines']}",
            f"- Self-check: {'PASS' if check['ok'] else 'FAIL'} "
            f"(tool {check['tool_lines']} lines, gate {check['gate_lines']} lines)", ""]
    out += table(["category", "count"], head["categories"].items()) + [""]
    out += table(["kind", "count"], head["kinds"].items()) + [""]
    out += ["## Blockers", "",
            "Rows are version/program/route. Finished if proved counts rows where this is the only blocker.", ""]
    out += table(["blocker", "kind", "rows blocked", "invocations", "lines", "finished if proved"],
                 [(b["blocker"] + (" (global)" if b["global_only"] else ""), b["kind"], b["rows_blocked"],
                   b["invocations"], b["lines"], b["rows_finished_if_proved"]) for b in result["blockers"]])
    out += ["", "## Greedy order", "",
            "Each step proves the blocker that finishes the most rows given the earlier steps.", ""]
    out += table(["#", "blocker", "finished", "rows clean"],
                 [(g["step"], g["blocker"], g["rows_finished"], g["rows_clean"]) for g in result["greedy"]])
    return "\n".join(out) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("coverage", type=Path, help="metered-coverage.json")
    parser.add_argument("--json", action="store_true", help="emit JSON instead of tables")
    parser.add_argument("--checker", type=Path, help="hc-check binary: also run the full gate for the self-check")
    parser.add_argument("--rules", choices=["lean", "report"], default="lean",
                        help="operation rules from the Lean inventory (as the gate) or the report's own sites")
    parser.add_argument("--work", type=Path, help="make conform output for replay (default: report directory)")
    parser.add_argument("--no-replay", action="store_true", help="skip replay gaps")
    parser.add_argument("--current-corpus", type=Path,
                        help="pinned 2.22.0 corpus (default build/targets/2.22.0/corpus)")
    parser.add_argument("--legacy-corpus", type=Path, help="pinned 2.19.6 corpus (default conformance/corpus)")
    args = parser.parse_args()
    result = run(args)
    if args.json:
        print(json.dumps(result, indent=2))
    else:
        sys.stdout.write(human(result))
    if not result["self_check"]["ok"]:
        check = result["self_check"]
        raise SystemExit(f"self-check failed: tool {check['tool_lines']} lines {check['tool_kinds']}, "
                         f"gate {check['gate_lines']} lines {check['gate_kinds']}")


if __name__ == "__main__":
    try:
        main()
    except (KeyError, IndexError, TypeError, ValueError, OSError) as exc:
        raise SystemExit(f"Invalid coverage evidence ({exc})") from None
