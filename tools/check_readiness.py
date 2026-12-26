"""Reconcile evidence from one conformance run, with an optional strict corpus gate.

A passing regression floor permits known differences. This report enumerates
them for the exact programs tested. It is neither a certificate nor a claim of
production readiness.
"""
from __future__ import annotations

import argparse
from collections import Counter
from contextlib import redirect_stderr
import io
import json
from pathlib import Path
import sys
import tempfile

TOOLS = Path(__file__).resolve().parent
PORTFOLIO = TOOLS.parent / "bench/portfolio"
sys.path[:0] = [str(TOOLS), str(PORTFOLIO)]
from _common import sha256_file, UPSTREAM_VERSION  # noqa: E402
import check_budgets  # noqa: E402
from release_corpus import PROFILE  # noqa: E402
from check_native import CORPUS, ROOT, LOOPS, MODES, canonical, check_floor  # noqa: E402
from check_optimized import QUICK, renumbered  # noqa: E402
import gas  # noqa: E402
import proof_gaps  # noqa: E402
import native_evidence  # noqa: E402
from sierra_diff import first_differences  # noqa: E402

EVIDENCE = ("native", "proof-gaps", "gas", "transitions", "optimized")
POLICIES = {
    "complete": ("pinned_partial", "native_partial", "optimized_partial"),
    "gas": ("spend_or_probe", "transition_outcome", "transition_counter", "transition_position"),
    "sierra": ("sierra_difference",),
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def checked_proofs(data, corpus=CORPUS):
    """Recompute positions, labels and counts against the pinned bytes."""
    floor = proof_gaps.report(corpus.parent)
    require(data["basis"] == "checked-certificates", "expected checked proofs, got a regression floor")
    for key in ("format", "inputs", "program_count", "statements"):
        require(data[key] == floor[key], f"incorrect proof {key}")
    require(data["programs"].keys() == floor["programs"].keys(), "incomplete pinned inventory")
    expected = {name for name, row in data["programs"].items() if not row["unproved"]}
    require(expected == data["receipts"].keys(), "missing or unexpected strict receipt")
    counts = Counter()
    complete = 0
    for name, row in data["programs"].items():
        pinned = floor["programs"][name]
        indices = [g["index"] for g in row["unproved"]]
        require(set(indices) <= {g["index"] for g in pinned["unproved"]}, f"{name}: lost proof")
        sierra = (corpus / name / "program.sierra.json").read_bytes()
        require(row == proof_gaps.describe(sierra, pinned["sha256"], indices), f"{name}: stale proof details")
        counts.update(g["operation"] for g in row["unproved"])
        complete += not indices
        if not indices:
            receipt = data["receipts"][name]
            require(receipt["scope"] == "complete" and receipt["kernel"] is True and receipt["mode"] == "metered"
                    and receipt["format"] == "hc-check/sierra-casm/v1"
                    and receipt["sierra_sha256"] == pinned["sha256"], f"{name}: inconsistent receipt")
            scopes = receipt["proof_scopes"]
            require(isinstance(scopes, dict) and all(type(n) is int and n > 0 for n in scopes.values()),
                    f"{name}: invalid receipt scopes")
    missing = sum(counts.values())
    require(data["complete"] == complete and data["unproved"] == missing
            and data["proved"] == data["statements"] - missing
            and data["by_operation"] == dict(counts), "proof totals disagree")


def check_transition(name, result, native):
    require(result["sierra_sha256"] == native["reference_sha256"]
            and result["native_sierra_sha256"] == native["native_sha256"],
            f"{name}: gas transition uses different Sierra")
    boundaries = [result[side] for side in ("native", "reference")]
    require(all(type(x) is int and 0 <= x <= check_budgets.GAS for x in boundaries),
            f"{name}: invalid transition")
    expected = check_budgets.probe_budgets(name, UPSTREAM_VERSION, boundaries)
    require(result["budgets"] == expected and all(type(b) is int for b in result["budgets"]),
            f"{name}: incomplete transition probes")
    observations = result.get("observations")
    require(isinstance(observations, list) and len(observations) == len(expected),
            f"{name}: missing observations")
    sample, = native["samples"]
    require(sample["inputs"] == [] and sample["status"] in ("success", "panic"),
            f"{name}: missing ordinary result")
    primary = [sample["status"], sample["values"]]
    changes = {"changed_status_or_values": [], "changed_gas": []}
    for budget, obs in zip(expected, observations, strict=True):
        require(type(obs["budget"]) is int and obs["budget"] == budget,
                f"{name}: wrong observation budget")
        for side in ("native", "reference"):
            outcome = obs[side]
            require(isinstance(outcome, list) and len(outcome) == 3,
                    f"{name}: malformed {side} measurement")
            status, values, used = outcome
            if status == "entry-refusal":
                require(values == [] and used is None, f"{name}: malformed entry refusal")
            else:
                require(status in ("success", "panic") and isinstance(values, list)
                        and all(type(v) is str and v.isascii() and v.isdecimal() for v in values)
                        and type(used) is int and 0 <= used <= budget, f"{name}: invalid {side} result")
            if name == check_budgets.SERDE and UPSTREAM_VERSION == "2.22.0":
                check_budgets.check_serde(budget, outcome)
            # No monotonicity assumption. Require only the advertised adjacent edge.
            if budget in (result[side] - 1, result[side]):
                require((outcome[:2] == primary) == (budget == result[side]),
                        f"{name}: unwitnessed {side} transition at {budget}")
        if obs["native"][:2] != obs["reference"][:2]:
            changes["changed_status_or_values"].append(budget)
        if obs["native"][2] != obs["reference"][2]:
            changes["changed_gas"].append(budget)
    for key, actual in changes.items():
        require(result[key] == actual and all(type(b) is int for b in result[key]),
                f"{name}: inconsistent {key} probes")


def native_case(row, source, reference, work, mode, target=UPSTREAM_VERSION):
    require(row["upstream"] == target, f"{source}: wrong reference compiler")
    require(row["source_sha256"] == sha256_file(source), f"{source}: stale source")
    if row["status"] == "both_reject":
        expected = native_evidence.refusal(source, mode)
        require(row.get("refusal") == expected, f"{source}: missing or wrong negative evidence")
        return {"status": "both_reject", "source_sha256": row["source_sha256"], "refusal": expected}
    require(row["status"] == "pass", f"{source}: missing successful run")
    for key, path in [("native", work / "native.json"), ("reference", reference),
                      ("certificate", work / "local0.cert"), ("certificate", work / "local1.cert")]:
        require(row[f"{key}_sha256"] == sha256_file(path), f"{source}: stale {key}")
    native = json.loads((work / "native.json").read_bytes())
    upstream = json.loads(reference.read_bytes())
    cert = json.loads((work / "local0.cert").read_bytes())
    left = canonical(native, True, keep_names=True)
    right = canonical(upstream, True, keep_names=True)
    same = left == right
    diff = first_differences(left, right, source, native_evidence.bind_lir(work, target, mode))
    require(row.get("first_differences", {}) == diff, f"{source}: stale Sierra differences")
    exact = row["native_sha256"] == row["reference_sha256"]
    require(row["exact"] is exact, f"{source}: wrong byte comparison")
    require(row["renumbered"] is same, f"{source}: wrong front-end comparison")
    missing = [i for i, s in enumerate(cert["statements"]) if s["impl"] == "uncertified"]
    scope = "partial" if missing else "complete"
    require(len(native["statements"]) == len(cert["statements"]) and row["scope"] == cert["scope"] == scope,
            f"{source}: wrong native proof scope")
    evidence = native_evidence.lowering(work, target, mode) if not missing else None
    require(row.get("evidence") == evidence, f"{source}: invalid native lowering evidence")
    return {"status": "pass", "scope": scope, "missing": missing, "sierra_match": same,
            "byte_match": exact, "first_differences": diff, "evidence": evidence,
            "source_sha256": row["source_sha256"], "native_sha256": row["native_sha256"],
            "reference_sha256": row["reference_sha256"], "reference_renumbered_sha256": renumbered(upstream),
            "certificate_sha256": row["certificate_sha256"],
            "samples": len(row["samples"]), "same_resources": all(s["same_resources"] for s in row["samples"])}


def optimized_cases(rows, programs):
    expected = {f"{mode}/{name}" for mode in ("native", "upstream") for name in set(LOOPS) | QUICK}
    require(rows.keys() == expected, "unexpected optimized replay inventory")
    partial = []
    for key, row in rows.items():
        side, name = key.split("/")
        program = programs[("o1/" if name in LOOPS else "corpus/") + name]["unmetered"]
        require(row["format"] == "hc-offchain/v1" and row["gas"] is False, f"{key}: wrong bundle mode")
        if side == "native":
            same = row["sierra_sha256"] == program["native_sha256"]
        else:
            same = row["renumbered_sha256"] == program["reference_renumbered_sha256"]
        require(same, f"{key}: replay references different Sierra")
        if side == "native":
            require(row["lowering"]["base"] == program["scope"], f"{key}: inconsistent lowering scope")
        require("base" in row["lowering"] and set(row["lowering"].values()) <= {"partial", "complete"},
                f"{key}: malformed lowering scope")
        if "partial" in row["lowering"].values():
            partial.append(key)
    return sorted(partial)


def reconcile(folder):
    paths = {key: folder / f"{key}.json" for key in EVIDENCE}
    hashes = {p.name: sha256_file(p) for p in paths.values()}
    docs = {key: json.loads(p.read_bytes()) for key, p in paths.items()}
    native, proofs, spend, edges, optimized = (docs[key] for key in EVIDENCE)
    checked_proofs(proofs)
    sources = {"corpus/" + f.parent.name: f for f in CORPUS.glob("*/program.cairo")}
    sources.update({"o1/" + name: ROOT / f"bench/o1/workloads/{name}.cairo" for name in LOOPS})
    check_floor(native, json.loads((ROOT / "conformance/native-floor.json").read_bytes()), sources)
    with redirect_stderr(io.StringIO()):
        require(gas.summarize(native) == spend, "gas spend disagrees with native runs")
    require(edges.keys() == spend.keys(), "different gas and transition cases")
    gas.check_floor(spend, json.loads((PROFILE / "gas.json").read_bytes()))
    check_budgets.check_floor(edges, json.loads((PROFILE / "transitions.json").read_bytes()))
    issues = {k: [] for group in POLICIES.values() for k in group}
    programs = {}
    for name, source in sorted(sources.items()):
        case = programs[name] = {}
        if name.startswith("corpus/"):
            case["pinned"] = proofs["programs"][source.parent.name]
            if case["pinned"]["unproved"]:
                issues["pinned_partial"].append(name)
            else:
                case["receipt"] = proofs["receipts"][source.parent.name]
        for mode in MODES:
            work = folder / "native-programs" / mode / name
            base = source.with_suffix(".sierra.json") if "pinned" in case and mode == "metered" else work / "base.json"
            result = case[mode] = native_case(native[name][mode], source, base, work, mode)
            if result["status"] == "both_reject":
                require((name, mode) == ("corpus/boxed_enum_gas", "unmetered"), f"new refusal for {name}")
                continue
            if result["missing"]:
                issues["native_partial"].append(f"{mode}/{name}")
            if not result["sierra_match"]:
                issues["sierra_difference"].append(f"{mode}/{name}")
        if name in edges:
            edge = edges[name]
            check_transition(name, edge, native[name]["metered"])
            case["transition"] = edge
            case["spend"] = spend[name]
            for key, condition in [
                    ("spend_or_probe", not spend[name]["parity"]),
                    ("transition_position", edge["reference"] != edge["native"]),
                    ("transition_outcome", edge["changed_status_or_values"]),
                    ("transition_counter", edge["changed_gas"])]:
                if condition:
                    issues[key].append(name)
    issues["optimized_partial"] = optimized_cases(optimized, programs)
    require(hashes == {p.name: sha256_file(p) for p in paths.values()}, "evidence changed during reconciliation")
    criteria = {k: not any(issues[issue] for issue in group) for k, group in POLICIES.items()}
    executed = [r[mode] for r in programs.values() for mode in MODES if r[mode]["status"] == "pass"]
    external = {name: sorted(k for k in receipt["proof_scopes"] if k.startswith("external_"))
                for name, receipt in proofs["receipts"].items()}
    return {"format": "hc-readiness/v1", "cairo": UPSTREAM_VERSION, "evidence_sha256": hashes,
            "criteria": criteria, "issues": issues, "programs": programs,
            "pinned_external": {name: deps for name, deps in external.items() if deps},
            "totals": {"pinned": proofs["program_count"], "pinned_complete": proofs["complete"],
                       "statements": proofs["statements"], "unproved": proofs["unproved"],
                       "native_cases": len(executed), "paired_refusals": 2*len(programs)-len(executed),
                       "native_complete": sum(x["scope"] == "complete" for x in executed),
                       "sierra_matches": sum(x["sierra_match"] for x in executed),
                       "sierra_byte_matches": sum(x["byte_match"] for x in executed),
                       "optimized_cases": len(optimized), "metered_counters": len(spend),
                       "gas_matches": sum(not any(n in issues[k] for k in POLICIES["gas"]) for n in spend)}}


def display(report):
    t = report["totals"]
    print(f"Pinned Sierra   {t['pinned_complete']}/{t['pinned']} complete, "
          f"{t['unproved']}/{t['statements']} statements unproved")
    print(f"Of the complete pinned lowerings, {len(report['pinned_external'])} use external contracts.")
    print(f"Native Sierra   {t['native_complete']}/{t['native_cases']} complete lowerings, "
          f"{t['sierra_matches']} match after declaration renumbering, "
          f"{t['sierra_byte_matches']} byte-identical, paired refusals {t['paired_refusals']}")
    print(f"Metered corpus  {t['gas_matches']}/{t['metered_counters']} match spend and transition probes")
    print("Corpus criteria   " + "   ".join(f"{k} {'pass' if v else 'open'}" for k, v in report["criteria"].items()))
    print("Only measured inputs are covered. External contracts and checker assumptions still apply.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, default=ROOT / "build/conform")
    parser.add_argument("--write", action="store_true", help="write readiness.json alongside the evidence")
    parser.add_argument("--program", help="show measurements for corpus/NAME or o1/NAME")
    parser.add_argument("--require", action="append", choices=[*POLICIES, "all"], default=[])
    args = parser.parse_args()
    try:
        report = reconcile(args.work)
        if args.program:
            name = args.program if "/" in args.program else "corpus/" + args.program
            print(json.dumps(report["programs"][name], indent=2))
        else:
            display(report)
        if args.write:
            with tempfile.TemporaryDirectory(dir=args.work) as tmp:
                file = Path(tmp) / "readiness.json"
                file.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
                file.replace(args.work / file.name)
        required = POLICIES if "all" in args.require else args.require
        failed = [key for key in required if not report["criteria"][key]]
        if failed:
            sys.exit("Open corpus criteria: " + ", ".join(failed))
    except (OSError, KeyError, TypeError, IndexError, ValueError) as error:
        sys.exit(f"Invalid readiness evidence ({error}). Run make check to refresh it.")


if __name__ == "__main__":
    main()
