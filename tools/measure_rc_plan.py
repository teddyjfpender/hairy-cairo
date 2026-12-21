"""Measure the executable range-check plan against the release coverage rows.

Diagnostic only. `hc-check sierra-casm-rc-plan` discharges nothing, and this
script never changes a gate. For every corpus case it rebuilds the reference
inputs with the pinned oracle and, with --hs and --rust, the native inputs as
the coverage driver does, then runs the plan. With --gaps (the issue lines of
tools/check_release_coverage.py, one per line) it splits the
`unproved range_check` rows into stage B (whole-program pointer flow
accepted), stage A only (every site locally chained, flow blocked) and
neither, and lists the libfuncs that block each row. It also counts the rows
whose program passes the proved check `rcValidB` (`checked`; see
`Annot.rc_of_segment`), the rows whose program passes the kernel's full
range-check segment check (`segment`: `rcSegmentB`, `Report.rcSegment`, consumed
by `V1.check_rc`), and the statements that fail `rcValidB`.

Usage: python3 -I tools/measure_rc_plan.py VERSION CORPUS ORACLE CHECKER OUT
       [--hs HC_HS --rust HC] [--gaps GAPS.txt] [--jobs N]
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile


def run(*argv, env=None):
    return subprocess.run([str(a) for a in argv], text=True, capture_output=True, timeout=600, env=env)


def plan(checker, files):
    proc = run(checker, "sierra-casm-rc-plan", files["sierra"], files["casm"], files["certificate"],
               "--meta", files["meta"], "--costs", files["costs"], "--json")
    if proc.returncode != 0:
        return {"error": proc.stderr.strip()[:300]}
    report = json.loads(proc.stdout)
    if report.get("format") != "hc-check/rc-plan/v0" or report.get("discharges") is not False:
        raise ValueError("unexpected rc-plan report")
    return report


def reference(args, case, work):
    sierra = args.corpus / case / "program.sierra.json"
    files = {"sierra": sierra, "casm": args.corpus / case / "program.casm.json",
             "certificate": work / "cert.json", "meta": work / "meta.json", "costs": work / "costs.json"}
    for kind, key, extra in (("gas-meta", "meta", ()), ("gas-costs", "costs", ()),
                             ("cert", "certificate", ("--claims", "registry"))):
        proc = run(args.oracle, kind, sierra, *extra, "-o", files[key])
        if proc.returncode:
            return {"error": f"oracle {kind}: {proc.stderr[:200]}"}
    return plan(args.checker, files)


def native(args, case, work):
    env = {k: v for k, v in os.environ.items() if k not in {"HC_CORELIB", "HC_SCARB_METADATA"}}
    env.update(HC_HS=str(args.hs.resolve()), HC_CHECK=str(args.checker.resolve()),
               HC_ORACLE=str(work / "absent"))
    files = {"sierra": work / "program.sierra.json", "casm": work / "program.casm.json",
             "certificate": work / "cert.json", "meta": work / "meta.json", "costs": work / "costs.json"}
    raw = [args.rust, "compile-cairo", args.corpus / case / "program.cairo", "--frontend", "native",
           "--target-cairo", args.version]
    price = work / "price-input.json"
    for argv, kind in ((raw + ["-o", price], "price input"),
                       ([args.oracle, "gas-costs", price, "-o", files["costs"]], "costs"),
                       (raw + ["-o", files["sierra"], "--casm", files["casm"], "--cert-v1", files["certificate"],
                               "--gas-meta", files["meta"], "--costs", files["costs"], "--require-complete"],
                        "native build")):
        proc = run(*argv, env=env)
        if proc.returncode:
            return {"error": f"{kind}: {proc.stderr[:200]}"}
    return plan(args.checker, files)


def measure(args, case):
    result = {}
    with tempfile.TemporaryDirectory(prefix="hc-rc-plan-") as folder:
        work = Path(folder)
        (work / "reference").mkdir()
        result["reference"] = reference(args, case, work / "reference")
        if args.hs and (args.corpus / case / "program.cairo").exists():
            (work / "native").mkdir()
            result["native"] = native(args, case, work / "native")
    return case, result


def split(version, plans, gaps):
    rows = Counter()
    blockers = Counter()
    check_blockers = Counter()
    for line in gaps:
        match = re.match(r"([^/]+)/([^/]+)/([a-z]+): unproved range_check at statements (.*)", line)
        if not match or match.group(1) != version:
            continue
        _, name, route, statements = match.groups()
        report = plans[name][route]
        if "error" in report or report["sites"] != len(statements.split(",")):
            raise ValueError(f"{version}/{name}/{route}: plan does not match the coverage row")
        stage = "B" if report["stage_b"] else "A" if report["stage_a"] else "none"
        rows[(route, stage)] += 1
        rows[(route, "checked" if report.get("checked") else "unchecked")] += 1
        rows[(route, "segment" if report.get("range_segment") else "no-segment")] += 1
        for generic, reason in sorted({(g[1], g[2]) for g in report.get("check_gaps", [])}):
            check_blockers[f"{generic} {reason}"] += 1
        found = report["local_gaps"] if not report["stage_a"] else \
            [g for g in report["flow_gaps"] if g[2] != "no-carrier"]
        for generic, kind in sorted({(g[1], re.sub(r"-\d.*", "", g[2])) for g in found}):
            blockers[f"{generic} {kind}"] += 1
    return {"rows": {f"{route}/{stage}": n for (route, stage), n in sorted(rows.items())},
            "blockers": dict(blockers.most_common()),
            "check_blockers": dict(check_blockers.most_common(40))}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("version")
    parser.add_argument("corpus", type=Path)
    parser.add_argument("oracle", type=Path)
    parser.add_argument("checker", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--hs", type=Path)
    parser.add_argument("--rust", type=Path)
    parser.add_argument("--gaps", type=Path)
    parser.add_argument("--jobs", type=int, default=int(os.getenv("HC_CHECK_JOBS", "4")))
    args = parser.parse_args()
    if (args.hs is None) != (args.rust is None):
        raise SystemExit("native measurement requires both --hs and --rust")
    cases = sorted(p.name for p in args.corpus.iterdir() if (p / "program.sierra.json").exists())
    with ThreadPoolExecutor(args.jobs) as pool:
        plans = dict(pool.map(lambda case: measure(args, case), cases))
    summary = {"version": args.version, "production": False, "discharges": False, "plans": plans}
    if args.gaps:
        summary["split"] = split(args.version, plans, args.gaps.read_text().splitlines())
        print(json.dumps(summary["split"], indent=1))
    args.out.write_text(json.dumps(summary, indent=1) + "\n")


if __name__ == "__main__":
    main()
