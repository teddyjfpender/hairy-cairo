#!/usr/bin/env python3
"""List every rule that each unproved program still needs, on both routes.

`survey` prepares metered artifacts in a scratch directory and asks the
checker's own domain and rule functions about every type, signature and
statement (tools/semantic_needs.lean). `table` compares two surveys and prints
Markdown. `survey --safe` and `blockers` do the same for safe typed returns
(tools/safe_blockers.lean). All are diagnostics: none accepts a program.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
ROUTES = ("reference", "native")


def run(command, env=None, cwd=ROOT):
    done = subprocess.run([str(x) for x in command], cwd=cwd, env=env, capture_output=True, text=True)
    if done.returncode:
        raise SystemExit(f"{command[0]} failed: {done.stderr[:600]}")
    return done.stdout


def prepare(case, corpus, work, options):
    out, native = work / case, work / case / "native"
    native.mkdir(parents=True, exist_ok=True)
    sierra = corpus / case / "program.sierra.json"
    run([options.oracle, "gas-costs", sierra, "-o", out / "costs.json"])
    run([options.oracle, "cert", sierra, "--claims", "registry", "-o", out / "cert.json"])
    env = {k: v for k, v in os.environ.items() if k not in {"HC_CORELIB", "HC_SCARB_METADATA"}}
    env.update(HC_HS=str(options.hs), HC_CHECK=str(options.checker), HC_ORACLE=str(native / "absent"))
    raw = [options.rust, "compile-cairo", corpus / case / "program.cairo", "--frontend", "native",
           "--target-cairo", "2.22.0"]
    run([*raw, "-o", native / "price.json"], env)
    run([options.oracle, "gas-costs", native / "price.json", "-o", native / "costs.json"])
    run([*raw, "-o", native / "program.sierra.json", "--casm", native / "program.casm.json",
         "--cert-v1", native / "cert.json", "--gas-meta", native / "meta.json", "--costs", native / "costs.json",
         "--receipt", native / "receipt.json", "--require-complete"], env)
    return [f"{out}={sierra}", f"{native}={native / 'program.sierra.json'}"]


def survey(options):
    corpus, work = options.corpus.resolve(), options.work.resolve()
    cases = sorted(p.name for p in corpus.iterdir() if (p / "program.sierra.json").exists())
    with ThreadPoolExecutor(options.jobs) as pool:
        pairs = [x for xs in pool.map(lambda c: prepare(c, corpus, work, options), cases) for x in xs]
    tool = "safe_blockers" if options.safe else "semantic_needs"
    print(run([os.getenv("LAKE", "lake"), "env", "lean", "-DwarningAsError=true", "--run",
               f"../tools/{tool}.lean", *pairs], cwd=ROOT / "checker"), end="")


def read(path):
    rows = {}
    for line in path.read_text().splitlines():
        row = json.loads(line)
        parts = Path(row["dir"]).parts
        native = parts[-1] == "native"
        rows[parts[-2] if native else parts[-1], ROUTES[native]] = set(row["needs"])
    return rows


def greedy(needs):
    """Repeatedly take the additions that finish the most programs for each new rule."""
    have, rest = set(), dict(needs)
    while rest:
        def score(case):
            new = rest[case] - have
            done = sum(s <= have | new for s in rest.values())
            return done / max(1, len(new)), -len(new)
        add = rest[max(rest, key=score)] - have
        have |= add
        done = [c for c, s in rest.items() if s <= have]
        yield sorted(add), done
        for case in done:
            del rest[case]


def names(xs):
    return ", ".join(f"`{x}`" for x in sorted(xs)) or "none"


def table(options):
    before, after = read(options.before), read(options.after)
    if before.keys() != after.keys():
        raise SystemExit("the two surveys cover different programs")
    cases = json.loads(options.report.read_text())["profiles"]["2.22.0"]["cases"]
    open_ = {(c["case"], r) for c in cases for r in ROUTES if "refusal" in c["semantics"][r]}
    chosen = {r: {c: before[c, r] for c, route in sorted(open_) if route == r} for r in ROUTES}
    print("| Step | Rules added | Programs finished |\n|---|---|---|")
    for i, (add, done) in enumerate(greedy(chosen["reference"]), 1):
        print(f"| {i} | {names(add)} | {len(done)}: {', '.join(done)} |")
    print("\n| Program | Supplied | Still missing |\n|---|---|---|")
    for case in sorted({c for c, _ in open_}):
        for i, route in enumerate(ROUTES):
            key = case, route
            if i and (before[key], after[key]) == (before[case, "reference"], after[case, "reference"]):
                continue
            label = case + (" (native)" if i else "")
            print(f"| {label} | {names(before[key] - after[key])} | {names(after[key])} |")


def blockers(options):
    """Rank what each program without safe typed returns still needs. The routes must agree."""
    found = {}
    for line in options.survey.read_text().splitlines():
        row = json.loads(line)
        parts = Path(row["dir"]).parts
        native = parts[-1] == "native"
        missing = {re.search(r"no typing rule for (\w+)", x)[1] if "no typing rule" in x
                   else re.sub(r"^.*statement \d+: ", "", x) for x in row["rest"]}
        found.setdefault(parts[-2] if native else parts[-1], {})[ROUTES[native]] = (
            row["safe"], tuple(row["needs"]), tuple(sorted(missing)))
    if any(set(x) != set(ROUTES) or len(set(x.values())) != 1 for x in found.values()):
        raise SystemExit("the routes have different blockers")
    rows = {case: x["reference"][1:] for case, x in sorted(found.items()) if not x["reference"][0]}
    count = Counter(need for needs, _ in rows.values() for need in needs)
    print("| Blocker | Programs | Only blocker |\n|---|---|---|")
    for need, total in count.most_common():
        alone = [c for c, (needs, rest) in rows.items() if needs == (need,) and not rest]
        print(f"| {need} | {total} | {len(alone)}: {', '.join(alone) or 'none'} |")
    print("\n| Program | Blockers | No rule |\n|---|---|---|")
    for case, (needs, rest) in rows.items():
        print(f"| {case} | {', '.join(needs) or 'none'} | {names(rest)} |")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    first = commands.add_parser("survey")
    for name in ("corpus", "work", "oracle", "rust", "hs", "checker"):
        first.add_argument("--" + name, type=lambda x: Path(x).resolve(), required=True)
    first.add_argument("--safe", action="store_true", help="survey safe typed returns")
    first.add_argument("--jobs", type=int, default=int(os.getenv("HC_CHECK_JOBS", "2")))
    second = commands.add_parser("table")
    for name in ("before", "after", "report"):
        second.add_argument("--" + name, type=Path, required=True)
    third = commands.add_parser("blockers")
    third.add_argument("--survey", type=Path, required=True)
    options = parser.parse_args()
    {"survey": survey, "table": table, "blockers": blockers}[options.command](options)


if __name__ == "__main__":
    main()
