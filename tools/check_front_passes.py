"""Measure the optional front-end passes, alone and together, and check facts.

  python3 -I tools/check_front_passes.py HC_ORACLE HC_HS VM [--project PATH ...]

Every variant is compiled from source by the native front end with gas, which
the passes require. If its Sierra
differs from the default output, the stock compiler must accept it, and the
pinned VM compares results, panics and gas with the reference compiler and
with the default output. Budgets just below, at and above each measured cost
are run too: a variant may finish where the default ran out, never the other
way around. A dearer call is a failure. Counters come from the VM.

Projects are compared with their own default output only. Their main function
is run if they have one, otherwise only their code size is compared. Pass PATH=METADATA for a project that needs saved Scarb
metadata. Each program's facts must pass 'check-facts', a document with one
narrowed claim must be refused, and the values that main returned must lie
within its claims.
"""
from __future__ import annotations

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import copy
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import UPSTREAM_VERSION, sha256_file  # noqa: E402
from check_native import GAS, LOOPS, Failed, sample_inputs, validate_runner  # noqa: E402
from check_sierra import ROOT  # noqa: E402
from release_corpus import CORPUS  # noqa: E402

VARIANTS = {"off": None, "cse": "cse", "dedup": "dedup", "params": "params", "all": "cse,dedup,params"}
PRIME = 2**251 + 17 * 2**192 + 1
REFUSED = "Not enough gas to call function."


def call(*cmd, timeout: int = 900, env: dict | None = None) -> bytes:
    p = subprocess.run([str(c) for c in cmd], capture_output=True, timeout=timeout, env=env)
    if p.returncode:
        raise Failed(f"{Path(cmd[0]).name} {cmd[1]}: {p.stderr.decode(errors='replace').strip()[:380]}")
    return p.stdout


def execute(vm: Path, sierra: Path, inputs: list[str], budget: int) -> dict:
    argv = [v for a in inputs for v in ("--arg", a)]
    try:
        return json.loads(call(vm, "run", sierra, *argv, "--available-gas", budget))
    except Failed as error:
        if REFUSED in str(error):
            return {"status": "entry-refusal", "values": [], "gas_consumed": None}
        raise


def outcome(run: dict) -> tuple:
    return run["status"], run["values"]


def used(run: dict) -> int:
    return int(run["gas_consumed"] or 0)


def tampered(doc: dict) -> dict | None:
    """Narrow one result to a value outside of its claim."""
    doc = copy.deepcopy(doc)
    for fn in doc["functions"]:
        for value in fn["returns"] or []:
            if value and "min" in value and value["max"] != value["min"]:
                value["max"] = value["min"]
                return doc
    return None


def check_facts(hs: Path, sierra: Path, facts: Path) -> dict:
    begin = time.monotonic()
    call(hs, "check-facts", sierra, facts)
    seconds = time.monotonic() - begin
    doc = json.loads(facts.read_bytes())
    bad = tampered(doc)
    if bad:
        path = facts.with_suffix(".bad")
        path.write_text(json.dumps(bad))
        p = subprocess.run([hs, "check-facts", sierra, path], capture_output=True, text=True, timeout=900)
        if p.returncode != 1 or "facts refused" not in p.stderr:
            raise Failed("a narrowed claim was not refused")
    loops = [f["loop"] for f in doc["functions"] if f["loop"]]
    return {"functions": len(doc["functions"]), "loops": len(loops),
            "limited_loops": sum(x["limit"] is not None for x in loops),
            "joins": sum(len(f["joins"]) for f in doc["functions"]),
            "tamper_refused": bad is not None, "runs_in_claims": 0, "check_seconds": round(seconds, 3),
            "bytes": facts.stat().st_size}


def leaves(value: dict) -> list | None:
    """The integers of a claim in order, or None for data behind pointers."""
    if value is None or value.get("max", 0) is None or "variants" in value:
        return None
    if "min" in value:
        return [(value["min"], value["max"])]
    parts = [leaves(v) for v in value["fields"]]
    return None if None in parts else [x for p in parts for x in p]


def check_claims(sierra: Path, facts: Path, run: dict) -> bool:
    """Compare a successful run of main with the claim about its result."""
    main = [f for f in json.loads(sierra.read_bytes())["funcs"] if f["id"]["debug_name"].endswith("::main")]
    doc = {f["id"]: f for f in json.loads(facts.read_bytes())["functions"]}
    if len(main) != 1 or run["status"] != "success" or not doc[main[0]["id"]["id"]]["returns"]:
        return False
    claim = doc[main[0]["id"]["id"]]["returns"][-1]
    if claim and "variants" in claim:  # the panic result, whose first variant holds the values
        claim = claim["variants"][0]
        if claim == "never":
            raise Failed("main succeeded against its facts")
    bounds = leaves(claim) if claim else None
    if not bounds or len(bounds) != len(run["values"]):
        return False
    for (lo, hi), raw in zip(bounds, run["values"]):
        n = int(raw, 0) if isinstance(raw, str) else raw
        if not (lo <= n <= hi or lo <= n - PRIME <= hi):
            raise Failed(f"main returned {n} outside of its claim [{lo}, {hi}]")
    return True


def variants(args, source: Path, here: Path, env: dict | None = None):
    """Compile all variants. Unchanged ones share the default's artifact."""
    rows = {}
    for name, passes in VARIANTS.items():
        out, asm, facts = (here / f"{name}.{ext}" for ext in ("json", "casm", "facts"))
        extra = ["--passes", passes] if passes else []
        begin = time.monotonic()
        call(args.hs, "compile-cairo", source, "-o", out, "--facts", facts, *extra, env=env)
        row = {"path": out, "seconds": round(time.monotonic() - begin, 3), "sha256": sha256_file(out)}
        row["changed"] = name != "off" and row["sha256"] != rows["off"]["sha256"]
        if name == "off" or row["changed"]:
            call(args.oracle, "casm", out, "-o", asm)
            row["words"] = len(json.loads(asm.read_bytes())["bytecode"])
            row["facts"] = check_facts(args.hs, out, facts)
        else:
            row["words"] = rows["off"]["words"]
        rows[name] = row
    return rows


def measure(args, source: Path, here: Path, inputs, *, stock: bool, env: dict | None = None) -> dict:
    """Run all variants on all inputs, against the reference compiler if it can read the source."""
    here.mkdir(parents=True)
    rows = variants(args, source, here, env)
    base = here / "reference.json"
    if stock:
        call(args.oracle, "compile", source, "-o", base)
    samples = []
    for arguments in inputs:
        runs = {}
        for name, row in rows.items():
            fresh = name == "off" or row["changed"]
            runs[name] = execute(args.vm, row["path"], arguments, GAS) if fresh else runs["off"]
            if fresh:
                row["facts"]["runs_in_claims"] += check_claims(row["path"], here / f"{name}.facts", runs[name])
        runs["reference"] = execute(args.vm, base, arguments, GAS) if stock else runs["off"]
        for name, run in runs.items():
            if outcome(run) != outcome(runs["reference"]):
                raise Failed(f"{name} {arguments}: {outcome(run)} vs {outcome(runs['reference'])}")
        for name, row in rows.items():
            if row["changed"]:
                budgets(args.vm, rows["off"]["path"], row["path"], arguments, runs["off"], runs[name], name)
        samples.append({"inputs": arguments, "outcome": outcome(runs["reference"]),
                        "gas": {n: used(r) for n, r in runs.items()},
                        "steps": {n: r["steps"] for n, r in runs.items()}})
    return {"status": "pass", "samples": samples, "variants": public(rows)}


def guarded(work: Path, action) -> dict:
    try:
        return action()
    except (Failed, KeyError, ValueError, OSError, subprocess.TimeoutExpired) as error:
        return {"status": "failed", "error": str(error).replace(str(work), "$WORK")}


def program(args, item, work: Path) -> tuple[str, dict]:
    case, source = item
    return case, guarded(work, lambda: measure(args, source, work / case, sample_inputs(case), stock=True))


def budgets(vm, before, after, inputs, old, new, name):
    """Whatever the default completes with some budget, the variant completes too."""
    for budget in sorted({max(0, used(run) + d) for run in (old, new) for d in (-1, 0, 1)}):
        was, now = execute(vm, before, inputs, budget), execute(vm, after, inputs, budget)
        same = outcome(was) == outcome(now) and used(now) <= used(was)
        if not same and outcome(was) == outcome(old):
            raise Failed(f"{name} {inputs}: budget {budget} no longer suffices")


def public(rows: dict) -> dict:
    return {n: {k: v for k, v in r.items() if k != "path"} for n, r in rows.items()}


def project(args, item: str, work: Path) -> tuple[str, dict]:
    path, _, metadata = item.partition("=")
    source = Path(path)
    package = source.parent if source.name == "Scarb.toml" else source
    env = dict(os.environ, HC_SCARB_METADATA=metadata) if metadata else None
    root = package / "src" / "lib.cairo"
    runs = [[]] if root.is_file() and "fn main()" in root.read_text(encoding="utf-8") else []
    name = "project/" + package.name
    return name, guarded(work, lambda: measure(args, source, work / name, runs, stock=False, env=env))


def summary(rows: dict) -> list[str]:
    """Print totals per pass and return every failure and every dearer call."""
    errors = [f"{case}: {r['error']}" for case, r in rows.items() if r["status"] != "pass"]
    good = {c: r for c, r in rows.items() if r["status"] == "pass"}
    samples = [(c, s) for c, r in good.items() for s in r["samples"]]
    print(f"{len(good)} programs, {len(samples)} calls")
    for name in VARIANTS:
        words = [(r["variants"][name]["words"], r["variants"]["off"]["words"]) for r in good.values()]
        line = (f"  {name:7} changed {sum(r['variants'][name]['changed'] for r in good.values()):3}"
                f"  words {sum(a for a, _ in words)}/{sum(b for _, b in words)}"
                f"  larger {sum(a > b for a, b in words)}"
                f"  compile {sum(r['variants'][name]['seconds'] for r in good.values()):.0f}s")
        for unit in ("gas", "steps"):
            pairs = [(c, s["inputs"], s[unit][name], s[unit]["off"]) for c, s in samples]
            worse = [p for p in pairs if p[2] > p[3]]
            line += (f"  {unit} {sum(p[2] for p in pairs)}/{sum(p[3] for p in pairs)}"
                     f" better {sum(p[2] < p[3] for p in pairs)} worse {len(worse)}")
            if unit == "gas":
                errors += [f"{c} {i}: {name} costs {a} instead of {b}" for c, i, a, b in worse]
        worse = sum(s["gas"][name] > s["gas"]["reference"] for _, s in samples)
        print(f"{line}  dearer than the reference compiler {worse}")
    facts = Counter()
    for r in good.values():
        facts.update(r["variants"]["off"]["facts"])
    print("  facts " + ", ".join(f"{k} {round(v, 2)}" for k, v in sorted(facts.items())))
    return errors


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    for binary in ("oracle", "hs", "vm"):
        parser.add_argument(binary, type=Path)
    parser.add_argument("--only", action="append", help="keep cases whose name contains this")
    parser.add_argument("--project", action="append", default=[], help="a Scarb package to compile")
    parser.add_argument("--projects-only", action="store_true")
    parser.add_argument("--jobs", type=int, default=int(os.getenv("HC_CHECK_JOBS", "2")))
    parser.add_argument("--report", type=Path)
    parser.add_argument("--work", type=Path, help="keep artifacts in this new directory")
    args = parser.parse_args()
    validate_runner(args.vm, UPSTREAM_VERSION)
    cases = {"corpus/" + p.parent.name: p for p in sorted(CORPUS.glob("*/program.cairo"))}
    cases.update({"o1/" + n: ROOT / f"bench/o1/workloads/{n}.cairo" for n in sorted(LOOPS)})
    if args.projects_only:
        cases = {}
    if args.only:
        cases = {n: p for n, p in cases.items() if any(s in n for s in args.only)}
    if not cases and not args.project:
        parser.error("no cases")
    with tempfile.TemporaryDirectory(prefix="hc-passes-") as tmp, ThreadPoolExecutor(args.jobs) as pool:
        work = args.work or Path(tmp)
        rows = dict(pool.map(lambda c: program(args, c, work), cases.items()))
        rows.update(pool.map(lambda p: project(args, p, work), args.project))
    errors = summary(rows)
    if args.report:
        args.report.write_text(json.dumps(rows, indent=1, sort_keys=True) + "\n")
    if errors:
        sys.exit("\n".join(errors))


if __name__ == "__main__":
    main()
