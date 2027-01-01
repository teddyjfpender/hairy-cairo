"""Execution-guided Cairo campaigns. Only run trusted projects and build plugins."""

import argparse
import fcntl
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from discovery import discover
from history import Store, atomic, digest, require
from measure import (
    HC,
    Project,
    copy,
    run,
)
from search import Search, apply, load_plan, read
from semantics import certificate


def display(r):
    lines = [
        f"Baseline {r['baseline']['total']:,} gas. {r['trials']} trials, {r['rejected']} rejected, {len(r['withheld'])} withheld.",
        "Choice                       Gas       Weighted       Worst     Words     Bytes     Proof",
    ]
    if r.get("backend") == "foundry":
        lines.insert(
            0,
            "Foundry L2 gas. Root calls included once. All child calls checked separately.",
        )
    for x in r["frontier"]:
        labels = " ".join(k for k, v in r["choices"].items() if v == x["sha"])
        proof = (
            "+".join(
                label
                for label, key in (
                    ("kernel", "lean_kernel"),
                    ("Sierra", "verified_from"),
                )
                if key in x
            )
            or "none"
        )
        lines.append(
            f"{labels or x['sha'][:10]:24} {x['total']:11,} {x['weighted']:13,} {x['worst']:11,} {x['words']:8,} {x['bytes']:10,} {proof}{' (experimental)' if x.get('experimental') else ''}"
        )
    if "budget" in r:
        lines.append(
            f"{r['trials']}/{r['budget']} trials, {r['seconds']:.1f}s elapsed, {r['seconds_budget']}s search budget, {r['limit_words']:,} word limit."
        )
    if r.get("first_improvement_seconds") is not None:
        lines.append(
            f"First training improvement at {r['first_improvement_seconds']:.2f}s."
        )
    if r.get("pending"):
        lines.append("Training only. Verification and validation pending.")
        return "\n".join(lines)
    for x in r["frontier"]:
        labels = [k for k, v in r["choices"].items() if v == x["sha"]]
        if not labels:
            continue
        arithmetic = sorted({c["arithmetic"] for c in x.get("certificates", [])})
        valid = x.get("validation", {}).get("total")
        lines.append(
            f"{' '.join(labels)}   {r['limit_words'] - x['words']:,} words free   arithmetic {', '.join(arithmetic) or 'n/a'}   held-out gas {valid if valid is not None else 'unmeasured'}"
        )
    lines.append(
        f"{r['validation_calls']} validation calls. Whole-contract source equivalence unresolved. {r['builds']} builds, {r['resumed']} resumed."
    )
    for x in r["withheld"]:
        lines.append(f"Withheld {x['sha'][:12]} {x['reason']}")
    return "\n".join(lines)


def inspect(o):
    progress = o.directory / "progress.json"
    try:
        r = read(progress)
        live = True
    except FileNotFoundError:
        r = read(o.directory / "result.json")
        live = False
    rows = []
    plan = {c["key"]: c for c in read(o.directory / "plan.json")}
    trials = []
    for p in sorted((o.directory / "trials").glob("*.json")):
        t = read(p)["trial"]
        rows.append(t)
        sites = [
            {k: plan[key][k] for k in ("file", "line", "function", "rule")}
            for key in sorted(set(t["edits"]) ^ set(t["parent"]))
        ]
        trials.append(
            {
                "trial": t["trial"],
                "sites": sites,
                "operation": t["operation"],
                "reason": t.get("rejected")
                or next(
                    (
                        x["reason"]
                        for x in r.get("withheld", [])
                        if x["sha"] == t.get("sha")
                    ),
                    None,
                ),
                "weighted": t.get("weighted"),
                "seconds": t["seconds"],
                "omission_delta": t.get("omission_delta"),
                "replay": t.get("replay"),
            }
        )
    if live:
        from history import choices, frontier

        candidates = frontier(
            [
                x
                for x in [r["baseline"], *rows]
                if "rejected" not in x
                and x["words"] <= r["limit_words"]
                and x["bytes"] <= r["limit_bytes"]
            ]
        )
        r.update(
            format="hc-campaign/v1",
            pending=True,
            trials=len(rows),
            rejected=sum("rejected" in x for x in rows),
            withheld=[],
            frontier=candidates,
            choices={},
            training_choices=choices(candidates),
            seconds=rows[-1]["elapsed"] if rows else 0,
        )
    return {
        "result": r,
        "trials": trials,
        "compare": read(o.compare / "result.json") if o.compare else None,
    }


def audit(o):
    recipe = read(o.directory / "recipe.json")
    raw = (o.directory / "class.contract_class.json").read_bytes()
    require(recipe["sha"] == digest(raw), "class digest changed")
    with tempfile.TemporaryDirectory() as temp:
        ws = Path(temp) / "project"
        copy(o.package, ws)
        p = Project(ws, o.member)
        require(p.inputs["source"] == recipe["source"], "stale source")
        changes = {c["key"]: c for c in load_plan(p, o)}
        edits = [changes[k] for k in recipe["edits"]]
        proving = o.prove or o.recheck
        if proving or recipe.get("lean_kernel"):
            original = p.build(recipe["class_name"])
            require(
                digest(original)
                == read(o.directory.parents[1] / "result.json")["baseline"]["sha"]
                and digest(original) == recipe.get("original_class", digest(original)),
                "changed baseline",
            )
        patch = apply(p.member, {}, edits)
        require(
            digest(patch) == recipe["patch"]
            and (o.directory / "source.patch").read_bytes() == patch,
            "patch changed",
        )
        source = p.build(recipe["class_name"])
        require(
            digest(source) == recipe.get("verified_from", recipe["sha"]),
            "rebuild mismatch",
        )
        fresh = [certificate(c, p, source) for c in edits]
        require(fresh == recipe.get("certificates", []), "changed arithmetic evidence")
        if "verified_from" in recipe:
            folder = o.directory.parents[1] / "sierra" / digest(source)
            src = Path(temp) / "rebuilt.json"
            atomic(src, source)
            report = json.loads(
                run(
                    HC,
                    "verify",
                    folder / "bundle",
                    "--against",
                    src,
                    "--contract",
                    "--class",
                    o.directory / "class.contract_class.json",
                    "--json",
                    timeout=1800,
                )
            )
            entries = sum(map(len, json.loads(source)["entry_points_by_type"].values()))
            require(
                entries
                and report["never_dearer"]["entries"] == list(range(entries))
                and report["class"]["file_sha256"] == digest(raw)
                and report["not_compared"] is None,
                "Sierra replay failed",
            )
        proof = None
        if recipe.get("lean_kernel"):
            from proofs import checked_kernel

            checked, text = checked_kernel(
                p, edits, recipe["class_name"], original, source
            )
            require(
                checked == recipe["lean_kernel"]
                and (o.directory / "Kernel.lean").read_bytes() == text,
                "stale kernel evidence",
            )
        if proving:
            from proofs import prove

            proof = prove(p, edits, recipe, original, raw, o)
        return {
            "lean": proof or recipe.get("lean_kernel"),
            "rebuilt": digest(source),
            "arithmetic": [x["arithmetic"] for x in fresh],
            "source_equivalence": "pure kernel under recorded assumptions"
            if recipe.get("lean_kernel") or (proof and not recipe.get("experimental"))
            else "unresolved",
            "sierra": "verified_from" in recipe,
        }


def parse():
    parser = argparse.ArgumentParser(
        prog="hc campaign",
        description=__doc__,
        epilog="Use hc campaign catalog PACKAGE for the raw parser inventory.",
    )
    commands = parser.add_subparsers(dest="mode", required=True)
    for mode, help_ in [
        ("discover", "capture and replay Foundry tests"),
        ("run", "search release classes"),
        ("audit", "rebuild and independently replay an exported recipe"),
    ]:
        p = commands.add_parser(mode, help=help_)
        p.add_argument("package", type=Path)
        p.add_argument("--member")
        if mode == "audit":
            p.add_argument("directory", type=Path)
            group = p.add_mutually_exclusive_group()
            group.add_argument(
                "--prove",
                type=Path,
                help="generate and check a Lean proof in a fresh directory",
            )
            group.add_argument(
                "--recheck",
                type=Path,
                help="rebuild the obligation, compare the receipt, and rerun Lean",
            )
            for option in ("scenario", "check"):
                p.add_argument("--" + option, action="append", default=[], type=Path)
            p.set_defaults(source=[], rule=[], storage_model=True)
            continue
        p.add_argument("--class-name", required=mode == "run")
        p.add_argument("-o", "--out", required=True, type=Path)
        if mode == "discover":
            p.add_argument("--test")
            p.add_argument(
                "--foundry",
                action="store_true",
                help="retain nested tests and replay their original cheatcodes in Foundry",
            )
            p.add_argument("--holdout", help="test name substring for validation")
            p.add_argument(
                "--control",
                action="store_true",
                help="require zero Foundry gas delta for baseline replacement",
            )
            continue
        for option in ("scenario", "check", "source", "rule", "weight"):
            p.add_argument(
                "--" + option,
                action="append",
                default=[],
                type=Path if option in ("scenario", "check") else str,
            )
        p.add_argument(
            "--cache-limit-bytes",
            type=int,
            help="evict oldest build and replay payloads above this compressed byte limit",
        )
        for option in ("recipe", "cache", "discovery"):
            p.add_argument("--" + option, type=Path)
        for option, n in [
            ("trials", 12),
            ("beam", 1),
            ("sierra-finalists", 1),
            ("max-words", 81920),
            ("max-bytes", 2**63 - 1),
            ("seconds", 3600),
        ]:
            p.add_argument("--" + option, type=int, default=n)
        for flag in (
            "quick",
            "require-sierra",
            "resume",
            "learn",
            "ablate",
            "finish-sierra",
            "storage-model",
            "require-arithmetic",
            "require-lean",
            "live",
            "json",
        ):
            p.add_argument("--" + flag, action="store_true")
    p = commands.add_parser("series", help="join linked class comparisons in execution order")
    p.add_argument("reports", type=Path, nargs="+")
    p = commands.add_parser(
        "compare",
        help="replay two Sierra classes and check each call against the incumbent",
    )
    p.add_argument("incumbent", type=Path)
    p.add_argument("candidate", type=Path)
    p.add_argument(
        "--gas-boundaries",
        action="store_true",
        help="also require strict agreement on isolated calls near observed gas charges",
    )
    p.add_argument("--scenario", action="append", type=Path, required=True)
    p.add_argument(
        "--storage-model",
        action="store_true",
        help="allow duplicate successful reads to disappear only within read-only windows on successful calls",
    )
    p = commands.add_parser(
        "show", help="explain trials, compare runs or browse interactively"
    )
    p.add_argument("directory", type=Path)
    p.add_argument("--compare", type=Path)
    p.add_argument("--json", action="store_true")
    p.add_argument("--interactive", action="store_true")
    p = commands.add_parser(
        "cache", help="inspect local cache and manage scheduling hints"
    )
    p.add_argument("directory", type=Path)
    g = p.add_mutually_exclusive_group()
    g.add_argument("--export", type=Path)
    g.add_argument("--import-hints", type=Path)
    g.add_argument("--clear-hints", action="store_true")
    g.add_argument("--keep-bytes", type=int)
    for name, cmd in commands.choices.items():
        cmd.add_argument("--report", type=Path, default=os.getenv("HC_CAMPAIGN_REPORT"))
        if name not in ("run", "show"):
            cmd.add_argument("--json", action="store_true")
    args = parser.parse_args()
    args.json = args.json or bool(os.getenv("HC_CAMPAIGN_JSON"))
    if args.report:
        require(not args.report.exists(), "use a fresh report path")
    return args


def execute(o):
    if o.mode == "series":
        from measure import comparison_series

        return comparison_series([read(p) for p in o.reports])
    if o.mode == "compare":
        from measure import Runner, budget_probes, regression_report

        cases = [read(p) for p in o.scenario]
        require(all(sc.get("calls") for sc in cases), "empty comparison scenario")
        runner = Runner()
        a, b = o.incumbent.read_bytes(), o.candidate.read_bytes()
        old = runner.measure(a, cases)
        new = runner.measure(b, cases, observe=True)
        result = regression_report(old, new, cases, o.storage_model)
        if o.gas_boundaries:
            result["boundaries"] = budget_probes(
                runner, a, b, cases, old, new, o.storage_model
            )
            result["passed"] &= result["boundaries"]["passed"]
        for label, raw, m in [("incumbent", a, old), ("candidate", b, new)]:
            result[label] = {
                "sha256": digest(raw),
                "words": m["words"],
                "bytes": m["bytes"],
                "felts": m["felts"],
            }
        return result
    if o.mode == "discover":
        return discover(o)
    if o.mode == "audit":
        return audit(o)
    if o.mode == "cache":
        store = Store(o.directory)
        if o.export:
            require(not o.export.exists(), "export file exists")
            atomic(o.export, store.share())
        if o.import_hints:
            store.import_hints(read(o.import_hints))
        if o.clear_hints:
            store.clear_hints()
        if o.keep_bytes is not None:
            store.clean(o.keep_bytes)
        return store.stats()
    if o.mode == "show":
        doc = inspect(o)
        if o.json or o.report:
            return doc
        print(display(doc["result"]))
        if doc["compare"]:
            print("Comparison\n" + display(doc["compare"]))
        if o.interactive:
            while True:
                value = input("Trial number, r to refresh, q to quit > ").strip()
                if value == "q":
                    break
                if value == "r":
                    doc = inspect(o)
                    print(display(doc["result"]))
                elif value.isdigit() and 0 < int(value) <= len(doc["trials"]):
                    print(json.dumps(doc["trials"][int(value) - 1], indent=2))
        else:
            for t in doc["trials"]:
                print(json.dumps(t))
        return
    require(1 <= o.sierra_finalists <= 16, "use 1 to 16 Sierra finalists")
    if o.require_sierra or o.sierra_finalists > 1:
        o.finish_sierra = True
    if o.require_lean:
        import shutil

        from proofs import lean_tool

        require(shutil.which(lean_tool()), "missing Lean 4. Set HC_LEAN.")
        o.require_arithmetic = True
        require(
            not o.storage_model,
            "use audit --prove with storage scenarios for state evidence",
        )
    if o.quick:
        o.trials = min(o.trials, 5)
    require(
        o.trials > 0 and 1 <= o.beam <= 16 and o.seconds > 0, "invalid search budget"
    )
    require(not o.ablate or o.recipe, "--ablate requires --recipe")
    root = o.package.resolve()
    require(
        o.package.is_dir() and not o.out.resolve().is_relative_to(root),
        "output must be outside workspace",
    )
    require(
        not o.cache or not o.cache.resolve().is_relative_to(root),
        "cache must be outside workspace",
    )
    require(o.resume == o.out.exists(), "use a new -o directory or specify --resume")
    o.out.mkdir(exist_ok=o.resume, parents=True)
    with (o.out / "lock").open("a") as lock, tempfile.TemporaryDirectory() as temp:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        store = Store(o.cache or o.out / "cache", o.cache_limit_bytes)
        ws = Path(temp) / "project"
        copy(root, ws)
        p = Project(ws, o.member)
        search = Search(o, p, store)
        result = search.result()
        if o.json or o.report:
            return result
        print(display(result))


if __name__ == "__main__":
    os.umask(0o077)
    try:
        options = parse()
        result = execute(options)
        if options.report:
            with options.report.open("x") as f:
                json.dump(result, f, indent=2)
        if result is not None:
            print(json.dumps(result, indent=2))
        if options.mode == "compare" and not result["passed"]:
            sys.exit(1)
    except (
        KeyError,
        OSError,
        TypeError,
        ValueError,
        subprocess.TimeoutExpired,
        EOFError,
    ) as e:
        sys.exit(f"hc campaign: {e}")
