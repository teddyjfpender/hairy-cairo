"""Replay previously untested contract classes plus a CLOB to Ekubo ranking study."""

import argparse
import json
from pathlib import Path

import campaign_cases
from campaign_bench import read, run, summary
from campaign_proofs import abi, book_inputs


def call(name, *xs):
    return {
        "name": name,
        "address": 12345,
        "caller": 11,
        "calldata": list(map(str, xs)),
    }


def generate(dest):
    for phase, ids in [("train", [1, 42]), ("check", [2, 999, 65535])]:
        for name, ops in [
            (
                "cache",
                [
                    "is_cached",
                    "add_to_cache",
                    "add_to_cache",
                    "is_cached",
                    "get_cached_packed_bag",
                ],
            ),
            ("loot", ["get_weapon_id", "get_packed_bag", "get_bag"]),
        ]:
            (dest / f"{name}-{phase}.json").write_text(
                json.dumps({"calls": [call(op, i) for i in ids for op in ops]})
            )
        scenarios = (
            [(10**18, 10**18 + 10**16, 1), (11 * 10**18, 10**18, 3)]
            if phase == "train"
            else [
                (20 * 10**18, 10**18 + 10**15, 2),
                (10**19, 10**18, 0),
                (10**18, 10**18, 17),
                (10**12, 9, 1),
            ]
        )
        (dest / f"curves-{phase}.json").write_text(
            json.dumps(
                {
                    "calls": [
                        call(op, a, b, n, 0, 10**15, 10**14)
                        for a, b, n in scenarios
                        for op in ["get_buy_info", "get_sell_info"]
                    ]
                }
            )
        )


def transfer(out, book, scenarios, ekubo):
    fixtures = out / "inputs"
    campaign_cases.cases(fixtures)
    run(
        "run",
        book,
        "--class-name",
        "clober_cairo_BookManager",
        "--source",
        "src/utils",
        "--source",
        "src/libraries/tick_bitmap.cairo",
        *book_inputs(scenarios),
        "--trials",
        "9",
        "--rule",
        "branch-group",
        "--learn",
        "--cache",
        out / "teacher-db",
        "-o",
        out / "teacher",
    )
    run("cache", out / "teacher-db", "--export", out / "lesson.json")
    run("cache", out / "informed-db", "--import-hints", out / "lesson.json")
    for arm in ("cold", "informed"):
        run(
            "run",
            ekubo,
            "--class-name",
            "ekubo_Core",
            "--source",
            "src/math",
            *abi(fixtures, "ekubo"),
            "--trials",
            "6",
            "--rule",
            "branch-group",
            "--learn",
            "--cache",
            out / (arm + "-db"),
            "-o",
            out / arm,
        )
    a, b = [read(out / n / "campaign.json") for n in ("cold", "informed")]
    if any(a[k] != b[k] for k in ("training", "validation", "model", "inputs")):
        raise ValueError("not a paired comparison")
    return {n: summary(out / n) for n in ("teacher", "cold", "informed")}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    parser.add_argument("--curves", type=Path)
    parser.add_argument("--loot", type=Path)
    parser.add_argument("--book", type=Path)
    parser.add_argument("--scenarios", type=Path)
    parser.add_argument("--ekubo", type=Path)
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True)
    generate(out)
    result = {}
    if args.book:
        if not args.ekubo or not args.scenarios:
            parser.error("supply --scenarios and --ekubo with --book")
        result["transfer"] = transfer(out, args.book, args.scenarios, args.ekubo)
    for n in ("Linear", "Xyk", "Exponential", "loot", "cache"):
        member = []
        if n in ("loot", "cache"):
            project = args.loot
            source = "src/core.cairo" if n == "loot" else "src/cache.cairo"
            stem = "stark_loot_stark_loot" + ("_cache" if n == "cache" else "")
            inputs = n
        else:
            project = args.curves
            member = ["--member", "lssvm_curves"]
            source = f"src/{n.lower()}.cairo"
            stem = f"lssvm_curves_{n}Curve"
            inputs = "curves"
        if not project:
            continue
        dest = out / n
        run(
            "run",
            project,
            *member,
            "--class-name",
            stem,
            "--source",
            source,
            *abi(out, inputs),
            "--trials",
            "5",
            "--learn",
            "--finish-sierra",
            "-o",
            dest,
        )
        result[n] = summary(dest)
        winner = result[n]["choices"]["fastest"]
        run(
            "audit",
            project,
            *member,
            dest / "frontier" / winner,
            "--report",
            dest / "audit.json",
        )
        if not read(dest / "audit.json")["sierra"]:
            raise ValueError("missing receipt for " + n)
    (out / "results.json").write_text(json.dumps(result, indent=2) + "\n")


if __name__ == "__main__":
    main()
