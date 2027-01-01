"""Generate and measure pinned SLH-DSA decoder candidates in disposable workspaces."""

from __future__ import annotations

import argparse
import json
import re
import shutil
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import slh_bits as bits
from sierra_search import digest, program, require
from slh_layout import LANES, Decode, original, reduction_tests

CLASS = Path("target/dev/pq_accounts_SlhDsa128sAccount.contract_class.json")
SCREENS = (
    "B6",
    "B7",
    "Ball",
    "C6",
    "C7",
    "Call",
    "D3",
    "D5",
    "D6",
    "E1",
    "E3",
    "E5",
    "E6",
    "E10",
    "E15",
    "E31",
    "H0",
    "H5",
    "H6",
    "H15",
)


def generate(source, name):
    require(name in SCREENS, "unknown candidate")
    mode, arg = name[0], name[1:]
    if mode in ("B", "C"):
        indices = {"6": range(1, 7), "7": [7], "all": range(1, 8)}[arg]
        plans = {j: bits.plan(64 - 8 * j, mode) for j in indices}
        return bits.lower(source, mode, arg == "7", arg == "6"), {"plans": plans}
    width = int(arg)
    fold = Decode(width or 5, mode == "D")
    result = fold.lower(source) if width else source
    if mode == "H":
        pattern = "let block:[u64; 17]=[\nr0,r1,pk0,pk1,pk2,pk3,"
        require(result.count(pattern) == 1, "expected a single H_msg block")
        result = result.replace(pattern, "let block:Array<u64>=array![\nr0,r1,pk0,pk1,pk2,pk3,")
    return result, {"groups": fold.chunks(), "boxed": fold.boxed, "dynamic_message": mode == "H"}


def fixture(log):
    text = log.read_text()
    require("Tests: 2 passed, 0 failed" in text, "invalid fixture outcome")
    rows = re.findall(
        r"\[PASS\] .*?::bench::bench_(verify|baseline)_slh_dsa_128s .*?\n"
        r"\s+sierra gas: (\d+)\s+syscalls: \((.*?)\)",
        text,
    )
    require(len(rows) == 2, "missing pair")
    pair = {name: int(gas) for name, gas, _ in rows}
    return pair["verify"] - pair["baseline"], {name: calls for name, _, calls in rows}


def screen(work, tree, name):
    with (work / f"{name}.build").open("w") as log:
        subprocess.run(
            ["scarb", "build", "-p", "pq_accounts"],
            cwd=tree,
            check=True,
            stdout=log,
            stderr=subprocess.STDOUT,
        )
    with (work / f"{name}.bench").open("w") as log:
        subprocess.run(
            [
                "snforge",
                "test",
                "-p",
                "pqbench_slh_dsa_128s",
                "::bench::",
                "--detailed-resources",
                "--max-threads",
                "1",
            ],
            cwd=tree,
            check=True,
            stdout=log,
            stderr=subprocess.STDOUT,
        )


def summarize(work, reference, baseline_log, names):
    source = original(reference)
    baseline, calls = fixture(baseline_log)
    base = program(reference / CLASS)
    results = {}
    for name in names:
        expected, plan = generate(source, name)
        require((work / name / LANES).read_text() == expected, f"{name} source changed")
        path = work / name / CLASS
        candidate = program(path)
        require(all(candidate[k] == base[k] for k in base if k != "sierra_program"), "interface changed")
        gas, observed = fixture(work / f"{name}.bench")
        require(observed == calls, "fixture syscall counters changed")
        size = path.stat().st_size
        results[name] = {
            "plan": plan,
            "gas": gas,
            "saving": baseline - gas,
            "sierra_bytes": size,
            "within_record_sierra_bytes": size <= 3067612,
            "sierra_felts": len(candidate["sierra_program"]),
            "class_sha256": digest(path),
            "source_sha256": digest(work / name / LANES),
        }
    # A screen is never a certificate. In particular, the account record has other gates.
    return {
        "baseline": baseline,
        "original_sha256": digest(reference / CLASS),
        "candidates": results,
        "status": "fixture screening only",
        "selected": "original",
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, help="trusted baseline with the published patch applied")
    parser.add_argument("output", type=Path, help="new directory outside the source")
    parser.add_argument("--cases", nargs="+", choices=SCREENS, default=SCREENS)
    args = parser.parse_args()
    root, work = args.source.resolve(), args.output.resolve()
    require(not work.is_relative_to(root), "choose an output directory outside the source")
    require(len(set(args.cases)) == len(args.cases), "duplicate candidate")
    require(
        "unstable-add-statements-code-locations-debug-info" not in (root / "Scarb.toml").read_text(),
        "use the uninstrumented source workspace for class size comparisons",
    )
    src = original(root)
    work.mkdir()
    # Use one disposable checkout to avoid retaining a separate build cache per variant.
    tree = work / "original"
    shutil.copytree(root, tree, ignore=shutil.ignore_patterns(".git", "target", "snfoundry_trace"))
    screen(work, tree, "original")
    reference = work / "baseline"
    for path in (CLASS, LANES):
        (reference / path).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(tree / path, reference / path)
    for name in args.cases:
        dest = work / name
        dest.mkdir()
        (dest / LANES).parent.mkdir(parents=True)
        (dest / CLASS).parent.mkdir(parents=True)
        variant, _ = generate(src, name)
        (tree / LANES).write_text(variant)
        try:
            screen(work, tree, name)
            for path in (CLASS, LANES):
                shutil.copyfile(tree / path, dest / path)
        finally:
            (tree / LANES).write_text(src)
    tests = tree / "crates/slh_dsa_128s/tests/reduction.cairo"
    with tests.open("x") as file:
        file.write("\n".join(reduction_tests()) + "\n")
    with (work / "fold.log").open("w") as log:
        subprocess.run(
            ["snforge", "test", "-p", "pqbench_slh_dsa_128s", "::reduction::", "--detailed-resources"],
            cwd=tree,
            check=True,
            stdout=log,
            stderr=subprocess.STDOUT,
        )
    require("Tests: 12 passed, 0 failed" in (work / "fold.log").read_text(), "missing reduction cases")
    result = summarize(work, reference, work / "original.bench", args.cases)
    (work / "screen.json").write_text(json.dumps(result, indent=2) + "\n")


if __name__ == "__main__":
    main()
