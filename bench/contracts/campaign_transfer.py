"""Reproduce the SHAKE learning, budget extension and warm-cache controls."""

import argparse
import hashlib
import json
import shutil
from pathlib import Path

from campaign_bench import read, run, summary
from workloads import step


def experiment(portfolio, out):
    out.mkdir(parents=True)
    packages = portfolio / "packages"
    target = out / "variant"
    shutil.copytree(packages / "hashes", target)
    source = target / "src/lib.cairo"
    source.write_text(source.read_text().replace("mod Hashes {", "mod Digest {"))
    for stage, lengths in [("training", [64, 600]), ("validation", [7, 135, 137, 272])]:
        calls = []
        for n in lengths:
            data = bytes((17 * i) % 256 for i in range(n))
            calls.append(
                step("padded", [n, *data], [32, *hashlib.shake_256(data).digest(32)])
            )
        (out / (stage + ".json")).write_text(json.dumps({"calls": calls}))
    original = [
        "run",
        packages / "hashes",
        "--class-name",
        "hash_test_Hashes",
        "--scenario",
        packages / "hashes-train.json",
        "--check",
        packages / "hashes-check.json",
    ]
    run(
        *original,
        "--trials",
        "7",
        "--learn",
        "--cache",
        out / "knowledge",
        "-o",
        out / "lesson",
    )
    run("cache", out / "knowledge", "--export", out / "hints.json")
    run("cache", out / "informed-cache", "--import-hints", out / "hints.json")
    for arm in ("cold", "informed"):
        run(
            "run",
            target,
            "--class-name",
            "hash_test_Digest",
            "--scenario",
            out / "training.json",
            "--check",
            out / "validation.json",
            "--trials",
            "1",
            "--learn",
            "--cache",
            out / (arm + "-cache"),
            "-o",
            out / (arm + "-target"),
        )
    shared = [*original, "--cache", out / "reuse"]
    run(*shared, "--trials", "2", "-o", out / "step1")
    run(*shared, "--trials", "7", "-o", out / "step1", "--resume")
    run(*shared, "--trials", "7", "-o", out / "step2")
    records = [
        read(out / name / "result.json") for name in ["lesson", "step1", "step2"]
    ]
    if (
        len({r["choices"]["fastest"] for r in records}) != 1
        or records[1]["resumed"] != 2
        or records[2]["builds"]
    ):
        raise ValueError("resume or cache mismatch")
    sha = records[2]["choices"]["fastest"]
    run(
        *shared,
        "--recipe",
        out / "step2/frontier" / sha / "recipe.json",
        "--ablate",
        "--trials",
        "7",
        "-o",
        out / "ablated",
    )
    run("cache", out / "reuse", "--report", out / "cache.json")
    results = {
        name: summary(out / name)
        for name in [
            "lesson",
            "cold-target",
            "informed-target",
            "step1",
            "step2",
            "ablated",
        ]
    }
    (out / "summary.json").write_text(json.dumps(results, indent=2) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("portfolio", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    experiment(args.portfolio.resolve(), args.output.resolve())
