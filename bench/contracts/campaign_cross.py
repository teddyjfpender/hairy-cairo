"""Measure ranking transfer from Ekubo math to a separate BookManager workspace."""

import argparse
import json
from pathlib import Path

import campaign_cases
from campaign_bench import read, run, summary
from campaign_proofs import abi, book_inputs


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("output", type=Path)
    p.add_argument("--ekubo", type=Path, required=True)
    p.add_argument("--book", type=Path, required=True)
    p.add_argument("--scenarios", type=Path, required=True)
    args = p.parse_args()
    out = args.output.resolve()
    out.mkdir(parents=True)
    campaign_cases.cases(out / "fixtures")
    run(
        "run",
        args.ekubo,
        "--class-name",
        "ekubo_Core",
        "--source",
        "src/math",
        *abi(out / "fixtures", "ekubo"),
        "--learn",
        "--trials",
        "6",
        "--cache",
        out / "amm-db",
        "-o",
        out / "amm",
    )
    run("cache", out / "amm-db", "--export", out / "amm.json")
    run("cache", out / "informed-db", "--import-hints", out / "amm.json")
    for arm in ["cold", "informed"]:
        run(
            "run",
            args.book,
            "--class-name",
            "clober_cairo_BookManager",
            "--source",
            "src/libraries",
            "--source",
            "src/utils",
            "--source",
            "src/book_manager.cairo",
            *book_inputs(args.scenarios),
            "--trials",
            "5",
            "--live",
            "--cache",
            out / (arm + "-db"),
            "--learn",
            "-o",
            out / arm,
        )
    a, b = [read(out / arm / "campaign.json") for arm in ("cold", "informed")]
    if any(a[k] != b[k] for k in ("model", "training", "validation")):
        raise ValueError("unmatched comparison")
    (out / "report.json").write_text(
        json.dumps({k: summary(out / k) for k in ["amm", "cold", "informed"]}, indent=2)
        + "\n"
    )


if __name__ == "__main__":
    main()
