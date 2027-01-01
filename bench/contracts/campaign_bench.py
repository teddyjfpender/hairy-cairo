"""Repeat the campaign portfolio using fresh artifacts and audit each winner."""

import argparse
import json
import os
import subprocess
from pathlib import Path

import campaign_cases


def read(path):
    return json.loads(path.read_bytes())


def summary(folder):
    r = read(folder / "result.json")

    def point(x):
        return {
            k: x[k]
            for k in ("sha", "total", "weighted", "worst", "words", "bytes", "felts")
        }

    return dict(
        **{
            k: r[k]
            for k in (
                "training_calls",
                "validation_calls",
                "trials",
                "builds",
                "rejected",
                "choices",
                "seconds",
                "build_seconds",
                "first_improvement_seconds",
            )
        },
        withheld=len(r["withheld"]),
        baseline=point(r["baseline"]),
        validation_baseline=r["validation_baseline"]["total"],
        frontier=[
            dict(
                **point(x),
                operation=x["operation"],
                experimental=x.get("experimental", False),
                validation=x["validation"]["total"],
                sierra_from=x.get("verified_from"),
                arithmetic=[y["arithmetic"] for y in x.get("certificates", [])],
            )
            for x in r["frontier"]
        ],
    )


def run(*cmd):
    subprocess.run([os.getenv("HC", "hc"), "campaign", *cmd], check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--hash-source", type=Path)
    parser.add_argument("--ekubo", type=Path)
    args = parser.parse_args()
    out = args.output.resolve()
    out.mkdir(parents=True)
    root = out / "packages"
    campaign_cases.cases(root)
    cases = {
        name: (name + "_Test", 2, ["--require-arithmetic"])
        for name in ("lanes62", "lanes43", "lanes31")
    }
    cases.update(
        loan=("loan_Test", 3, ["--require-arithmetic"]),
        prices=("prices_Test", 3, ["--require-arithmetic"]),
        reserve=("reserve_Test", 5, ["--storage-model"]),
        fold=("fold_test_Sum", 5, []),
    )
    if args.hash_source:
        campaign_cases.hashes(root, args.hash_source)
        cases["serialization"] = ("hash_test_Hashes", 1, ["--rule", "big-endian-bytes"])
        cases["hashes"] = ("hash_test_Hashes", 7, [])
    if args.ekubo:
        cases["ekubo"] = ("ekubo_Core", 6, ["--source", "src/math"])
    results = {}
    for name, (artifact, budget, opts) in cases.items():
        folder = out / name
        project = (
            args.ekubo
            if name == "ekubo"
            else root / ("hashes" if name == "serialization" else name)
        )
        run(
            "run",
            project,
            "--class-name",
            artifact,
            "--scenario",
            root / (name + "-train.json"),
            "--check",
            root / (name + "-check.json"),
            "--trials",
            str(budget),
            "--cache",
            out / "cache",
            "-o",
            folder,
            *opts,
        )
        r = read(folder / "result.json")
        for sha in dict.fromkeys(
            [r["choices"]["fastest"], *r.get("experimental_choices", {}).values()]
        ):
            run(
                "audit",
                project,
                folder / "frontier" / sha,
                "--report",
                folder / (sha + ".audit.json"),
            )
        results[name] = summary(folder)
        (out / "summary.json").write_text(json.dumps(results, indent=2) + "\n")


if __name__ == "__main__":
    main()
