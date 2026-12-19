"""Fail closed on any untyped program or unbridged operation.

Run through make production-preflight, which rebuilds both coverage reports
first. This is a necessary coverage condition only. Passing cannot mint a
source, class or deployment certificate.
"""
import argparse
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_automatic_coverage as auto  # noqa: E402
import check_math_coverage as math  # noqa: E402


def gaps(coverage, catalog, evidence, checker):
    auto.ensure(coverage["format"] == "hc-automatic-coverage/v1" and coverage["mode"] == "metered"
                and coverage["production"] is False and coverage["checker_sha256"] == auto.digest(checker)
                and set(coverage["profiles"]) == set(auto.MANIFESTS), "missing or stale checker or profile")
    issues = []
    for version, profile in coverage["profiles"].items():
        base = auto.LEGACY if version == "2.19.6" else auto.CURRENT
        cases = auto.pinned(version, base)
        auto.ensure(profile["manifest_sha256"] == auto.MANIFESTS[version][0], "profile identity")
        rows = profile["cases"]
        auto.check_floor(version, cases, rows)
        for row in rows:
            name = row["case"]
            program = json.loads((base / name / "program.sierra.json").read_bytes())
            auto.ensure((row["functions"], row["statements"]) ==
                        (len(program["funcs"]), len(program["statements"])), f"{name} scope differs")
            if row["status"] != "typed" or row["signature_refusals"] != []:
                issues.append(f"{version}/{name}: incomplete typing")
            proof = row.get("source_proof", {})
            source = auto.digest(base / name / "program.cairo")
            if (proof.get("sha256", {}).get("source") != source or
                    proof.get("native", {}).get("sha256", {}).get("source") != source):
                issues.append(f"{version}/{name}: missing paired source proof")
    ids = math.names("catalog", catalog["ids"])
    proved = math.names("constructive witnesses", evidence["disjoint_groups"]["bridge_and_local_witness"])
    auto.ensure(catalog["upstream"] == evidence["upstream"] == math.VERSION and
                len(ids) == 288 and proved <= ids, "wrong mathematical inventory")
    issues.extend(f"{name}: missing bridge" for name in sorted(ids - proved))
    return issues


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("coverage", type=Path)
    parser.add_argument("checker", type=Path)
    args = parser.parse_args()
    issues = gaps(json.loads(args.coverage.read_bytes()), json.loads(math.CATALOG.read_bytes()),
                  json.loads(math.REPORT.read_bytes()), args.checker)
    if issues:
        raise SystemExit("Open coverage obligations\n" + "\n".join(issues))
    print("Coverage preflight passed. Class-level preservation and release review remain separate.")


if __name__ == "__main__":
    main()
