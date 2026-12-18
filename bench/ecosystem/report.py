"""Validate the non-Dojo corpus and summarize existing evidence without running a compiler."""
from __future__ import annotations

import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re
from statistics import median

HERE = Path(__file__).resolve().parent
TARGET = "2.22.0"
RECORD = ("sierra_sha256", "entry_statements", "field_sha256", "statements",
          "words", "hint_pcs", "ordinary_matches_class")
DIGEST = re.compile("[0-9a-f]{64}")
CODE = re.compile(r"[A-Za-z0-9_.-]+")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def read_rows(path):
    return [json.loads(line) for line in path.read_bytes().splitlines()]


def index(rows, key):
    result = {}
    for row in rows:
        identity = key(row)
        require(identity not in result, f"duplicate key {identity}")
        result[identity] = row
    return result


def relative(path):
    return all(part not in ("", ".", "..") and CODE.fullmatch(part) for part in path.split("/"))


def validate_sources(sources):
    require(sources["format"] == "hc-ecosystem/v1" and sources["backend"] == TARGET, "unexpected profile")
    for repo, pin in sources["repositories"].items():
        require(repo.count("/") == 1 and relative(repo) and "dojo" not in repo.lower()
                and repo.split("/")[0] in sources["scanned"], f"invalid repository {repo}")
        require(re.fullmatch("[0-9a-f]{40}", pin["rev"]) and DIGEST.fullmatch(pin["source_sha256"]),
                f"invalid source pin for {repo}")
    expected = {}
    for key, project in sources["projects"].items():
        repo, path = project["repo"], project["manifest"]
        require(repo in sources["repositories"] and relative(path) and path.split("/")[-1] == "Scarb.toml"
                and relative(key) and "/" not in key and "dojo" not in (path + key).lower(),
                f"invalid project {key}")
        builds = project["builds"]
        require({"current", "stock"} <= builds.keys() <= {"stock", "pinned", "current", "compatible", "ported"},
                f"incomplete build matrix for {key}")
        for tag, build in builds.items():
            require(re.fullmatch(r"[0-9]+\.[0-9]+\.[0-9]+", build["scarb"]), f"invalid Scarb version {key}")
            require(("dev" in build) != ("failure" in build), f"missing or contradictory build result {key}")
            if tag in ("current", "compatible", "ported"):
                require(build["scarb"] == TARGET, f"wrong version for {tag}/{key}")
            if tag in ("current", "stock"):
                require(not build.get("edits") and not build.get("ignore_version"), f"modified original {key}")
            if "lock" in build:
                h = build["lock"]
                require(DIGEST.fullmatch(h), f"invalid lock id {key}")
                lock = (HERE / "locks" / f"{h}.lock").read_bytes()
                require(sha256(lock).hexdigest() == h and b"dojo" not in lock.lower(), f"bad lock for {key}")
            for profile in ("dev", "release"):
                count = build.get(profile, 0)
                require(type(count) is int and count >= 0 and not (count and "failure" in build),
                        f"invalid {profile} count for {key}")
                if count:
                    expected[key, tag, profile] = count
    return expected


def output_key(r):
    return r["project"], r["build"], r["profile"], r["file"]


def validate_receipt(doc, pin):
    require(doc["format"] == "hc-check/sierra-casm/v1" and doc["mode"] == "metered"
            and doc["scope"] == "complete" and doc["kernel"] is True, "missing strict metered receipt")
    require(doc["sierra_sha256"] == pin["sierra_sha256"], "receipt bound to another Sierra program")
    for name in ("meta", "sierra", "costs", "certificate", "casm"):
        require(DIGEST.fullmatch(doc[name + "_sha256"]), f"bad receipt hash for {name}")


def accepted(pin):
    return "offset_overflow" not in pin


def load():
    sources = json.loads((HERE / "sources.json").read_bytes())
    expected = validate_sources(sources)
    outputs = read_rows(HERE / "outputs.jsonl")
    keys = index(outputs, output_key)
    require(Counter(k[:3] for k in keys) == expected, "missing or extra Scarb outputs")
    for row in outputs:
        require(relative(row["file"]) and "/" not in row["file"] and
                "dojo" not in (row["file"] + row["module"]).lower(), "unapproved output")
        if row["build"] in ("current", "compatible", "ported"):
            require(row["compiler"] == TARGET and row["sierra"] == "1.10.0", "unexpected class version")
        if "packaged" in row:
            require(row["packaged"] in {"identical", "different-hints"} and
                    (row["compiler"] != TARGET or row["packaged"] == "identical"), "class parity failure")
    pins = index(read_rows(HERE / "inputs.jsonl"), lambda p: p["id"])
    require({o["id"] for o in outputs} == pins.keys(), "unaccounted input or missing class")
    for h, p in pins.items():
        require(DIGEST.fullmatch(h), f"bad class digest {h}")
        if accepted(p):
            require(set(p) == {"id", "entries_sha256", *RECORD}, f"unexpected parity fields {h}")
            for k in ("entries_sha256", "field_sha256", "sierra_sha256"):
                require(DIGEST.fullmatch(p[k]), f"bad {k} in {h}")
            for k in ("statements", "words", "hint_pcs", "entry_statements"):
                require(type(p[k]) is int and p[k] >= 0, f"invalid {k} in {h}")
            require(type(p["ordinary_matches_class"]) is bool, "invalid entry comparison")
        else:
            require(set(p) == {"id", "offset_overflow"} and type(p["offset_overflow"]) is int
                    and p["offset_overflow"] >= 0, f"unclassified refusal {h}")
    receipts = index(read_rows(HERE / "receipts.jsonl"), lambda r: r["id"])
    for h, r in receipts.items():
        require(h in pins and accepted(pins[h]), f"receipt for unknown or refused input {h}")
        validate_receipt(r, pins[h])
    return sources, outputs, pins, receipts


def workload(pin):
    return pin["sierra_sha256"], pin["entries_sha256"]


def pilot(row):
    # The original one-round pass preceded the release builds and the
    # Golden Token and Beast Mode dependency repairs on the new profile.
    return row["profile"] == "dev" and not (row["build"] == "ported" and
            row["project"] in {"Provable-Games__golden-token", "Provable-Games__loot-survivor-beast-mode"})


def representatives(pins, outputs):
    chosen = {}
    for h in sorted({r["id"] for r in outputs}):
        if accepted(pins[h]):
            chosen.setdefault(workload(pins[h]), h)
    return set(chosen.values())


def validate_samples(rows, pins, expected, rounds):
    actual = index(rows, lambda r: r["name"])
    require(actual.keys() == expected and expected, "incomplete benchmark inventory")
    for h, r in actual.items():
        require(r["cairo"] == TARGET and accepted(pins[h]), "benchmark version or refusal mismatch")
        require(all(type(r[k]) is type(pins[h][k]) and r[k] == pins[h][k] for k in RECORD),
                f"unmatched evidence for {h}")
        pairs = r["pairs_ns"]
        require(type(rounds) is int and rounds > 0 and len(pairs) == rounds and all(
            isinstance(p, list) and len(p) == 2 and all(type(x) is int and x > 0 for x in p)
            for p in pairs), f"invalid paired nanoseconds for {h}")
    return actual


def totals(rows):
    """One summed time per round, paired order is always [Cairo, local]."""
    samples = [r["pairs_ns"] for r in rows]
    a, b = (median(sum(p[side] for p in batch) for batch in zip(*samples, strict=True)) / 1e6
            for side in (0, 1))
    wins = sum(x > y for batch in samples for x, y in batch)
    medians = sum(median(x for x, _ in batch) > median(y for _, y in batch) for batch in samples)
    return a, b, medians, wins, sum(map(len, samples))


def groups(sources, rows):
    yield "All", rows
    for org in sources["scanned"]:
        yield org, [r for r in rows if r["project"].startswith(org + "__")]
    for word, label in ((True, "Mock"), (False, "Other")):
        yield label, [r for r in rows if ("mock" in r["module"].lower()) == word]


def timing(sources, outputs, pins, path, rounds):
    expected = representatives(pins, outputs)
    result = validate_samples(read_rows(path), pins, expected, rounds)
    print("\n| Group | Inputs | Stock ms | Local ms | Less time | Lower median | Pairs won |")
    print("|---|---:|---:|---:|---:|---:|---:|")
    for label, group in groups(sources, outputs):
        # An input shared by two groups contributes once within each group.
        keys = {workload(pins[r["id"]]) for r in group if accepted(pins[r["id"]])}
        rows = [v for h, v in result.items() if workload(pins[h]) in keys]
        if rows:
            a, b, faster, wins, n = totals(rows)
            print(f"| {label} | {len(rows)} | {a:.3f} | {b:.3f} | {(1-b/a):.2%} | "
                  f"{faster}/{len(rows)} | {wins:,}/{n:,} |")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--timings", type=Path, help="require the full, deduplicated workload set")
    parser.add_argument("--rounds", type=int, default=20)
    args = parser.parse_args()
    sources, outputs, pins, receipts = load()
    print("| Group | Outputs | Distinct | Matched | Words | Hint PCs | Complete |")
    print("|---|---:|---:|---:|---:|---:|---:|")
    for label, rows in (*groups(sources, outputs), ("Release", [x for x in outputs if x["profile"] == "release"])):
        ids = {o["id"] for o in rows}
        ok = [pins[h] for h in ids if accepted(pins[h])]
        print(f"| {label} | {len(rows)} | {len(ids)} | {len(ok)} | {sum(p['words'] for p in ok):,} | "
              f"{sum(p['hint_pcs'] for p in ok):,} | {len(ids & receipts.keys())} |")
    print(f"\n{len(representatives(pins, outputs))} distinct decoded workloads")
    print("\nOne-round preflight")
    timing(sources, [r for r in outputs if pilot(r)], pins, HERE / "preflight.jsonl", 1)
    if args.timings:
        print(f"\nFull {args.rounds}-round comparison")
        timing(sources, outputs, pins, args.timings, args.rounds)


if __name__ == "__main__":
    main()
