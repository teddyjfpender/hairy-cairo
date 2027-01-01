"""Combine the pinned BookManager source winner and generated storage edits."""

import argparse
import json
import sys
import tempfile
from pathlib import Path

tools = Path(__file__).resolve().parent
sys.path.insert(0, str(tools.parents[1] / "rs/hc-cli/src/campaign"))
from foundry import Harness
from history import Store, atomic, digest, require
from measure import HC, Project, Runner, compare, copy, run, verify
from proofs import HEADER, check, state_evidence
from reuse import bitmaps, projections
from search import apply, score


def claims(package, original, candidate):
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp) / "pkg"
        copy(package.resolve(), root)
        h = Harness(Project(root), "BookManager")
        tests = h.replay(original, "book_manager::test_claim", False)
        sc = [{"foundry_test": name, "calls": rows} for name, rows in tests.items()]
        require(len(sc) == 3, "incomplete claims")
        result = {}
        for key, raw in [("original", original), ("candidate", candidate)]:
            m = h.measure(raw, sc)
            result[key] = {
                "sha": digest(raw),
                "gas": sum(c["gas"] for c in m["calls"]),
                "calls": len(m["calls"]),
            }
        return result


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("output", type=Path)
    p.add_argument("--book", type=Path, required=True)
    p.add_argument("--scenarios", type=Path, required=True)
    p.add_argument("--claims", type=Path, help="standalone cairo-clob test workspace")
    args = p.parse_args()
    out = args.output.resolve()
    out.mkdir(parents=True)
    root = out / "project"
    copy(args.book.resolve(), out / "original")
    copy(out / "original", root)
    run("git", "apply", tools / "clob-core.patch", cwd=root)
    cat = json.loads(run(HC, "campaign", "catalog", root))
    edits = [*projections(cat, root), *bitmaps(cat, root)]
    require(len(edits) == 2, "both rules")
    atomic(out / "reuse.patch", apply(root, {}, edits))
    raw = Project(root).build("clober_cairo_BookManager")
    print("built", digest(raw), flush=True)
    folder = out / "sierra"
    final = verify(raw, folder)
    print("checked", digest(final), flush=True)
    train, held = [
        [json.loads((args.scenarios / (n + ".json")).read_bytes()) for n in ns]
        for ns in [["book", "trade"], ["rollback", "levels", "fifo", "mixed"]]
    ]
    r = Runner(Store(out / "cache"))
    orig = Project(out / "original").build("clober_cairo_BookManager")
    report = {"original": digest(orig), "patched": digest(raw), "final": digest(final)}
    for n, sc in [("training", train), ("validation", held)]:
        a = r.measure(orig, sc)
        b = r.measure(final, sc)
        report[n] = {"before": score(a, {}), "after": score(b, {})}
        compare(a, b, "reuse-bitmap")
        cheaper = sum(
            x["gas"] > y["gas"] for x, y in zip(a["calls"], b["calls"], strict=True)
        )
        report[n].update(
            cheaper=cheaper, tied=len(a["calls"]) - cheaper, words=b["words"]
        )
        print(n, score(a, {})["total"], score(b, {})["total"], b["words"], flush=True)
        atomic(out / "report.json", report)
    text, proof = state_evidence(
        orig,
        final,
        {
            "read_policy": "reuse-bitmap",
            "total": report["training"]["after"]["total"],
            "validation": report["validation"]["after"],
        },
        [train, held],
    )
    report["proof"] = {**proof, **check(text)}
    atomic(out / "state.lean", (HEADER + text).encode())
    atomic(out / "report.json", report)
    print("state proved", proof["removed"])
    if args.claims:
        atomic(out / "claims.json", claims(args.claims, orig, final))


if __name__ == "__main__":
    main()
