"""Rebuild all or selected Sierra classes and compare their bodies and complete entry tables."""
import argparse
import json
import os
from pathlib import Path
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_contract_class as contracts  # noqa: E402
import os_class_identity as identity  # noqa: E402
import os_corpus as corpus  # noqa: E402
from os_corpus import felt, require  # noqa: E402


def compare(expected, compiled):
    old, code, table = expected
    require(not old, "legacy class has no Sierra rebuild")
    _, actual, entries = corpus.class_table(compiled)
    differences = []
    if code.digest != actual.digest:
        differences.append("bytecode")
    if [(i, n) for i, n, _ in code.heads] != [(i, n) for i, n, _ in actual.heads]:
        differences.append("segmentation")
    if tuple(table.items()) != tuple(entries.items()):
        differences.append("selector, offset or builtin order")
    require(not differences, "different " + " / ".join(differences))
    return dict(words=code.length, entries=len(table), segment_heads=len(code.heads))


def inputs(args):
    if args.historical:
        pin = json.loads(corpus.HISTORY.read_text())
        height, keys = pin["blocks"][1], pin["class_hashes"]
        if args.starknet:
            args.cache.mkdir(parents=True, exist_ok=True)
            corpus.pull_classes(args.starknet, args.cache, keys, height)
        classes = corpus.read_classes(args.cache, keys)
        require(corpus.class_inventory({}, classes)["classes_sha256"] == pin["classes_sha256"],
                "historical class inventory differs")
    else:
        height, classes, _ = identity.checked_inventory(args.cache)
    eligible = sorted(k for k, (old, _, _) in classes.items() if not old)
    selected = [felt(key) for key in args.class_hash] if args.class_hash else eligible
    if args.smallest is not None:
        require(1 <= args.smallest <= len(eligible), "invalid sample size")
        lengths = [(len(identity.get_source(args.sierra, k, height, args.starknet)["sierra_program"]), k)
                   for k in eligible]
        selected = [k for _, k in sorted(lengths)[:args.smallest]]
    require(selected and len(set(selected)) == len(selected) and set(selected) <= set(eligible),
            "unknown, legacy or duplicate class")
    return height, classes, selected


def finished(job, row):
    require(not job["l1_handler"], "finished-call check excludes L1 handlers")
    require(row["ok"], row.get("reason", "class refused"))
    expected = [(kind, *point) for kind in ("external", "constructor") for point in job[kind]]
    actual = [(r["kind"], r["selector"], r["function"], r["offset"]) for r in row["entries"]]
    require(expected and actual == expected, "finished-call rows differ from class")
    refused = [r for r in row["entries"] if r["reason"]]
    return dict(finished_class="conditional" if row["whole"] and not refused else "incomplete",
                accepted_entries=len(actual)-len(refused), entry_results=row["entries"])


def rebuild(args, folder, key, expected, height):
    source = identity.get_source(args.sierra, key, height, args.starknet)
    require(identity.selectors(source) == set(expected[2]), "source selector mismatch")
    require(felt(identity.query(args.oracle, "class-hash", source)) == key, "Sierra hash mismatch")
    # Only parse the ABI after hashing the exact network string.
    artifact = folder / "source.json"
    artifact.write_text(json.dumps(dict(source, abi=json.loads(source["abi"]))))
    work = folder / "class"
    if args.require_complete:
        job, _ = contracts.compile_class(args, artifact, work)
        if not job["upstream_code"]:
            stock = json.loads((work / "compiled.json").read_bytes())["bytecode"]
            ours = json.loads(Path(job["casm"]).read_bytes())["bytecode"]
            changed = [i for i, (a, b) in enumerate(zip(stock, ours))
                       if int(a, 16) != int(b) % corpus.PRIME]
            raise ValueError(f"hc and upstream words differ, sizes {len(ours)} and {len(stock)}, "
                             f"{len(changed)} changes in common range, first offsets {changed[:10]}")
        require((work / "receipt.json").stat().st_size, "missing strict receipt")
    else:
        work.mkdir()
        contracts.call(args.oracle, "class-casm", artifact, "-o", work / "compiled.json")
    out = compare(expected, json.loads((work / "compiled.json").read_text()))
    out["strict_receipt"] = args.require_complete
    out["finished_class"] = "unchecked"
    if args.require_finished:
        (_, row), = contracts.survey([(key, job)])
        out.update(finished(job, row))
    return out


def main():
    p = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    for name in ("cache", "sierra", "oracle", "hc", "hs", "checker"):
        p.add_argument("--" + name, type=Path, required=name in ("cache", "sierra", "oracle"))
    p.add_argument("--historical", action="store_true", help="only the seven September classes")
    p.add_argument("--starknet", help="fetch missing artifacts from a public Starknet archive RPC")
    choice = p.add_mutually_exclusive_group()
    choice.add_argument("--class-hash", action="append", help="restrict to this hash, repeat for more")
    choice.add_argument("--smallest", type=int, help="sample the shortest Sierra programs, ties by hash")
    p.add_argument("--require-complete", action="store_true", help="also require strict dual-backend receipts")
    p.add_argument("--require-finished", action="store_true", help="also require every entry in finished-calls")
    args = p.parse_args()
    if args.require_finished:
        args.require_complete = True
    if args.require_complete:
        if not (args.hc and args.hs and args.checker):
            p.error("strict checks require --hc, --hs and --checker")
        os.environ.update(HC_HS=str(args.hs.resolve()), HC_CHECK=str(args.checker.resolve()),
                          HC_ORACLE=str(args.oracle.resolve()))
    require(args.cache.resolve() != args.sierra.resolve(), "use separate class directories")
    require(contracts.call(args.oracle, "version").strip() == identity.VERSION, "unexpected oracle")
    height, classes, selected = inputs(args)
    failed = 0
    for key in selected:
        row = dict(height=height, class_hash=key, profile="historical" if args.historical else "december")
        try:
            with tempfile.TemporaryDirectory() as tmp:
                row.update(rebuild(args, Path(tmp), key, classes[key], height))
                require(row["finished_class"] != "incomplete", "finished-call coverage incomplete")
        except (ValueError, OSError) as error:
            failed += 1
            row["error"] = str(error)
        print(json.dumps(row, sort_keys=True), flush=True)
    print(json.dumps(dict(checked=len(selected), failed=failed, total_classes=len(classes),
                          excluded_legacy=sum(int(old) for old, _, _ in classes.values()),
                          deployment_correspondence="open")))
    return int(failed > 0)


if __name__ == "__main__":
    sys.exit(main())
