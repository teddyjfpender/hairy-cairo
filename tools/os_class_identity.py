"""Compare December Sierra identifiers and selector sets with the cached RPC corpus."""
import argparse
from collections import Counter
import gzip
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
import os_corpus as corpus  # noqa: E402
from os_corpus import canonical, felt, require  # noqa: E402

VERSION = "cairo-lang 2.22.0"
RESULTS_SHA256 = "9472cf588e0aae595cb378292d0224c627086f8aa03577f82c87c854e0245c31"


def read(cache, key):
    return json.loads(gzip.decompress((cache / f"{key}.json.gz").read_bytes()))


def selectors(source):
    # Keep function_idx and the original ordering in the hash input. The CASM has offsets instead.
    require(source.get("contract_class_version") == "0.1.0", "unexpected class version")
    require(isinstance(source.get("abi"), str), "need original ABI text")
    program = source["sierra_program"]
    require(isinstance(program, list) and program, "missing Sierra words")
    for word in program:
        felt(word)
    groups = source["entry_points_by_type"]
    require(set(groups) == set(corpus.KINDS), "unexpected entry groups")
    points = set()
    for kind, name in enumerate(corpus.KINDS):
        for row in groups[name]:
            idx = row["function_idx"]
            require(type(idx) is int and 0 <= idx < 2**64, "invalid function index")
            pair = kind, felt(row["selector"])
            require(pair not in points, "duplicate Sierra selector")
            points.add(pair)
    return points


def compiled_input(casm):
    # As in os_corpus.class_code, [0] indicates no usable segmentation. Never hash an empty segment.
    if casm.get("bytecode_segment_lengths") == [0]:
        casm = casm.copy()
        del casm["bytecode_segment_lengths"]
    return casm


def query(oracle, command, data):
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "class.json"
        path.write_bytes(canonical(data))
        return subprocess.check_output([oracle, command, path], text=True).strip()


def check(oracle, key, source, casm, pinned):
    require(set(casm["entry_points_by_type"]) == set(corpus.KINDS), "unexpected CASM entry groups")
    require(corpus.class_table(casm) == pinned and not pinned[0], "CASM differs from class inventory")
    points = selectors(source)
    require(points == set(pinned[2]), "Sierra and CASM selector sets differ")
    require(felt(query(oracle, "class-hash", source)) == key, f"wrong Sierra hash for {key}")
    compiled = json.loads(query(oracle, "compiled-class-hash", compiled_input(casm)))
    require(set(compiled) == {"blake2s", "poseidon"}, "missing compiled hash")
    return dict(class_hash=key, abi_sha256=hashlib.sha256(source["abi"].encode()).hexdigest(),
                sierra_words=len(source["sierra_program"]), casm_words=pinned[1].length,
                entries={name: len(rows) for name, rows in source["entry_points_by_type"].items()},
                compiled={name: felt(value) for name, value in compiled.items()})


def checked_inventory(cache):
    header = [int(word, 16) for word in json.loads(corpus.BINDING.read_text())["output"][:7]]
    require(header[6] == int(json.loads(corpus.SNAPSHOT.read_text())["os"], 16), "Core OS differs")
    manifest, _, entries = corpus.inventory(cache, header)
    classes = corpus.read_classes(cache, {row[0] for block in entries.values() for row in block})
    manifest.update(corpus.class_inventory(entries, classes))
    require(manifest == json.loads(corpus.PIN.read_text()), "December RPC corpus differs")
    return header[3], classes, entries


def get_source(directory, key, height, url):
    path = directory / f"{key}.json.gz"
    if not path.exists():
        require(url, "missing cached Sierra class, use --starknet")
        source = corpus.rpc(url, "starknet_getClass", [{"block_number": height}, key])
        selectors(source)
        directory.mkdir(parents=True, exist_ok=True)
        with path.open("xb") as out:
            out.write(gzip.compress(canonical(source), mtime=0))
    return read(directory, key)


def summarize(classes, entries, results):
    expected = {name for name, (legacy, _, _) in classes.items() if not legacy}
    require(set(results) == expected, "incomplete class set")
    observed, counts = set(), Counter()
    for events in entries.values():
        for name, kind, selector, *_ in events:
            if name in expected:
                require((kind, selector) in classes[name][2], "RPC entry absent from checked class")
                observed.add((name, kind, selector))
                counts["matched_casm_nodes"] += 1
            else:
                require(classes[name][0], "unknown class")
                counts["excluded_legacy_nodes"] += 1
    totals = Counter()
    for name, row in results.items():
        require(name == row["class_hash"], "mismatched class row")
        totals.update(row["entries"])
    observed_counts = Counter(corpus.KINDS[kind] for _, kind, _ in observed)
    return dict(classes=len(expected), excluded_legacy_classes=len(classes)-len(expected),
                sierra_words=sum(row["sierra_words"] for row in results.values()),
                casm_words=sum(row["casm_words"] for row in results.values()),
                entry_counts=dict(totals), distinct_rpc_entries=len(observed),
                distinct_by_type={kind: observed_counts[kind] for kind in corpus.KINDS}, **counts,
                results_sha256=hashlib.sha256(canonical(results)).hexdigest())


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--cache", type=Path, required=True, help="existing December corpus cache")
    parser.add_argument("--sierra", type=Path, required=True, help="separate directory for getClass results")
    parser.add_argument("--starknet", help="archive RPC 0.10 to retrieve missing classes")
    parser.add_argument("--oracle", type=Path, required=True, help="trusted hc-oracle from this checkout")
    parser.add_argument("--report", type=Path, help="new local JSON file with per-key hashes")
    args = parser.parse_args()
    require(args.cache.resolve() != args.sierra.resolve(), "use separate Sierra and CASM caches")
    version = subprocess.check_output([args.oracle, "version"], text=True).strip()
    require(version == VERSION, "unexpected oracle version")
    height, classes, entries = checked_inventory(args.cache)
    results, normalized = {}, []
    for key, pinned in sorted(classes.items()):
        if pinned[0]:
            continue
        source = get_source(args.sierra, key, height, args.starknet)
        casm = read(args.cache, key)
        if casm.get("bytecode_segment_lengths") == [0]:
            normalized.append(key)
        results[key] = check(args.oracle, key, source, casm, pinned)
    summary = summarize(classes, entries, results)
    require(summary["results_sha256"] == RESULTS_SHA256, "class identity inventory differs")
    report = dict(height=height, oracle=version, summary=summary, normalized_zero_lengths=normalized,
                  classes=results, state_binding="unchecked", compilation_equivalence="unchecked")
    if args.report:
        with args.report.open("x", encoding="utf-8") as out:
            json.dump(report, out, indent=2, sort_keys=True)
            out.write("\n")
    print(json.dumps(dict(height=height, normalized_zero_lengths=len(normalized), **summary), sort_keys=True))
    print("RPC class identity only. State and compilation correspondence remain open.")


if __name__ == "__main__":
    main()
