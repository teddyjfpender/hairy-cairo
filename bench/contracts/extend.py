"""Exercise more VM calls against the exact artifacts of an earlier verified combined run.

The input report must be trusted or regenerated using reprice.py --compact-arithmetic.
This script checks the saved digests and executes new scenarios. It issues no new proofs.
"""
from __future__ import annotations

import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from budgets import compare_compact  # noqa: E402
from reprice import ROOT, encoded, pair, read, replay, require, resolve, run, select, sha256_file  # noqa: E402


def extend(args, name, original, folder, index):
    module, calls = args.fixtures[name]
    src, entries, stock, path = resolve(args, module, index)
    work = args.saved / name
    new, assembly = work / "new.contract_class.json", work / "new.compiled_contract_class.json"
    program, moved = [work / "bundle" / f"program.{kind}.json" for kind in ("sierra", "entries")]
    require(original == read(work / "result.json") and original["receipt"]["kernel"] is True
            and original["receipt"]["scope"] == "complete" and original["receipt"]["mode"] == "metered"
            and original["module"] == module and original["class_id"] == [replay.identity(read(x)) for x in (path, new)]
            and original["sierra_sha256"] == sha256_file(src) and original["entries_sha256"] == sha256_file(entries),
            "expecting the same completely checked class and programs")
    for artifact in (program, moved):
        require(original["report"]["sha256"][artifact.name] == sha256_file(artifact), "changed program")
    require(original["receipt"]["sierra_sha256"] == sha256_file(program), "receipt belongs to another program")
    scenario = folder / "scenario.json"
    scenario.write_bytes(encoded({"calls": calls, "include_effects": True}))
    a = run(args, scenario, src, entries, stock, path)
    b = run(args, scenario, program, moved, assembly, new)
    require([a["stock_words"], b["stock_words"]] == original["report"]["words"], "class size mismatch")
    pairs = [pair(*row) for row in zip(calls, a["calls"], b["calls"], strict=True)]
    compact = compare_compact(args, work, original, scenario, program, moved, assembly, new, b)
    print(name, len(calls), "calls,", sum(r["steps"][0] > c["steps"] for r, c in zip(pairs, compact, strict=True)),
          "with fewer steps,", sum(r["gas_consumed"][0] > r["gas_consumed"][1] for r in pairs),
          "with lower charges", flush=True)
    return dict(module=module, class_id=original["class_id"], fixture_sha256=sha256(encoded({"calls": calls})).hexdigest(),
                output_sha256=original["compact"]["output_sha256"], calls=pairs, compact_calls=compact)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--runner", type=Path, default=ROOT / "build/runners/release/o2-run")
    parser.add_argument("--ekubo", type=Path)
    parser.add_argument("--decoded", type=Path)
    parser.add_argument("--ecosystem", type=Path, required=True)
    parser.add_argument("--saved", type=Path, required=True)
    parser.add_argument("--report", type=Path, required=True)
    parser.add_argument("--suite", choices=["contracts", "clob", "falcon", "falcon-vectors", "falcon-rotation"],
                        required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    source = read(args.report)
    require(source["format"] == "hc-contract-repriced/v1" and source["cairo"] == replay.TARGET, "wrong report")
    args.only = list(source["contracts"])
    args.fixtures = select(args, parser)
    index = replay.load()
    with tempfile.TemporaryDirectory(prefix="hc-contract-reuse-") as temp:
        results = {name: extend(args, name, row, Path(temp), index)
                   for name, row in source["contracts"].items()}
    doc = {"format": "hc-contract-extension/v1", "cairo": replay.TARGET, "suite": args.suite,
           "report_sha256": sha256_file(args.report), "contracts": results, **args.details}
    with args.out.open("x", encoding="utf-8") as stream:
        stream.write(json.dumps(doc, indent=2, sort_keys=True) + "\n")


if __name__ == "__main__":
    main()
