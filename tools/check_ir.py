"""Compare independent optimizer inputs and round-trip them through the pinned assembler.

Usage: python3 -I tools/check_ir.py RUST HASKELL O2_RUN
"""
from __future__ import annotations

from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_sierra import CORPUS, ROOT, casm  # noqa: E402


def compile_cmd(*argv):
    return subprocess.run(argv, capture_output=True, timeout=60,
                          env=dict(os.environ, HC_ORACLE="/unavailable/hc-oracle"))


def compare(case, src, work, bins):
    rust, hs, runner = bins
    work.mkdir()
    gas = src.suffix == ".json"
    reference = work / "reference"
    expected = None
    for binary in (rust, hs):
        assembly = work / f"{binary.name}.casm"
        ir = work / f"{binary.name}.ir"
        action = [binary, "compile-sierra", src, "-o", assembly]
        if not gas:
            sierra = work / f"{binary.name}.sierra.json"
            action = [binary, "compile-cairo", src, "-o", sierra, "--no-gas", "--casm", assembly]
        else:
            sierra = src
        ref = compile_cmd(runner, "casm", sierra, "-o", reference, "--gas") if gas else None
        actual = compile_cmd(*action, "--o2-ir", ir)
        if not gas:
            ref = compile_cmd(runner, "casm", sierra, "-o", reference)
        if ref.returncode:
            # The optimizer IR cannot represent data tails, QM31 or BLAKE2s.
            if not (gas and (b"constant segments" in ref.stderr or b"unsupported instruction" in ref.stderr)
                    and actual.returncode == 3 and b"o2-casm/v0 cannot represent" in actual.stderr
                    and not ir.exists() and not assembly.exists()):
                raise ValueError(f"{case} {binary.name}: {ref.stderr[:210]!r} vs {actual.stderr[:210]!r}")
            continue
        if actual.returncode:
            raise ValueError(f"{case} {binary.name}: {actual.stderr[:350]!r}")
        doc = casm(ir)
        ref_doc = casm(reference)
        if doc != ref_doc:
            fields = [k for k in set(doc) | set(ref_doc) if doc.get(k) != ref_doc.get(k)]
            mismatch = next(((a, b) for a, b in zip(doc["instructions"], ref_doc["instructions"]) if a != b), "")
            raise ValueError(f"{case} {binary.name} differs in {fields}: {str(mismatch)[:800]}")
        if expected is not None and expected != doc:
            raise ValueError(f"{case}: producers disagree")
        if expected is None:
            assembled = work / "roundtrip"
            subprocess.run([runner, "artifact", ir, "-o", assembled], capture_output=True, check=True)
            if casm(assembled) != casm(assembly):
                raise ValueError(f"{case}: reassembly lost bytecode, text or hints")
        local = work / f"{binary.name}.reassembled"
        status = compile_cmd(rust, "assemble-ir", ir, "-o", local)
        if status.returncode or casm(local) != casm(assembly):
            raise ValueError(f"{case}: local assembler changed {binary.name} output: {status.stderr[:220]!r}")
        expected = doc
    return ("metered" if gas else "native unmetered") if expected is not None else "explicit refusal"


def reject_malformed(rust, work):
    original = (work / "loop-fib" / "hc.ir").read_bytes()
    src, dst = work / "changed.ir", work / "output"
    dst.write_bytes(b"previous output")

    def reject(change):
        doc = json.loads(original)
        change(doc)
        src.write_text(json.dumps(doc))
        p = compile_cmd(rust, "assemble-ir", src, "-o", dst)
        if p.returncode != 1 or dst.read_bytes() != b"previous output":
            sys.exit(f"assembler mishandled a malformed instruction or header: {p.stderr[:180]!r}")

    reject(lambda d: d.update(code_size=0))
    reject(lambda d: d.update(format="future"))
    reject(lambda d: d["functions"][0].update(entry=d["code_size"]))
    reject(lambda d: d["functions"][0].update(entry_statement=len(d["statements"])))
    reject(lambda d: d["instructions"][0].update(text="ret (fabricated)"))
    reject(lambda d: d["instructions"][0].update(pc=1))
    reject(lambda d: d["instructions"][0].update(body={"Ret": {}, "AddAp": {"Immediate": "0x1"}}))
    reject(lambda d: d["instructions"][0].update(body={"AddAp": {"Immediate": "0x001"}}))
    reject(lambda d: d["instructions"][0].update(hints=[{"AllocSegment": {"dst": {"register": "AP", "offset": 32768}}}]))
    reject(lambda d: d["instructions"][0].update(hints=[{"Unknown": {}}]))
    reject(lambda d: d["instructions"][0].update(hints=[{"DivMod": {"lhs": None}}]))


def main():
    if len(sys.argv) != 4:
        sys.exit(__doc__)
    bins = [Path(x).resolve() for x in sys.argv[1:]]
    sources = {p.parent.name: p for p in sorted(CORPUS.glob("*/program.sierra.json"))}
    sources.update({"loop-" + p.stem: p for p in sorted((ROOT / "bench/o1/workloads").glob("*.cairo"))})
    with tempfile.TemporaryDirectory(prefix="hc-ir-") as tmp, ThreadPoolExecutor(int(os.getenv("HC_CHECK_JOBS", "4"))) as pool:
        work = Path(tmp)
        # Rust calls the native Haskell front end for Cairo sources.
        os.environ["HC_HS"] = str(bins[1])
        futures = {k: pool.submit(compare, k, p, work / k, bins) for k, p in sources.items()}
        errors = []
        counts = Counter()
        for k, task in futures.items():
            try:
                counts[task.result()] += 1
            except (OSError, ValueError, subprocess.SubprocessError) as error:
                errors.append(f"{k}: {error}")
        print(f"Structured CASM vs pinned lowering and reassembly: {dict(counts)}")
        if errors:
            sys.exit("\n".join(errors))
        reject_malformed(bins[0], work)
        source = CORPUS / "felt_arith" / "program.sierra.json"
        for compiler in bins[:2]:
            dst = work / "unexpected"
            p = compile_cmd(compiler, "compile-sierra", source, "-o", dst, "--o2-ir", dst)
            if p.returncode not in (1, 2) or dst.exists():
                sys.exit("compiler allowed two outputs to share one file")


if __name__ == "__main__":
    main()
