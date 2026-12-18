"""Verify complete metered Sierra lowerings with externally specified entry costs.

The bundled checks include incorrect budgets, missing constraints and changed
inputs. For a directory exported by hc-backend-bench, also compare the exact
constrained output with the corresponding packaged program. The contract
class, ABI and choice of entry points remain outside the Lean theorem.
"""
from __future__ import annotations

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import LEGACY_VERSION, UPSTREAM_VERSION  # noqa: E402
from check_entry_costs import CORPUS, PRIME, SIERRA, read, run  # noqa: E402


def invoke(args, *cmd, reject=False):
    env = dict(os.environ, HC_HS=str(args.hs.resolve()), HC_CHECK=str(args.checker.resolve()))
    proc = subprocess.run(cmd, env=env, capture_output=True, timeout=360)
    if proc.returncode not in ((1, 2) if reject else (0,)) or b"panicked at" in proc.stderr:
        raise ValueError(f"{Path(cmd[0]).name} {cmd[1]} failed ({proc.returncode}): "
                         + proc.stderr.decode(errors="replace")[:700])


def compare(args, src, entries, stock=None, negative=False):
    with tempfile.TemporaryDirectory(prefix="hc-entry-proof-") as tmp:
        dst = Path(tmp)
        table, amounts, cert, casm, receipt = [dst / p for p in ("costs", "gas", "cert", "code", "receipt")]
        extra = ["--entry-costs", entries]
        run(args.oracle, "gas-costs", src, *extra, "-o", table)
        run(args.oracle, "cert", src, *extra, "--claims", "registry", "-o", dst / "reference")
        run(args.oracle, "gas-meta", src, *extra, "-o", dst / "meta")
        run(args.oracle, "casm", src, *extra, "-o", dst / "assembly")
        trusted = read(table)
        rows = [{"statement": int(i), "cost": v}
                for i, v in sorted(read(entries).items(), key=lambda item: int(item[0]))]
        if trusted["format"] != "hc-meta/gas-costs/v2" or trusted["entry_costs"] != rows:
            raise ValueError("wrong entry budget table")
        command = [args.rust, "compile", src, "-o", casm, "--require-complete", "--costs", table,
                   "--target-cairo", getattr(args, "target_cairo", UPSTREAM_VERSION),
                   "--gas-meta", amounts, "--cert-v1", cert, "--receipt", receipt]
        invoke(args, *command, *extra)
        if amounts.read_bytes() != (dst / "meta").read_bytes() or cert.read_bytes() != (dst / "reference").read_bytes():
            raise ValueError(f"{src}: oracle gas or certificate mismatch")
        output, reference = read(casm), read(dst / "assembly")
        if any(output[field] != reference[field] for field in ("instructions", "bytecode")):
            raise ValueError(f"{src}: oracle differs from certified output")
        if stock:
            packaged = read(stock)
            if int(packaged["prime"], 0) != PRIME or [int(x, 0) for x in packaged["bytecode"]] != [
                    int(x) % PRIME for x in output["bytecode"]]:
                raise ValueError(f"{stock}: different class bytecode")
            pcs = [(inst["pc"], len(inst["hints"])) for inst in output["instructions"] if inst["hints"]]
            if pcs != [(pc, len(hints)) for pc, hints in packaged["hints"]]:
                raise ValueError(f"{stock}: different hint locations or counts")
        verdict = read(receipt)
        if verdict["kernel"] is not True or verdict["scope"] != "complete" or verdict["mode"] != "metered":
            raise ValueError(f"{src}: missing complete metered checker receipt")
        evidence = {"sierra": src, "costs": table, "meta": amounts, "casm": casm, "certificate": cert}
        for label, file in evidence.items():
            if verdict[label + "_sha256"] != sha256(file.read_bytes()).hexdigest():
                raise ValueError(f"{src}: stale {label} in receipt")
        if negative:
            invalid(args, src, command, entries, trusted, table, casm, cert, amounts, receipt)
        return {"statements": len(read(src)["statements"]), "entry_costs": rows,
                "gas_amounts": len(read(amounts)["gas"]), "words": len(output["bytecode"]),
                "hint_pcs": sum(bool(x["hints"]) for x in output["instructions"]), "receipt": verdict}


def invalid(args, src, command, entries, original, table, casm, cert, amounts, receipt):
    # Check the solver itself, independently of the driver's map comparison.
    verify = [args.checker, "sierra-casm-complete", src, casm, cert, "--meta", amounts,
              "--costs", table, "--json"]
    run(*verify)
    snapshots = {path: path.read_bytes() for path in (casm, cert, amounts, receipt)}
    invoke(args, *command, reject=True)
    for key, value in [
        ("entry_costs", [{"statement": 0, "cost": 0}]),
        ("entry_costs", [{"statement": 0, "cost": 9999}]),
        ("entry_costs", [{"statement": 1, "cost": 10000}]),
        ("entry_costs", [{"statement": 0, "cost": 2**31}]),
        ("entry_costs", [{"statement": 0, "cost": -1}]),
        ("entry_costs", original["entry_costs"] * 2),
        ("entry_costs", []),
        ("format", "hc-meta/gas-costs/v1"),
    ]:
        table.write_text(json.dumps({**original, key: value}, sort_keys=True, separators=(",", ":")) + "\n")
        run(*verify, reject=True)
        invoke(args, *command, "--entry-costs", entries, reject=True)
    run(args.oracle, "gas-costs", src, "-o", table)
    invoke(args, *command, "--entry-costs", entries, reject=True)
    if any(file.read_bytes() != data for file, data in snapshots.items()):
        raise ValueError("failed entry verification modified published artifacts")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("oracle", "hs", "rust", "checker"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--target-cairo", choices=[UPSTREAM_VERSION, LEGACY_VERSION], default=UPSTREAM_VERSION)
    parser.add_argument("--contracts", type=Path)
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="hc-entry-cases-") as tmp:
        dest = Path(tmp)
        text, src, entries = dest / "case.sierra", dest / "case.sierra.json", dest / "costs.json"
        text.write_text(SIERRA)
        run(args.oracle, "assemble", text, "-o", src)
        entries.write_text('{"0":10000}')
        compare(args, src, entries, negative=True)
        for name in ("recursion_fib", "boxed_enum_gas", "pedersen_hash", "poseidon_hash", "loop_sum"):
            compare(args, CORPUS / name / "program.sierra.json", entries)
        print("Entry proofs matched on 6 metered cases. Rejected 8 altered tables and 2 policy mismatches.", flush=True)
    if not args.contracts:
        return
    paths = sorted(args.contracts.glob("*.sierra.json"))
    if not paths:
        raise ValueError("missing external Sierra inputs")
    def worker(source):
        name = source.name.removesuffix(".sierra.json")
        return name, compare(args, source, args.contracts / f"{name}.entries.json",
                             args.contracts / f"{name}.stock.json")
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        rows = dict(pool.map(worker, paths))
    totals = {k: sum(row[k] for row in rows.values()) for k in ("statements", "gas_amounts", "words", "hint_pcs")}
    scopes = Counter()
    for row in rows.values():
        scopes.update(row["receipt"]["proof_scopes"])
    print(f"Complete constrained Sierra lowerings {len(rows)}/{len(paths)}. Counts {totals}.")
    if args.report:
        if args.report.exists() and any(args.report.samefile(p) for p in args.contracts.glob("*.json")):
            raise ValueError("report would overwrite input")
        args.report.parent.mkdir(parents=True, exist_ok=True)
        result = {"format": "hc-entry-proofs/v1", "totals": totals, "scopes": dict(scopes),
                  "scope": "Constrained metered Sierra lowering only. Entry selection and class packaging are external.",
                  "programs": rows}
        args.report.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")


if __name__ == "__main__":
    main()
