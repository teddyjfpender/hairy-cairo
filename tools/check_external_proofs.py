"""Check complete metered proofs for ordinary *.sierra.json programs.

The pinned oracle supplies a local gas cost table. Compare both backends'
CASM, registry claims and gas metadata with freshly generated oracle files,
then run the complete checker on each distinct encoding of CASM. Entry cost
maps and stock contract classes are outside this check. No contract data
is copied into the repository.
"""

from __future__ import annotations

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_sierra import casm  # noqa: E402

LIMITS = (
    "Ordinary metered Sierra only. Fixed entry costs and deployed CASM are unchecked.",
    "Partial correctness for returning runs under the memory, code placement and "
    "range-check conditions in the checker guide. Ill-typed Sierra remains a possible outcome.",
    "Gas uses the verifier's local cost table. External effects require the listed contracts.",
)


def run(*command: str | Path) -> bytes:
    result = subprocess.run(command, capture_output=True, timeout=300)
    if result.returncode:
        error = result.stderr.decode(errors="replace").strip()
        raise ValueError(f"{Path(command[0]).name} {command[1]} exited {result.returncode}: {error[:800]}")
    return result.stdout


def digest(path: Path) -> str:
    return sha256(path.read_bytes()).hexdigest()


def ordinary_costs(src: Path, costs: Path) -> None:
    """Refuse a v2 cost table even if it carries an empty list of entry constraints."""
    table = json.loads(costs.read_bytes())
    if (not isinstance(table, dict) or table.get("format") != "hc-meta/gas-costs/v1"
            or "entry_costs" in table or table.get("sierra_sha256") != digest(src)):
        raise ValueError("expected ordinary v1 local costs for the exact Sierra input")


def verify_receipt(checker: Path, src: Path, asm: Path, cert: Path, meta: Path, costs: Path) -> dict:
    files = {"sierra": src, "casm": asm, "certificate": cert, "meta": meta, "costs": costs}
    expected = {key + "_sha256": digest(path) for key, path in files.items()}
    receipt = json.loads(run(checker, "sierra-casm-complete", src, asm, cert,
                             "--meta", meta, "--costs", costs, "--json"))
    if (not isinstance(receipt, dict) or receipt.get("kernel") is not True
            or receipt.get("format") != "hc-check/sierra-casm/v1"
            or receipt.get("mode") != "metered" or receipt.get("scope") != "complete"
            or any(receipt.get(key) != value for key, value in expected.items())):
        raise ValueError("the checker did not bind a complete metered verdict to all five inputs")
    scopes = receipt.get("proof_scopes")
    if (not isinstance(scopes, dict)
            or any(not key or type(n) is not int or n <= 0 for key, n in scopes.items())):
        raise ValueError("invalid or missing proof scopes")
    return receipt


def check_program(args: argparse.Namespace, path: Path) -> dict:
    with tempfile.TemporaryDirectory(prefix="hc-external-") as tmp:
        work = Path(tmp)
        src = work / "program.sierra.json"
        src.write_bytes(path.read_bytes())
        n = len(json.loads(src.read_bytes())["statements"])
        if n == 0:
            raise ValueError("empty input")
        reference, meta, cert, costs = (work / f"{k}.json" for k in ("casm", "meta", "cert", "costs"))
        run(args.oracle, "casm", src, "-o", reference)
        run(args.oracle, "gas-meta", src, "-o", meta)
        run(args.oracle, "cert", src, "--claims", "registry", "-o", cert)
        run(args.oracle, "gas-costs", src, "-o", costs)
        ordinary_costs(src, costs)
        data = json.loads(cert.read_bytes())
        unresolved = [i for i, stmt in enumerate(data["statements"]) if stmt["impl"] == "uncertified"]
        if len(data["statements"]) != n or data["scope"] != "complete" or unresolved:
            raise ValueError(f"incomplete certificate with {len(unresolved)} unclaimed sites {unresolved[:20]}")

        # The producer label can differ. Check all other fields including
        # instruction text and hint contents, and bind each encoding separately.
        assembly = casm(reference)
        artifacts = {"oracle": reference}
        for name, compiler in (("rust", args.rust), ("haskell", args.hs)):
            out, proof, gas = (work / f"{name}.{key}.json" for key in ("casm", "cert", "meta"))
            run(compiler, "compile", src, "-o", out, "--claims", "registry",
                "--cert-v1", proof, "--gas-meta", gas)
            if casm(out) != assembly:
                raise ValueError(f"{name} CASM differs from the pinned compiler")
            if proof.read_bytes() != cert.read_bytes() or gas.read_bytes() != meta.read_bytes():
                raise ValueError(f"{name} registry certificate or gas metadata differs from the oracle")
            artifacts[name] = out

        receipts = {}
        scopes = None
        for name, out in artifacts.items():
            key = digest(out)
            if key not in receipts:
                receipts[key] = verify_receipt(args.checker, src, out, cert, meta, costs)
            if scopes is None:
                scopes = receipts[key]["proof_scopes"]
            elif receipts[key]["proof_scopes"] != scopes:
                raise ValueError(f"{name} proof scopes differ from the pinned compiler")
        if digest(path) != digest(src):
            raise ValueError("Sierra input changed during verification")
        return {
            "name": path.name, "statements": n, "gas_amounts": len(json.loads(meta.read_bytes())["gas"]),
            "proof_scopes": scopes,
            "casm_sha256": {name: digest(out) for name, out in artifacts.items()},
            "receipts": list(receipts.values()),
        }


def checked(args: argparse.Namespace, path: Path) -> dict:
    try:
        result = check_program(args, path)
    except (KeyError, OSError, TypeError, ValueError, subprocess.TimeoutExpired) as ex:
        raise ValueError(f"{path.name}: {ex}") from ex
    print(f"{path.name}: complete, {result['statements']} statements, "
          f"{len(result['receipts'])} receipts, scopes {result['proof_scopes']}", flush=True)
    return result


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("contracts", "oracle", "rust", "hs", "checker"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--jobs", type=int, default=1, help="programs to check concurrently")
    parser.add_argument("--report", type=Path, help="write a JSON report after all programs pass")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    sources = sorted(args.contracts.glob("*.sierra.json"))
    if not sources:
        parser.error(f"no *.sierra.json programs under {args.contracts}")
    if args.report:
        inputs = [*sources, *args.contracts.glob("*.entries.json"), *args.contracts.glob("*.stock.json"),
                  args.oracle, args.rust, args.hs, args.checker]
        if args.report.exists() and any(args.report.samefile(p) for p in inputs if p.exists()):
            parser.error("--report must be separate from the input files and tools")
    print(*LIMITS, sep="\n", flush=True)
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        results = list(pool.map(lambda p: checked(args, p), sources))
    scopes = Counter()
    for result in results:
        scopes.update(result["proof_scopes"])
    report = {
        "format": "hc-external-proofs/v1", "mode": "ordinary_metered_sierra",
        "entry_costs_checked": False, "deployed_class_checked": False,
        "limitations": LIMITS, "programs": results, "proof_scopes": scopes,
        "statements": sum(row["statements"] for row in results),
        "gas_amounts": sum(row["gas_amounts"] for row in results),
    }
    if args.report:
        args.report.parent.mkdir(parents=True, exist_ok=True)
        args.report.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(f"Complete ordinary Sierra proofs on {len(results)} programs, "
          f"{report['statements']} statements, {report['gas_amounts']} gas amounts.")
    print("Scopes counted once per program", dict(scopes))
    print(LIMITS[0])


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError) as error:
        sys.exit(f"[EXTERNAL-PROOF] {error}")
