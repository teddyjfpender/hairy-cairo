"""Verify every gas amount and registry certificate across all producers.

Usage: python3 -I tools/check_gas.py ORACLE RUST HASKELL CHECKER [--write-floor PATH | --check-driver [--report PATH]]

Both back ends must produce the oracle's exact metadata and registry claims. Lean
independently solves the wallet using local costs and builtin counts from the
verifier. The two external files are bound to the exact input Sierra JSON.
"""
from __future__ import annotations

from hashlib import sha256
import json
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from release_corpus import PROFILE  # noqa: E402
from check_sierra import CASES, CORPUS, casm, circuit_v2, run  # noqa: E402
from check_strict import check_driver  # noqa: E402
from proof_gaps import report  # noqa: E402


def check_floor(sierra: Path, data: dict, floor: dict) -> None:
    """An improvement on another statement must never mask a regression here."""
    name = sierra.parent.name
    row = floor[name]
    source = sierra.read_bytes()
    if sha256(source).hexdigest() != row["sha256"]:
        raise ValueError(f"{name}: review the registry floor for changed Sierra")
    if len(data["statements"]) != len(json.loads(source)["statements"]):
        raise ValueError(f"{name}: incomplete statement table")
    actual = {i for i, stmt in enumerate(data["statements"]) if stmt["impl"] == "uncertified"}
    lost = actual.difference(row["unproved"])
    if lost:
        raise ValueError(f"{name}: lost proofs at statements {sorted(lost)}")


def compare(oracle: Path, rust: Path, haskell: Path, checker: Path, work: Path,
            sierra: Path, reference: Path, floor: dict | None = None,
            strict_driver: bool = False) -> tuple[bool, int, int, int]:
    meta, cert, costs = [work / f"{k}.json" for k in ("meta", "cert", "costs")]
    run(oracle, "gas-meta", sierra, "-o", meta)
    run(oracle, "gas-costs", sierra, "-o", costs)
    run(oracle, "cert", sierra, "--claims", "registry", "-o", cert)
    for compiler in (rust, haskell):
        out, generated, solved = [work / f"{compiler.name}.{key}" for key in ("casm", "cert", "gas")]
        run(compiler, "compile", sierra, "-o", out, "--cert-v1", generated,
            "--claims", "registry", "--gas-meta", solved)
        if casm(out) != casm(reference):
            raise ValueError(f"{compiler.name}: registry mode changed CASM for {sierra}")
        for actual, expected in [(generated, cert), (solved, meta)]:
            if actual.read_bytes() != expected.read_bytes():
                raise ValueError(f"{compiler.name}: {expected.name} mismatch for {sierra}")

    args = [checker, "sierra-casm", sierra, reference, cert]
    accepted = run(*args, "--meta", meta, "--costs", costs)
    data = json.loads(cert.read_bytes())
    complete = data["scope"] == "complete"
    if complete != (b"(complete)" in accepted) or (complete and b"check_sound applies" not in accepted):
        raise ValueError(f"unexpected scope or missing kernel evidence for {sierra}: {accepted!r}")
    if floor is not None:
        check_floor(sierra, data, floor)
        strict = [checker, "sierra-casm-complete", sierra, reference, cert, "--costs", costs]
        if complete:
            if b"check_sound applies" not in run(*strict):
                raise ValueError(f"{sierra}: missing complete kernel verdict")
        else:
            attempt = subprocess.run(strict, capture_output=True)
            if attempt.returncode != 1 or b"OBL-COMPLETE" not in attempt.stderr:
                raise ValueError(f"{sierra}: complete-only policy failed to reject a partial proof")
    if strict_driver:
        check_driver(rust, haskell, checker, work, sierra, reference, cert, meta, costs, complete)
    rows = json.loads(meta.read_bytes())["gas"]
    if work.name == "loop_sum":
        run(*args, "--costs", costs)
        negative_tests(args, meta, costs, cert)
        check_receipt(checker, sierra, reference, cert, meta, costs)
    unproved = sum(stmt["impl"] == "uncertified" for stmt in data["statements"])
    if complete != (unproved == 0):
        raise ValueError(f"{sierra}: scope disagrees with claims")
    return complete, len(rows), len(data["statements"]), unproved


def check_receipt(checker: Path, sierra: Path, casm_file: Path, cert: Path,
                  meta: Path, costs: Path) -> None:
    """Independently check the hashes, scope restrictions and byte sensitivity."""
    command = [checker, "sierra-casm-complete", sierra, casm_file, cert]
    files = {"sierra": sierra, "casm": casm_file, "certificate": cert,
             "meta": meta, "costs": costs}
    expected = {"format": "hc-check/sierra-casm/v1", "mode": "metered",
                "kernel": True, "scope": "complete",
                "proof_scopes": {"allocation": 1, "gas_metadata": 11, "range_check": 6}}
    for name, path in files.items():
        expected[name + "_sha256"] = sha256(path.read_bytes()).hexdigest()
    wallet = ["--meta", meta, "--costs", costs]
    if json.loads(run(*command, *wallet, "--json")) != expected:
        raise ValueError("receipt disagrees with the verified loop_sum inputs")
    spaced = cert.with_name("whitespace.json")
    spaced.write_bytes(cert.read_bytes() + b"\n")
    expected["certificate_sha256"] = sha256(spaced.read_bytes()).hexdigest()
    if json.loads(run(*command[:-1], spaced, *wallet, "--json")) != expected:
        raise ValueError("receipt confused two encodings of the same certificate")
    for test in [command + wallet[:2], command + wallet[2:],
                 [checker, "sierra-casm", *command[2:], *wallet]]:
        result = subprocess.run([*test, "--json"], capture_output=True)
        if result.returncode != 1 or result.stdout:
            raise ValueError(f"incomplete request produced a receipt for {test}")


def negative_tests(args: list[Path | str], meta: Path, costs: Path, cert: Path) -> None:
    """Reject disagreement, ambiguous rows and a certificate selecting its cost authority."""
    def reject(*command, reason):
        p = subprocess.run(command, capture_output=True)
        if p.returncode != 1 or reason.encode() not in p.stderr:
            raise ValueError(f"expected rejection {reason}, got {p.returncode} {p.stderr!r}")

    bad = meta.with_name("forged.json")
    amounts = json.loads(meta.read_bytes())
    amounts["gas"][0]["amount"] += 1
    bad.write_text(json.dumps(amounts))
    reject(*args, "--meta", bad, "--costs", costs, reason="OBL-META-SOLVE")
    amounts["gas"].append(amounts["gas"][0])
    bad.write_text(json.dumps(amounts))
    reject(*args, "--meta", bad, reason="OBL-META-BIND")
    table = json.loads(costs.read_bytes())
    table["ap_changes"][0]["ap_change"] += 1
    bad.write_text(json.dumps(table))
    reject(*args, "--costs", bad, reason="OBL-META-SOLVE")
    table = json.loads(costs.read_bytes())
    table["sierra_sha256"] = "0" * 64
    bad.write_text(json.dumps(table))
    reject(*args, "--costs", bad, reason="OBL-META-SOLVE")
    table = json.loads(costs.read_bytes())
    table["libfuncs"].append(table["libfuncs"][0])
    bad.write_text(json.dumps(table))
    reject(*args, "--costs", bad, reason="OBL-META-SOLVE")
    for key in ("costs", "meta"):
        c = json.loads(cert.read_bytes())
        c["inputs"][key] = str(costs if key == "costs" else meta)
        bad.write_text(json.dumps(c))
        reject(*args[:-1], bad, "--costs", costs, reason=f"inputs.{key}")


def main() -> None:
    options = sys.argv[5:]
    strict_driver = options[:1] == ["--check-driver"]
    write_floor = len(options) == 2 and options[0] == "--write-floor"
    write_report = len(options) == 3 and options[:2] == ["--check-driver", "--report"]
    if len(sys.argv) < 5 or (options not in ([], ["--check-driver"]) and not write_floor and not write_report):
        sys.exit(__doc__)
    oracle, rust, haskell, checker = map(Path, sys.argv[1:5])
    with tempfile.TemporaryDirectory(prefix="hc-wallet-") as tmp:
        work = Path(tmp)
        floor = json.loads((PROFILE / "registry-floor.json").read_bytes())

        def test(source: Path):
            target = work / source.parent.name
            target.mkdir()
            return compare(oracle, rust, haskell, checker, target, source,
                           source.with_name("program.casm.json"), floor, strict_driver)

        cases = sorted(CORPUS.glob("*/program.sierra.json"))
        if set(floor) != {s.parent.name for s in cases}:
            raise ValueError("registry floor must cover exactly the pinned corpus")
        with ThreadPoolExecutor(max_workers=int(os.getenv("HC_CHECK_JOBS", "4"))) as pool:
            results = list(pool.map(test, cases))
        complete, rows, statements, unproved = map(sum, zip(*results))
        print(f"wallet: {rows} amounts on {len(cases)} Cairo cases match all producers and the Lean solver")
        print(f"registry: {complete}/{len(cases)} complete, {unproved}/{statements} statements unproved")
        if strict_driver:
            print(f"strict driver: {complete} matching outputs, {len(cases)-complete} partial lowerings withheld")
        sources = {p.stem: p.read_text() for p in CASES.glob("*.sierra")}
        sources["circuit_v2"] = circuit_v2()
        sources["circuit_v2_failure"] = sources["circuit_v2"].replace(", 7919>", ", 16>")
        for name, text in sources.items():
            target = work / ("direct-" + name)
            target.mkdir()
            source = target / "program.sierra"
            source.write_text(text)
            sierra, reference = target / "program.sierra.json", target / "program.casm.json"
            run(oracle, "assemble", source, "-o", sierra)
            run(oracle, "casm", sierra, "-o", reference)
            compare(oracle, rust, haskell, checker, target, sierra, reference, strict_driver=strict_driver)
        print(f"wallet: {len(sources)} direct Sierra controls passed, 7 malformed verifier inputs rejected")

        # Only publish a stricter floor after all producers, the independent
        # checker and the existing per-statement gates agree. The destination
        # must be new so the caller can review the proposed update first.
        if write_report:
            data = report(CORPUS.parent, work)
            if (data["complete"], data["statements"], data["unproved"]) != (complete, statements, unproved):
                raise ValueError("proof gap report disagrees with the checker")
            # Strict publications already passed the independent digest and
            # scope checks above. Preserve their external assumptions too.
            data["receipts"] = {
                name: json.loads((work / name / "strict.json").read_bytes())
                for name, program in data["programs"].items() if not program["unproved"]
            }
            target = Path(options[-1])
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_text(json.dumps(data, indent=2) + "\n")
        if write_floor:
            lines = []
            for name, row in sorted(floor.items()):
                cert = json.loads((work / name / "cert.json").read_bytes())
                missing = [i for i, stmt in enumerate(cert["statements"]) if stmt["impl"] == "uncertified"]
                lines.append(f"  {json.dumps(name)}: {json.dumps(dict(row, unproved=missing))}")
            with Path(sys.argv[6]).open("x") as output:
                output.write("{\n" + ",\n".join(lines) + "\n}\n")


if __name__ == "__main__":
    main()
