"""Compare direct Sierra cases with the pinned compiler and require all libfuncs to occur.

Run with python3 -I tools/check_sierra.py ORACLE RUST HASKELL CHECKER. This supplements
the differential over the Cairo corpus. Count generic IDs at invocation sites, including
conditional paths, independently of which statements have a Lean proof.
"""

from __future__ import annotations

import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from release_corpus import COMMITTED, CORPUS  # noqa: E402
from check_downcasts import check as check_downcasts  # noqa: E402

ROOT = Path(__file__).resolve().parents[1]
CASES = ROOT / "conformance/sierra"
# Sierra that the compiler accepts and Cairo 2.22.0 no longer emits.
RETAINED = CASES / "retained"
DESCRIPTIONS = ROOT / "conformance/descriptions"
LIBRARIES = {"limbs", "ranges"}  # typed entry points, no zero-argument main
INITIAL_GAS = 1 << 40
RESULTS = {
    "coupons": ("success", [14]),
    "coupon_gas": ("success", [INITIAL_GAS, INITIAL_GAS - 200, INITIAL_GAS - 100, 14]),
    "estimation": ("success", [9]),
    "estimate_signature": ("success", [17]),
    "circuit_v2": ("success", [7819]),
    "circuit_inverse": ("success", [7819]),
    "snapshots_bytes31": ("success", [448378203254]),
    "circuit_v2_failure": ("panic", [30828113188794245257250221355944970489240709081949230]),
}


def invoked(program: dict) -> set[str]:
    """Resolve concrete libfunc IDs, ignoring debug names and unused declarations."""
    names = {d["id"]["id"]: d["long_id"]["generic_id"] for d in program["libfunc_declarations"]}
    return {names[s["Invocation"]["libfunc_id"]["id"]] for s in program["statements"] if "Invocation" in s}


def circuit_v2() -> str:
    """Feed the v2 verifier real output and failure guarantees from the pinned circuit.

    Keep the exact two four-limb destructors as the substitution boundary. Everything else
    (branches, range-check inputs, live results and panic path) comes from this Cairo case.
    """
    text = (RETAINED / "circuit_inverse/program.sierra").read_text()
    decl = "libfunc u96_limbs_less_than_guarantee_verify<4> ="
    text = text.replace(decl, "libfunc verify_v2 = u96_limbs_less_than_guarantee_verify_v2<4>;\n" + decl)
    ladder = (
        r"^u96_limbs_less_than_guarantee_verify<4>\((\[\d+\])\)"
        r"(?:(?!^return\().)*?"
        r"^u96_guarantee_verify\((\[\d+\]), \[\d+\]\) -> \((\[\d+\])\);"
    )
    text, count = re.subn(ladder, r"verify_v2(\2, \1) -> (\3);", text, flags=re.M | re.S)
    if count != 2 or text.count(", 7919>") != 5:
        raise ValueError("circuit_inverse changed, review the v2 fixture")
    return text


def run(*args: str | Path) -> bytes:
    return subprocess.run(args, check=True, stdout=subprocess.PIPE).stdout


def casm(path: Path) -> dict:
    data = json.loads(path.read_bytes())
    del data["producer"]
    return data


def compare(source: Path, oracle: Path, compilers: list[Path], checker: Path) -> set[str]:
    name = source.stem
    sierra = source.with_suffix(".sierra.json")
    reference = source.with_suffix(".casm.json")
    cert = source.with_suffix(".cert.json")
    run(oracle, "assemble", source, "-o", sierra)
    run(oracle, "casm", sierra, "-o", reference)
    # The search trees of enum_match_v2 need the registry's claims.
    registry = ["--claims", "registry"] if name == "ranges" else []
    run(oracle, "cert", sierra, "-o", cert, *registry)
    if name not in LIBRARIES:
        report = json.loads(run(oracle, "run", sierra))
        actual = (report["status"], [int(x) for x in report["values"]])
        if actual != RESULTS[name]:
            raise ValueError(f"{name}: expected {RESULTS[name]}, got {actual}")
    for compiler in compilers:
        for path in (source, sierra):
            out = path.with_name(f"{path.name}.{compiler.name}.casm.json")
            claims = path.with_name(f"{path.name}.{compiler.name}.cert.json")
            run(compiler, "compile-sierra", path, "-o", out, "--cert-v1", claims, *registry, *(["--target-cairo", "2.22.0"] if registry else []))
            if casm(out) != casm(reference):
                raise ValueError(f"{compiler.name}: CASM mismatch on {path.name}")
            if claims.read_bytes() != cert.read_bytes():
                raise ValueError(f"{compiler.name}: certificate mismatch on {path.name}")
            run(checker, "sierra-casm", sierra, out, claims)
    return invoked(json.loads(sierra.read_bytes()))


def reject_malformed(work: Path, compilers: list[Path]) -> None:
    """Bad counts, missing coupon, mismatched function and invalid limb widths must fail cleanly."""
    edits = [
        ("estimation", "empty, 0, 0, 0", "empty, 0, 0, -1"),
        ("estimation", "empty, 0, 0, 0", "empty, 0, 0, 0, 0"),
        ("estimation", "empty, 0, 0, 0", "empty, 0, 999999999999999999999, 0"),
        ("estimate_signature", "1, felt252, 1, felt252", "1, felt252, 2, felt252"),
        ("estimate_signature", "1, felt252, 1, felt252", "1, 3, 1, felt252"),
        ("coupons", "coupon_buy<Ticket>", "coupon_buy<felt252>"),
        ("coupons", "call_with(arg, ticket)", "call_with(arg)"),
        ("coupons", "coupon_call<user@demo::twice>", "coupon_call<user@demo::main>"),
        ("limbs", "verify_v2<4>", "verify_v2<5>"),
        ("limbs", "verify_v2<1>", "verify_v2<0>"),
    ]
    texts = [p.read_text() for p in sorted((DESCRIPTIONS / "refused").glob("*.sierra"))]
    for i, (case, old, new) in enumerate(edits):
        source = (CASES / f"{case}.sierra").read_text()
        if source.count(old) != 1:
            raise ValueError(f"stale negative case {i}")
        texts.append(source.replace(old, new))
    for i, text in enumerate(texts):
        broken = work / f"invalid-{i}.sierra"
        broken.write_text(text)
        for compiler in compilers:
            out = work / f"invalid-{i}-{compiler.name}.json"
            attempt = subprocess.run([compiler, "compile-sierra", broken, "-o", out], capture_output=True)
            if attempt.returncode not in (1, 3) or out.exists() or not attempt.stderr:
                raise ValueError(f"{compiler.name}: malformed case {i} exited {attempt.returncode} {attempt.stderr!r}")
    print(f"direct Sierra: {len(texts)} malformed inputs refused by both compilers")


def main() -> None:
    if len(sys.argv) != 5:
        sys.exit(__doc__)
    oracle, rust, haskell, checker = map(Path, sys.argv[1:])
    expected = set(json.loads(run(oracle, "libfuncs")))
    cairo: set[str] = set()
    cases = sorted(CORPUS.glob("*/program.sierra.json"))
    floor = json.loads((COMMITTED.parent / "expected-support.json").read_text())
    for compiler in ("haskell", "rust"):
        if set(floor[compiler]) != {p.parent.name for p in cases}:
            raise ValueError(f"{compiler}: coverage floor must include every Cairo case")
    for program in cases:
        cairo.update(invoked(json.loads(program.read_bytes())))
    direct: set[str] = set()
    with tempfile.TemporaryDirectory(prefix="hc-sierra-") as directory:
        work = Path(directory)
        sources = {s.stem: s.read_text() for s in [*CASES.glob("*.sierra"), DESCRIPTIONS / "ranges.sierra"]}
        # New Cairo stops emitting the original enum and limb verification IDs.
        # Replay these real Sierra programs on the current oracle and both backends.
        for case in ("circuit_inverse", "snapshots_bytes31"):
            sources[case] = (RETAINED / case / "program.sierra").read_text()
        sources["circuit_v2"] = circuit_v2()
        sources["circuit_v2_failure"] = sources["circuit_v2"].replace(", 7919>", ", 16>")
        if set(sources) != set(RESULTS) | LIBRARIES:
            raise ValueError("missing or extra direct Sierra fixtures")
        for name, text in sorted(sources.items()):
            source = work / f"{name}.sierra"
            source.write_text(text)
            direct.update(compare(source, oracle, [rust, haskell], checker))
        reject_malformed(work, [rust, haskell])
        check_downcasts(work / "downcasts", oracle, [rust, haskell], casm)
    observed = cairo | direct
    if observed != expected:
        raise ValueError(f"missing {sorted(expected - observed)}, extra {sorted(observed - expected)}")
    print(f"generic libfuncs invoked: {len(cairo)} from {len(cases)} Cairo programs, "
          f"{len(direct - cairo)} more from {len(sources)} direct Sierra programs, "
          f"{len(observed)}/{len(expected)} matched (compilation coverage)")


if __name__ == "__main__":
    main()
