"""Check the conditional Sierra getter and finite CASM witnesses on the pinned counter.

Keep this check separate from both all-functions outcomes and the external VM claims.
"""
import argparse
import os
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import REPO, UPSTREAM_VERSION, sha256_file  # noqa: E402
from check_class_binding import decode, fixture_root, require, same  # noqa: E402
from contract_coverage import PAIRS, pair  # noqa: E402
from metered_instance import audit  # noqa: E402

COUNTER = "new_syntax_test_contract__counter_contract"
SELECTOR = "0x3370263ab53343580e77063a719a5865004caff7f367ec136a6cdd34b6786ca"
NAMES = ("mem_lifts", "Paid.of_handler", "Paid.syscall", "Paid.balance", "getter", "verify",
         "Verified.sierra", "Verified.realizable", "Verified.placed", "Verified.public_iff", "Verified.run")
PASS = "paid getter: six 28-step stock executions and negative controls passed"


def check(report, out, pin):
    """Bind the proof inputs to fresh lowering on the original release fixture."""
    require(report["result"] == "certified" and report["claims"] == ["sierra-to-casm"]
            and report["production"] is False and report["source_covered"] is False, "unexpected scope")
    [unit] = report["units"]
    items = {c["id"]: c for c in unit["checks"]}
    require(items["compiled-class"]["status"] == items["sierra-casm-complete"]["status"] == "accepted"
            and items["sierra-casm-typed"]["status"] == items["sierra-casm-outcomes"]["status"] == "refused",
            "unexpected compiler gate")
    require(items["compiled-class"]["receipt"]["file_sha256"] == pin["compiled_sha256"],
            "wrong compiled class")
    [entry] = [row for row in unit["entry_points"] if row["kind"] == "external" and row["selector"] == SELECTOR]
    require(entry["name"] == "get_counter" and entry["function_id"] == entry["statement"] == entry["offset"] == 0,
            "wrong getter")
    expected = decode((REPO / "conformance/contract-checks.json").read_bytes())["checks"][COUNTER]["sha256"]
    same(unit["sha256"], expected, "counter lowering changed")
    same({name: sha256_file(out / name) for name in expected}, expected, "counter artifacts changed")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("oracle", "hc", "hs", "checker"):
        parser.add_argument(name, type=lambda p: Path(p).resolve(strict=True))
    args = parser.parse_args()
    pin = decode(PAIRS.read_bytes())[UPSTREAM_VERSION][COUNTER]
    cls, casm = pair(fixture_root(UPSTREAM_VERSION), COUNTER, pin)
    env = {k: v for k, v in os.environ.items() if not k.startswith("HC_") or k == "HC_CORELIB"}
    env.update(HC_ORACLE=str(args.oracle), HC_HS=str(args.hs), HC_CHECK=str(args.checker))
    with tempfile.TemporaryDirectory(prefix="hc-paid-getter-") as folder:
        out = Path(folder) / "counter"
        report = subprocess.check_output([args.hc, "certify", cls, "--casm", casm,
                                          "--require", "sierra-to-casm", "--json", "-o", out], env=env)
        check(decode(report), out, pin)
        logs = subprocess.check_output(["lake", "env", "lean", "-j1", "-DwarningAsError=true", "--run",
                                        "../tools/MeteredGetterControls.lean", out],
                                       text=True, cwd=REPO / "checker")
        lines = logs.splitlines()
        require(lines and lines[-1] == PASS, "missing control results")
        audit("\n".join(lines[:-1]), ["HairyCairoChecker.V1.MeteredRead." + n for n in NAMES] + ["conflicting"])
        print(PASS)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, OSError, subprocess.SubprocessError) as exc:
        sys.exit(f"[PAID-GETTER] {exc}")
