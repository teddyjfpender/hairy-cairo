"""Validate the complete Cairo 2.22.0 upstream fixture inventory with its pinned oracle.

--legacy ORACLE_219 also validates the legacy 2.19.6 inventory (make legacy-2.19.6, not the gate).
"""
import argparse
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import LEGACY_VERSION, REPO, UPSTREAM_VERSION  # noqa: E402


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("rust", "hs", "checker", "current", "reports"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--legacy", type=Path, help="also validate the legacy 2.19.6 inventory (not a release check)")
    args = parser.parse_args()
    profiles = [(UPSTREAM_VERSION, args.current)]
    if args.legacy:
        profiles.append((LEGACY_VERSION, args.legacy))
    for version, oracle in profiles:
        with tempfile.TemporaryDirectory(prefix="hc-fixtures-") as folder:
            out = Path(folder) / "decoded"
            target = ["--target-cairo", version]
            # run.py checks every digest, word and hint before it exports the set.
            # One pair exercises the path. CI never assumes a wall-clock speedup.
            subprocess.run([sys.executable, "-I", REPO / "bench/backend/run.py", *target,
                            "--upstream-fixtures", "--rounds", "1", "--export-dir", out], check=True)
            subprocess.run([sys.executable, "-I", REPO / "tools/check_entry_proofs.py", *target,
                            "--rust", args.rust, "--hs", args.hs, "--checker", args.checker,
                            "--oracle", oracle, "--contracts", out,
                            "--report", args.reports / f"entry-{version}.json"], check=True)


if __name__ == "__main__":
    main()
