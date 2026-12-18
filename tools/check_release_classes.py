"""Validate the two complete upstream fixture inventories with their pinned oracles."""
import argparse
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import LEGACY_VERSION, REPO, UPSTREAM_VERSION  # noqa: E402


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("rust", "hs", "checker", "current", "legacy", "reports"):
        parser.add_argument("--" + name, type=Path, required=True)
    args = parser.parse_args()
    for version, oracle in [(UPSTREAM_VERSION, args.current), (LEGACY_VERSION, args.legacy)]:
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
