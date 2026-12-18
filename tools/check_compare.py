"""Cross-check the source comparison policy against the native fidelity report."""

from __future__ import annotations

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_native import PROFILES, UPSTREAM_VERSION, LOOPS, MODES, ROOT, invoke  # noqa: E402


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--target-cairo", choices=sorted(PROFILES), default=UPSTREAM_VERSION)
    for key in ("oracle", "hc", "hs", "native", "work"):
        parser.add_argument(key, type=lambda path: Path(path).resolve())
    parser.add_argument("--jobs", type=int, default=int(os.getenv("HC_CHECK_JOBS", "3")))
    parser.add_argument("--full", action="store_true", help="recompile every executable case")
    args = parser.parse_args()
    env = dict(os.environ, HC_HS=str(args.hs), HC_ORACLE=str(args.oracle))
    data = json.loads(args.native.read_bytes())
    if invoke(args.oracle, "version").decode().strip() != "cairo-lang " + args.target_cairo:
        parser.error("comparison oracle and target differ")
    sources = {"corpus/" + f.parent.name: f for f in PROFILES[args.target_cairo].glob("*/program.cairo")}
    sources.update({"o1/" + name: ROOT / f"bench/o1/workloads/{name}.cairo" for name in LOOPS})
    if data.keys() != sources.keys():
        raise ValueError("missing native cases")
    selected = {}
    for mode in MODES:
        for name in sorted(sources):
            row = data[name][mode]
            if row["upstream"] != args.target_cairo:
                raise ValueError(f"{name}: native report and comparison target differ")
            if row["status"] == "both_reject" and (name, mode) == ("corpus/boxed_enum_gas", "unmetered"):
                continue
            if row["status"] != "pass" or type(row["renumbered"]) is not bool:
                raise ValueError(f"unexpected native status or comparison for {mode}/{name}")
            key = (mode, row["renumbered"], name if args.full else name.split("/")[0])
            selected.setdefault(key, (mode, name, row["renumbered"]))

    def check(case):
        mode, name, matches = case
        flags = ["--no-gas"] if mode == "unmetered" else []
        with tempfile.TemporaryDirectory(prefix="hc compare ") as directory:
            stale = Path(directory) / "previous"
            stale.write_bytes(b"keep this")
            cmd = [args.hc, "compile-cairo", sources[name], "--frontend", "compare", *flags, "--target-cairo", args.target_cairo, "-o", "-"]
            if not matches:
                cmd.extend(["--casm", stale, "--text", Path(directory) / "new"])
            result = subprocess.run(cmd, env=env, timeout=120, capture_output=True)
            if matches:
                actual = (args.work / mode / name / "native.json").read_bytes()
                if result.returncode != 0 or result.stdout != actual:
                    raise ValueError(f"{mode}/{name} did not emit native bytes: {result.stderr[:300]}")
            elif (result.returncode != 1 or b"OBL-FRONTEND" not in result.stderr or result.stdout
                  or stale.read_bytes() != b"keep this" or list(Path(directory).iterdir()) != [stale]):
                raise ValueError(f"{mode}/{name} did not withhold all outputs: {result.stderr[:300]}")
        return matches

    with ThreadPoolExecutor(args.jobs) as pool:
        counts = Counter(pool.map(check, selected.values()))
    if not counts[True]:
        raise ValueError("no matching front ends tested")
    print(f"frontend compare: {counts[True]} exact native publications, {counts[False]} differing inputs withheld")


if __name__ == "__main__":
    main()
