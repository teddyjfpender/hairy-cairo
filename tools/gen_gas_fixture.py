"""Write conformance/gas/saved.json.gz: what Starknet Foundry saves for two versions of a package.

Usage: PATH=... python3 -I tools/gen_gas_fixture.py

Needs Starknet Foundry 0.62.1, Scarb 2.20.0 and a network, so `make check` does not run it.
`tools/test_gas.py` reads the result. Paths of the package are written as @ROOT@.
"""

from __future__ import annotations

import gzip
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

BASE = Path(__file__).resolve().parent.parent / "conformance/gas"
PLACES = "github.com/software-mansion/cairo-coverage"


def clean(text: str, root: Path) -> str:
    """Leave out the directories of this machine. The core library is known by registry/std."""
    text = text.replace(str(root), "@ROOT@")
    return re.sub(r'"/[^"@]*?/registry/std/', '"/registry/std/', text)


def saved(package: Path, root: Path) -> dict:
    """Run the tests of a copy of the package at `root`, and take what Foundry saved."""
    shutil.copytree(package, root, ignore=shutil.ignore_patterns("saved.json.gz"))
    if not (root / "tests").is_dir():
        shutil.copytree(BASE / "old/tests", root / "tests")
    run = subprocess.run(["snforge", "test", "--save-trace-data", "--gas-report"], cwd=root,
                         capture_output=True, text=True)
    if run.returncode:
        sys.exit(run.stdout + run.stderr)
    traces, classes = {}, {}
    for path in sorted((root / "snfoundry_trace").glob("*.json")):
        text = clean(path.read_text(), root)
        traces[path.name] = json.loads(text)
    for path in sorted((root / "target/dev").glob("*integrationtest*.contract_class.json")):
        found = json.loads(clean(path.read_text(), root))
        notes = found["sierra_program_debug_info"]["annotations"]
        classes[str(path.relative_to(root))] = {
            "sierra_program": found["sierra_program"],
            "contract_class_version": found["contract_class_version"],
            "entry_points_by_type": found["entry_points_by_type"],
            "sierra_program_debug_info": {
                "type_names": [], "libfunc_names": [], "user_func_names": [],
                "annotations": {PLACES: {
                    "statements_code_locations": notes[PLACES]["statements_code_locations"]}}},
        }
    return {"report": clean(run.stdout, root), "traces": traces, "classes": classes}


def main() -> None:
    with tempfile.TemporaryDirectory() as scratch:
        # The compiler writes canonical paths.
        found = {name: saved(BASE / name, Path(scratch).resolve() / name)
                 for name in ("old", "new")}
    text = json.dumps(found, separators=(",", ":"), sort_keys=True).encode()
    (BASE / "saved.json.gz").write_bytes(gzip.compress(text, 9, mtime=0))


if __name__ == "__main__":
    main()
