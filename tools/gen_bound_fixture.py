"""Write conformance/bound/saved.json.gz: two contract classes, and what Starknet Foundry reports.

Usage: PATH=... python3 -I tools/gen_bound_fixture.py

Needs Starknet Foundry 0.62.1, Scarb 2.22.0 and a network, so `make check` does not run it.
`tools/test_bound.py` reads the result. Paths of the package are written as @ROOT@.
"""

from __future__ import annotations

import gzip
import json
from pathlib import Path
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import REPO  # noqa: E402
from gen_gas_fixture import saved  # noqa: E402

BASE = REPO / "conformance/bound"


def main() -> None:
    with tempfile.TemporaryDirectory() as scratch:
        # The compiler writes canonical paths.
        root = Path(scratch).resolve() / "limits"
        found = saved(BASE, root)
        # The report has the gas of each call. The traces are large, and nothing reads them here.
        del found["traces"]
        for name, value in found["classes"].items():
            whole = json.loads((root / name).read_text())
            value["abi"] = whole["abi"]
            # Loops in the core library have no place in the source, only a name.
            names = whole["sierra_program_debug_info"]["user_func_names"]
            value["sierra_program_debug_info"]["user_func_names"] = names
    text = json.dumps(found, separators=(",", ":"), sort_keys=True).encode()
    (BASE / "saved.json.gz").write_bytes(gzip.compress(text, 9, mtime=0))


if __name__ == "__main__":
    main()
