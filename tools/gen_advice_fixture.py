"""Write conformance/advice/saved.json.gz: saved traces of a package, and each patch as measured.

Usage: PATH=... HC_ORACLE=... python3 -I tools/gen_advice_fixture.py HC

Needs Starknet Foundry 0.62.1, Scarb 2.22.0 and a network, so `make check` does not run it.
`hc advise --measure` builds each patch on a copy of the package and runs all tests of the package.
`tools/test_advise.py` compares the estimates and the text of the patches with this record.
"""

from __future__ import annotations

import gzip
import json
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import REPO  # noqa: E402
from gen_gas_fixture import clean, saved  # noqa: E402

BASE = REPO / "conformance/advice"


def main() -> None:
    hc = str(Path(sys.argv[1]).resolve())
    with tempfile.TemporaryDirectory() as scratch:
        # The compiler writes canonical paths.
        root = Path(scratch).resolve() / "shop"
        found = saved(BASE, root)
        # `hc` reads the traces and the report where Foundry and `hc gas --run` leave them.
        (root / "snfoundry_trace/gas-report.txt").write_text(
            found["report"].replace("@ROOT@", str(root)))
        run = subprocess.run([hc, "advise", str(root), "--measure", "--json", "--limit", "100",
                              "--min-saving", "100"], capture_output=True, text=True)
        if run.returncode:
            sys.exit(run.stdout + run.stderr)
        report = json.loads(run.stdout)
        rows = report["suggestions"]
        found["together"] = {key: report["together"][key] for key in ("patch", "measured")}
        found["measured"] = [{key: row[key] for key in ("kind", "function", "patch", "measured")}
                             for row in rows]
        text = json.dumps(found, separators=(",", ":"), sort_keys=True)
        text = clean(text, root)
    (BASE / "saved.json.gz").write_bytes(gzip.compress(text.encode(), 9, mtime=0))


if __name__ == "__main__":
    main()
