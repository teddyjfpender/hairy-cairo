"""Run hc-check on checker/test/accept (must exit 0) and checker/test/reject (must exit 1).

Upstream's gas metadata is the verifier's input, never the certificate's (review 3 finding 2):
checker/test/meta.json maps a case to the metadata file passed as `hc-check --meta`.
checker/test/reasons.json gives text that each refusal must contain, so a case never passes
because an unrelated check refused it first.

Usage: python3 -I tools/run_checker_tests.py <path to hc-check>
"""

from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import REPO  # noqa: E402


def main() -> int:
    if len(sys.argv) != 2:
        print(__doc__, file=sys.stderr)
        return 2
    checker = sys.argv[1]
    failures = 0
    test_dir = REPO / "checker" / "test"
    metas = json.loads((test_dir / "meta.json").read_text())
    reasons = json.loads((test_dir / "reasons.json").read_text())
    if reasons.keys() != {case.name for case in (test_dir / "reject").glob("*.json")}:
        print("checker/test/reasons.json must name exactly the cases in checker/test/reject", file=sys.stderr)
        failures += 1
    for expected, directory in ((0, "accept"), (1, "reject")):
        cases = sorted((REPO / "checker" / "test" / directory).glob("*.json"))
        if not cases:
            print(f"no cases in checker/test/{directory}", file=sys.stderr)
            failures += 1
        for case in cases:
            meta = ["--meta", str(test_dir / metas[case.name])] if case.name in metas else []
            run = subprocess.run([checker, *meta, str(case)], capture_output=True, text=True, check=False)
            code = run.returncode
            ok = code == expected and (not expected or reasons.get(case.name, "\0") in run.stdout + run.stderr)
            failures += not ok
            print(f"{'ok ' if ok else 'BAD'} {directory}/{case.name}: exit {code}, expected {expected}")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
