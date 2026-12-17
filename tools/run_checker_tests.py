"""Run hc-check on checker/test/accept (must exit 0) and checker/test/reject (must exit 1).

Usage: python3 -I tools/run_checker_tests.py <path to hc-check>
"""

from __future__ import annotations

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
    for expected, directory in ((0, "accept"), (1, "reject")):
        cases = sorted((REPO / "checker" / "test" / directory).glob("*.json"))
        if not cases:
            print(f"no cases in checker/test/{directory}", file=sys.stderr)
            failures += 1
        for case in cases:
            code = subprocess.run([checker, str(case)], capture_output=True, check=False).returncode
            ok = code == expected
            failures += not ok
            print(f"{'ok ' if ok else 'BAD'} {directory}/{case.name}: exit {code}, expected {expected}")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
