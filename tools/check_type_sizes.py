"""Compare the checker's type sizes with upstream's on every corpus program.

The checker restates upstream's `get_type_size_map` in `spec/HairyCairoSpec/Sierra/TypeSize.lean`;
this runs `hc-check type-sizes` and `hc-oracle type-sizes` (cairo-lang 2.19.6) on each
`conformance/corpus/*/program.sierra.json` and requires the two maps to be equal: the same types
sized, with the same sizes.

Usage: python3 -I tools/check_type_sizes.py <hc-check> <hc-oracle>
"""

from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import REPO  # noqa: E402


def sizes(tool: str, sierra: Path) -> dict[str, int]:
    out = subprocess.run([tool, "type-sizes", str(sierra)], capture_output=True, text=True, check=True)
    return json.loads(out.stdout)


def main() -> int:
    if len(sys.argv) != 3:
        print(__doc__, file=sys.stderr)
        return 2
    checker, oracle = sys.argv[1:]
    programs = sorted((REPO / "conformance" / "corpus").glob("*/program.sierra.json"))
    failures = types = 0
    for sierra in programs:
        ours, upstream = sizes(checker, sierra), sizes(oracle, sierra)
        types += len(upstream)
        if ours != upstream:
            failures += 1
            diff = sorted(k for k in ours.keys() | upstream.keys() if ours.get(k) != upstream.get(k))
            print(f"BAD {sierra.parent.name}: types {diff[:8]} differ "
                  f"(checker {[ours.get(k) for k in diff[:8]]}, upstream {[upstream.get(k) for k in diff[:8]]})")
    print(f"type sizes: {len(programs)} programs, {types} sized types, {failures} mismatching program(s)")
    return 1 if failures or not programs else 0


if __name__ == "__main__":
    sys.exit(main())
