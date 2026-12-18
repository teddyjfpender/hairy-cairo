"""Audit the REQ-SND-6 source inventory and physical line budget in ADR 0046.

Run python3 -I tools/check_trusted_base.py [--record FILE | --compare FILE].
A release snapshot includes the hash and size of every reviewed file. Ordinary
runs enforce file membership and the target without rewriting evidence.
"""

from __future__ import annotations

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
LIST = ROOT / "tools/trusted-sources.txt"
PROOFS = Path("spec/HairyCairoSpec/Refine/Libfuncs")
PACKAGES = ("spec", "checker")
LIMIT = 50000


def inventory():
    paths = set()
    for i, row in enumerate(LIST.read_text(encoding="utf-8").splitlines(), 1):
        if row.startswith("#") or not row.strip():
            continue
        folder, *modules = row.split()
        if not modules or not re.fullmatch(r"(?:spec|checker)(?:/[A-Za-z0-9]+)*", folder):
            raise ValueError(f"{LIST.name}:{i}: invalid list row")
        for name in modules:
            path = Path(folder) / (name + ".lean")
            if not re.fullmatch(r"[A-Za-z][A-Za-z0-9]*", name) or path in paths:
                raise ValueError(f"{LIST.name}:{i}: invalid or repeated module {name}")
            paths.add(path)
    return paths


def fail(error):
    raise error


def discover():
    """A new file must be reviewed before it can enter either column."""
    for package in PACKAGES:
        root = ROOT / package
        if root.is_symlink():
            raise ValueError(f"symlinked package {root}")
        for directory, subdirs, files in os.walk(root, onerror=fail):
            if Path(directory) == root and ".lake" in subdirs:
                subdirs.remove(".lake")
            for name in subdirs + files:
                path = Path(directory) / name
                if path.is_symlink():
                    raise ValueError(f"unexpected source tree symlink {path}")
                if name.endswith(".lean"):
                    if not path.is_file():
                        raise ValueError(f"non-file Lean source {path}")
                    yield path.relative_to(ROOT)


def measure():
    listed, actual = inventory(), set(discover())
    if listed != actual:
        raise ValueError(f"review required, unlisted {sorted(map(str, actual - listed))}, "
                         f"missing {sorted(map(str, listed - actual))}")
    groups = {key: {"files": 0, "lines": 0, "bytes": 0}
              for key in (*PACKAGES, "libfunc_proofs", "included", "all")}
    rows = []
    for path in sorted(actual):
        data = (ROOT / path).read_bytes()
        if not data.decode("utf-8").strip() or b"\r" in data:
            raise ValueError(f"{path} must be nonempty UTF-8 with LF line endings")
        lines = data.count(b"\n") + int(not data.endswith(b"\n"))
        exclude = path.parent == PROOFS
        category = "libfunc_proofs" if exclude else path.parts[0]
        for key in (category, "all") if exclude else (category, "all", "included"):
            groups[key]["files"] += 1
            groups[key]["lines"] += lines
            groups[key]["bytes"] += len(data)
        rows.append({"file": path.as_posix(), "category": category, "lines": lines,
                     "bytes": len(data), "sha256": sha256(data).hexdigest()})
    pins = {(ROOT / k / "lean-toolchain").read_text().strip() for k in PACKAGES}
    if len(pins) != 1 or not all(g["files"] for g in groups.values()):
        raise ValueError("different toolchains or empty measurement group")
    return {"format": "hc-trusted-source/v1", "requirement": "REQ-SND-6", "adr": "0046",
            "toolchain": pins.pop(), "limit": LIMIT, "totals": groups,
            "inventory_sha256": sha256(LIST.read_bytes()).hexdigest(), "files": rows}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    snapshots = parser.add_mutually_exclusive_group()
    snapshots.add_argument("--record", type=Path)
    snapshots.add_argument("--compare", type=Path)
    options = parser.parse_args()
    measurement = measure()
    for key, counts in measurement["totals"].items():
        print(f"{key} {counts['files']} files, {counts['lines']} physical lines, {counts['bytes']} bytes")
    included = measurement["totals"]["included"]["lines"]
    if included > LIMIT:
        raise ValueError(f"REQ-SND-6 exceeds the {LIMIT}-line target by {included - LIMIT}")
    output = (json.dumps(measurement, sort_keys=True, indent=2) + "\n").encode("utf-8")
    if options.compare and options.compare.read_bytes() != output:
        raise ValueError("source snapshot changed; review source changes before refreshing it")
    if options.record:
        options.record.parent.mkdir(parents=True, exist_ok=True)
        options.record.write_bytes(output)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError) as error:
        sys.exit(str(error))
