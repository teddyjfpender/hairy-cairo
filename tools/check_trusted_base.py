"""Audit the REQ-SND-6 source inventory and physical line counts in ADR 0046.

Run python3 -I tools/check_trusted_base.py [--record FILE | --compare FILE].
A release snapshot includes the hash and size of every reviewed file. Ordinary
runs enforce file membership and source integrity without rewriting evidence.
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
POLICY = ROOT / "tools/trust-policy.json"
TRUST_DOC = ROOT / "docs/spec/02-trust-base.md"
ASSURANCE_DOC = ROOT / "docs/spec/18-independent-assurance.md"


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
            "toolchain": pins.pop(), "limit": None, "totals": groups,
            "inventory_sha256": sha256(LIST.read_bytes()).hexdigest(), "files": rows}


def check_policy():
    """tools/trust-policy.json declares, and never enables, the opt-in contracts.

    Each contract module is pinned by hash, and every declared id, contract and
    theorem is named in tools/trusted-sources.txt and in the trust-base and
    assurance docs, so a new trusted assumption cannot enter silently."""
    policy = json.loads(POLICY.read_bytes())
    if policy.get("format") != "hc-trust-policy/v1" or policy.get("enabled") != []:
        raise ValueError("trust policy must be hc-trust-policy/v1 and enable nothing")
    modules = policy.get("modules")
    if not isinstance(modules, dict) or not modules:
        raise ValueError("trust policy names no contract module")
    for path, digest in modules.items():
        if sha256((ROOT / path).read_bytes()).hexdigest() != digest:
            raise ValueError(f"trusted contract module {path} changed; review it and the policy")
    contracts = policy.get("contracts")
    ids = [c.get("id") for c in contracts]
    if not contracts or len(set(ids)) != len(ids):
        raise ValueError("trust policy declares no contract or repeats an id")
    listed = LIST.read_text(encoding="utf-8")
    docs = {path: path.read_text(encoding="utf-8") for path in (TRUST_DOC, ASSURANCE_DOC)}
    for c in contracts:
        if c.get("module") not in modules or not c.get("scopes") or not c.get("premises"):
            raise ValueError(f"trust policy entry {c.get('id')} lacks a pinned module, scopes or premises")
        short = c["contract"].rsplit(".", 2)[-2:]
        for text, where in [(listed, LIST), *[(t, p) for p, t in docs.items()]]:
            if f"`{c['id']}`" not in text and c["id"] not in text:
                raise ValueError(f"{where.name} does not name trusted contract {c['id']}")
            if ".".join(short) not in text:
                raise ValueError(f"{where.name} does not name {c['contract']}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    snapshots = parser.add_mutually_exclusive_group()
    snapshots.add_argument("--record", type=Path)
    snapshots.add_argument("--compare", type=Path)
    options = parser.parse_args()
    check_policy()
    measurement = measure()
    for key, counts in measurement["totals"].items():
        print(f"{key} {counts['files']} files, {counts['lines']} physical lines, {counts['bytes']} bytes")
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
