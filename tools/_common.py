"""Shared helpers for hairy-cairo tools. Standard library only; run every tool with `python3 -I`."""

from __future__ import annotations

import glob
import hashlib
import os
import sys
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
UPSTREAM_VERSION = "2.19.6"


def upstream_crate(name: str) -> Path:
    """Path of a pinned upstream crate in the local cargo registry (read only)."""
    cargo_home = Path(os.environ.get("CARGO_HOME", Path.home() / ".cargo"))
    pattern = str(cargo_home / "registry" / "src" / "*" / f"{name}-{UPSTREAM_VERSION}")
    hits = sorted(glob.glob(pattern))
    if not hits:
        sys.exit(f"error: {name}-{UPSTREAM_VERSION} not found in the cargo registry; run `make setup`")
    return Path(hits[0])


def sha256_file(path: Path) -> str:
    """Lowercase hex SHA-256 of a file."""
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        for chunk in iter(lambda: handle.read(1 << 16), b""):
            digest.update(chunk)
    return digest.hexdigest()
