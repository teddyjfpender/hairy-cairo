"""Shared helpers for hairy-cairo tools. Standard library only; run every tool with `python3 -I`."""

from __future__ import annotations

import glob
import hashlib
import json
import os
import sys
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
UPSTREAM_VERSION = "2.22.0"
# A release that is not supported. Refusal controls label inputs with it.
OTHER_VERSION = "2.21.0"
# The exit codes of the commands for users (docs/reference/conventions.md).
FINE, FINDING, ERROR, UNKNOWN = 0, 1, 2, 3

def manifest(report: dict) -> dict:
    """The manifest of a bundle in the report of `hc optimize` or `hc verify`, without what the report adds."""
    return {key: value for key, value in report.items() if key not in ("result", "next", "exit_code", "class")}


def envelope(printed: str, command: str, code: int, file: Path | None = None) -> dict:
    """The JSON report of a command, after a check of what all commands have in common."""
    report = json.loads(printed)
    if report["format"] != f"hc-{command}/v1" or not isinstance(report["result"], str):
        raise ValueError(f"hc {command}: format {report['format']}, result {report.get('result')}")
    # Success can have a next step, and everything else needs one.
    if "next" not in report or not (code == 0 or report["next"]):
        raise ValueError(f"hc {command}: no next step for exit code {code}")
    if report["exit_code"] != code:
        raise ValueError(f"hc {command}: the report says exit code {report['exit_code']}, and it was {code}")
    if file is not None and json.loads(file.read_text()) != report:
        raise ValueError(f"hc {command}: --report wrote something else than --json printed")
    return report


def upstream_crate(name: str, version: str = UPSTREAM_VERSION) -> Path:
    """Path of a pinned upstream crate in the local cargo registry (read only)."""
    cargo_home = Path(os.environ.get("CARGO_HOME", Path.home() / ".cargo"))
    pattern = str(cargo_home / "registry" / "src" / "*" / f"{name}-{version}")
    hits = sorted(glob.glob(pattern))
    if not hits:
        sys.exit(f"error: {name}-{version} not found in the cargo registry; run `make setup`")
    return Path(hits[0])


def sha256_file(path: Path) -> str:
    """Lowercase hex SHA-256 of a file."""
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        for chunk in iter(lambda: handle.read(1 << 16), b""):
            digest.update(chunk)
    return digest.hexdigest()
