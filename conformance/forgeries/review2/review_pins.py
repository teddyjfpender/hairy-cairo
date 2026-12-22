"""Review regressions run on the Cairo 2.22.0 release corpus and its oracle.

The checked-in corpus (conformance/corpus) is historical 2.19.6 data, used only by
`make legacy-2.19.6`. Live benchmark runners use the current release.
"""

import json
import os
import subprocess
import sys
from pathlib import Path

REPO = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(REPO / "tools"))
from _common import LEGACY_VERSION, UPSTREAM_VERSION  # noqa: E402
from fetch_corelib import CURRENT, verify_tree  # noqa: E402

CORELIB = Path(os.environ.get("UPSTREAM_CORELIB", CURRENT.target / "corelib/src"))


def require_version(exe, expected, *args):
    try:
        p = subprocess.run([exe, *args], capture_output=True, text=True, timeout=15)
    except (OSError, subprocess.TimeoutExpired) as exc:
        raise SystemExit(f"Cannot verify {exe} as {expected}: {exc}") from exc
    if p.returncode or p.stdout.strip() != expected:
        raise SystemExit(f"Expected {expected} from {exe}, got exit {p.returncode}, "
                         f"stdout {p.stdout.strip()[:160]!r}, stderr {p.stderr.strip()[:240]!r}")


def require_legacy(oracle, corpus):
    expected = f"cairo-lang {LEGACY_VERSION}"
    source = json.loads((corpus / "PROVENANCE.json").read_text())["oracle"]
    if source != expected:
        raise SystemExit(f"Expected {expected} corpus at {corpus}, got {source}")
    require_version(oracle, expected, "version")


def require_release(oracle, corpus):
    expected = f"cairo-lang {UPSTREAM_VERSION}"
    source = json.loads((corpus / "PROVENANCE.json").read_text())["oracle"]
    if source != expected:
        raise SystemExit(f"Expected {expected} corpus at {corpus} (make corpus), got {source}")
    require_version(oracle, expected, "version")


def require_runner(exe, name):
    require_version(exe, f"{name} {UPSTREAM_VERSION}", "--version")


def require_corelib():
    try:
        if CORELIB.name != "src":
            raise ValueError("expected a corelib/src directory")
        verify_tree(CORELIB.parent, CURRENT)
    except (OSError, ValueError) as exc:
        raise SystemExit(f"Invalid Cairo {UPSTREAM_VERSION} corelib at {CORELIB}: {exc}") from exc


def require_cairo0(python):
    require_version(python, "0.14.0.1", "-I", "-c",
                    "from importlib.metadata import version; print(version('cairo-lang'))")
