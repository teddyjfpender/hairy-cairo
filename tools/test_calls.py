#!/usr/bin/env python3
"""The format for properties of calls compiles with core Lean only, also with an older Lean release.

`spec/HairyCairoSpec/Calls/` has the format of a call and the summaries of a token. Another project can copy the folder, so it
may import nothing but itself. This test checks the imports, and compiles the files without Lake, with the Lean release of
this repository and with 4.23.0-rc2, which cairo-vm-lean uses. A release that is not installed is skipped with a message, and
nothing is downloaded. With `--require-all` a missing release is an error.

Usage: python3 -I tools/test_calls.py [--require-all]
"""

from __future__ import annotations

import argparse
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
SPEC = ROOT / "spec"
FOLDER = SPEC / "HairyCairoSpec/Calls"
OLDER = "leanprover/lean4:v4.23.0-rc2"


def toolchain(name: str) -> Path:
    home = Path(os.environ.get("ELAN_HOME", Path.home() / ".elan"))
    return home / "toolchains" / name.replace("/", "--").replace(":", "---") / "bin/lean"


def ordered() -> list[str]:
    """The modules of the folder, each after what it imports."""
    needs = {}
    for path in sorted(FOLDER.glob("*.lean")):
        imports = re.findall(r"^(?:public )?import (\S+)", path.read_text(), re.M)
        for name in imports:
            if not name.startswith("HairyCairoSpec.Calls."):
                raise SystemExit(f"FAIL: {path.relative_to(ROOT)} imports {name}")
        needs[f"HairyCairoSpec.Calls.{path.stem}"] = imports
    out: list[str] = []
    while len(out) < len(needs):
        ready = [name for name in needs if name not in out and all(other in out for other in needs[name])]
        if not ready:
            raise SystemExit("FAIL: the imports have a cycle or name a missing file")
        out += ready
    return out


def compile_all(lean: Path, modules: list[str]) -> None:
    with tempfile.TemporaryDirectory(prefix="hc-calls.") as scratch:
        for name in modules:
            file = name.replace(".", "/")
            source = Path(scratch) / f"{file}.lean"
            source.parent.mkdir(parents=True, exist_ok=True)
            source.write_bytes((SPEC / f"{file}.lean").read_bytes())
            done = subprocess.run([lean, "-o", source.with_suffix(".olean"), source], env=dict(os.environ, LEAN_PATH=scratch),
                                  cwd=scratch, capture_output=True, text=True)
            if done.returncode or "sorry" in done.stdout:
                raise SystemExit(f"FAIL: {lean}\n{name}\n{done.stdout[-3000:]}{done.stderr[-3000:]}")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--require-all", action="store_true")
    options = parser.parse_args()
    modules = ordered()
    for name in ((SPEC / "lean-toolchain").read_text().strip(), OLDER):
        lean = toolchain(name)
        if lean.exists():
            compile_all(lean, modules)
            print(f"{len(modules)} modules of the format compile with {name}")
        elif options.require_all:
            raise SystemExit(f"FAIL: {name} is not installed")
        else:
            print(f"SKIPPED: {name} is not installed, so nothing is known about it")


if __name__ == "__main__":
    sys.exit(main())
