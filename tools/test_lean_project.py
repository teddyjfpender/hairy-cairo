#!/usr/bin/env python3
"""The example of docs/guide/lean-project.md builds with this checkout, and the page shows its files.

    tools/test_lean_project.py [--evidence FOLDER [--refused FOLDER]]

This copies docs/guide/examples/lean-project to a new folder and replaces the pinned commit by the packages of this checkout,
so nothing is downloaded. Then it builds the project and asks Lean for the axioms of its theorems. It needs `make lean`.
FOLDER is what `hc certify NEW --original OLD -o FOLDER` wrote. Then `Check.lean` of the example must say that the theorem holds
for this class, or that it refuses the class of `--refused`. `tools/check_openzeppelin.py` uses this part.

It does not test that the pinned commit can be downloaded. docs/release-checklist.md has that step.
"""

from __future__ import annotations

import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import tomllib

ROOT = Path(__file__).resolve().parents[1]
EXAMPLE, PAGE = ROOT / "docs/guide/examples/lean-project", ROOT / "docs/guide/lean-project.md"
THEOREMS = ("transfer_announced", "announced_by_original", "announced_by_source")
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
PIN = re.compile(r'^git = "https://github\.com/teddyjfpender/hairy-cairo"\nrev = "[0-9a-f]{40}"\nsubDir = "checker"\n', re.M)
HOLDS = "MyToken.announced_by_original holds for transfer of this class"


def require(true: bool, text: str) -> None:
    if not true:
        raise SystemExit(f"FAIL: {text}")


def lake(folder: Path, *args: str, code: int = 0) -> str:
    # The packages of this checkout set their own options. LEAN_PATH of a caller would hide them.
    env = {name: value for name, value in os.environ.items() if name not in ("LEAN_PATH", "LEAN_SRC_PATH")}
    done = subprocess.run(["lake", *args], cwd=folder, env=env, capture_output=True, text=True)
    require(done.returncode == code, f"lake {' '.join(args)}: exit code {done.returncode}\n{done.stdout[-4000:]}{done.stderr[-4000:]}")
    return done.stdout


def shown() -> None:
    """Each block of Lean or TOML on the page is a part of one file of the example, and the toolchains agree."""
    files = [path.read_text(encoding="utf-8") for path in EXAMPLE.rglob("*") if path.is_file() and ".lake" not in path.parts]
    blocks = re.findall(r"^```(?:lean|toml)\n(.*?)^```$", PAGE.read_text(encoding="utf-8"), re.S | re.M)
    require(len(blocks) >= 3, "the page shows fewer than three parts of the example")
    for block in blocks:
        require(any(block in text for text in files), f"no file of the example has this part of the page:\n{block}")
    require((EXAMPLE / "lean-toolchain").read_text() == (ROOT / "checker/lean-toolchain").read_text(),
            "the example has another Lean release than checker/lean-toolchain")


def project(folder: Path) -> Path:
    """A copy of the example that uses this checkout instead of the pinned commit."""
    shutil.copytree(EXAMPLE, folder, ignore=shutil.ignore_patterns(".lake", "lake-manifest.json"))
    config = (folder / "lakefile.toml").read_text(encoding="utf-8")
    require(len(PIN.findall(config)) == 1, "lakefile.toml does not pin the repository by a full commit id")
    (folder / "lakefile.toml").write_text(PIN.sub(lambda _: f'path = "{ROOT / "checker"}"\n', config), encoding="utf-8")
    require(tomllib.loads((folder / "lakefile.toml").read_text())["require"][0]["path"] == str(ROOT / "checker"), "the copy is wrong")
    return folder


def build(folder: Path) -> None:
    lake(folder, "build", "--wfail")
    (folder / "Axioms.lean").write_text("import MyToken\n" + "".join(f"#print axioms MyToken.{name}\n" for name in THEOREMS))
    told = lake(folder, "env", "lean", "Axioms.lean")
    found = re.findall(r"'MyToken\.(\w+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", told)
    require({name for name, _ in found} == set(THEOREMS), f"no list of axioms for each theorem:\n{told}")
    for name, axioms in found:
        extra = set(re.findall(r"[\w.]+", axioms)) - AXIOMS
        require(not extra, f"{name} rests on {sorted(extra)}")


def evidence(folder: Path, good: list[Path], bad: list[Path]) -> None:
    for path, code in [(path, 0) for path in good] + [(path, 1) for path in bad]:
        told = lake(folder, "env", "lean", "--run", "Check.lean", str(path.resolve()), code=code).strip()
        require(told == HOLDS if code == 0 else told.startswith("refused: "), f"{path}: {told}")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--evidence", type=Path, action="append", default=[], metavar="FOLDER")
    parser.add_argument("--refused", type=Path, action="append", default=[], metavar="FOLDER")
    options = parser.parse_args()
    shown()
    with tempfile.TemporaryDirectory(prefix="hc-lean-project.") as scratch:
        folder = project(Path(scratch).resolve() / "project")
        build(folder)
        evidence(folder, options.evidence, options.refused)
    print(f"the example project builds, and its {len(THEOREMS)} theorems use only the axioms of Lean"
          + (f". Its check accepts {len(options.evidence)} classes and refuses {len(options.refused)}" if options.evidence else ""))


if __name__ == "__main__":
    main()
