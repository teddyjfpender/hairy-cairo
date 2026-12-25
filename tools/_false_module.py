"""A compiled Lean module with a proof of `False` that the kernel never saw, for the tests of `hc op` and `hc rule`.

A proof by hand can import such a module only if it stands where Lean looks for modules. So there is also a
copy of `spec` that has it between its own modules. The copy has only links, and nothing changes `spec`.
"""

from __future__ import annotations

import subprocess
from pathlib import Path

NAME = "HcFalse"
SOURCE = """import Lean
open Lean Elab
set_option debug.skipKernelTC true in
run_cmd Command.liftCoreM <| addDecl (.thmDecl
  { name := `HcFalse.cheat, levelParams := [], type := mkConst ``False, value := mkConst ``True.intro })
"""


def compiled(spec: Path, folder: Path) -> Path:
    """The module, outside of every place that Lean knows."""
    source, module = folder / f"{NAME}.lean", folder / f"{NAME}.olean"
    source.write_text(SOURCE)
    subprocess.run(["lake", "env", "lean", f"--root={folder}", "-o", module, source], cwd=spec, check=True)
    return module


def project(spec: Path, folder: Path, module: Path) -> Path:
    """A Lean project like `spec` that has the module, too."""
    copy = folder / "spec"
    library = Path(".lake/build/lib/lean")
    (copy / library).mkdir(parents=True)
    for part in (Path(), library):
        for path in (spec / part).resolve().iterdir():
            if path.name != ".lake":
                (copy / part / path.name).symlink_to(path)
    (copy / library / module.name).symlink_to(module)
    return copy
