"""Select the Cairo release used by the checked optimizer's reference tools."""
from __future__ import annotations

from pathlib import Path
import subprocess

from _common import LEGACY_VERSION, UPSTREAM_VERSION


def cairo_target(vm: Path | str, oracle: Path | str | None = None) -> str:
    """Use only the VM for a supplied Sierra reference, preserving offline replay."""
    runner = subprocess.check_output([vm, "--version"], text=True, timeout=10).strip()
    for version in (UPSTREAM_VERSION, LEGACY_VERSION):
        if runner == f"o2-run {version}":
            break
    else:
        raise ValueError(f"unexpected Cairo VM runner version {runner!r}")
    if oracle is not None:
        compiler = subprocess.check_output([oracle, "version"], text=True, timeout=10).strip()
        if compiler != f"cairo-lang {version}":
            raise ValueError(f"Cairo tools disagree ({runner!r} and {compiler!r})")
    return version
