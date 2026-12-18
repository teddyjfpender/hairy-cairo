"""Install and validate the pinned Cairo corelib outside the repository.

Use python3 -I tools/fetch_corelib.py --verify-only for an offline check.
A corrupt or partial cache is preserved for inspection, never overwritten.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import shutil
import sys
import tarfile
import tempfile
import urllib.request
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import sha256_file  # noqa: E402

URL = "https://github.com/starkware-libs/cairo/archive/refs/tags/v2.19.6.tar.gz"
# Recorded on 2026-12-17 with shasum -a 256, also pinned in rs/hc-oracle/src/corelib.rs.
SHA256 = "01ac598df1c936012649a2c59db69a242cd03ca9f282620adcbf9d031eba692e"
# Sorted compact JSON of [corelib-relative POSIX path, hex SHA-256] for all 169 files.
TREE_SHA256 = "6f6f45f9854f89243b14c8c6468b399651cfca4b5a33dffacfb35e8c3f562180"
CACHE = Path.home() / ".cache" / "hairy-cairo"
ARCHIVE = CACHE / "dl" / "cairo-v2.19.6.tar.gz"
TARGET = CACHE / "cairo-2.19.6"
PREFIX = "cairo-2.19.6/corelib/"


def verify_archive(path: Path) -> None:
    if path.is_symlink() or not path.is_file():
        raise ValueError(f"expected regular archive at {path}")
    digest = sha256_file(path)
    if digest != SHA256:
        raise ValueError(f"{path} has SHA-256 {digest}, expected {SHA256}")


def verify_tree(corelib: Path) -> None:
    files = []

    def visit(directory: Path) -> None:
        for entry in directory.iterdir():
            if entry.is_symlink():
                raise ValueError(f"unexpected symlink in corelib at {entry}")
            if entry.is_dir():
                visit(entry)
            elif entry.is_file():
                files.append((entry.relative_to(corelib).as_posix(), sha256_file(entry)))
            else:
                raise ValueError(f"expected regular file at {entry}")

    if corelib.is_symlink() or not corelib.is_dir():
        raise ValueError(f"expected corelib directory at {corelib}")
    visit(corelib)
    payload = json.dumps(sorted(files), separators=(",", ":")).encode()
    digest = hashlib.sha256(payload).hexdigest()
    if digest != TREE_SHA256:
        raise ValueError(f"{corelib} has tree digest {digest}, expected {TREE_SHA256}")


def install(archive: Path, target: Path, *, offline: bool) -> None:
    if not offline and not os.path.lexists(archive):
        archive.parent.mkdir(parents=True, exist_ok=True)
        print(f"downloading {URL}")
        with tempfile.TemporaryDirectory(dir=archive.parent) as directory:
            part = Path(directory) / "download"
            with urllib.request.urlopen(URL, timeout=90) as response, part.open("xb") as output:
                shutil.copyfileobj(response, output)
            verify_archive(part)
            try:
                os.link(part, archive)
            except FileExistsError:
                pass  # A second installer may have finished first. Check its result below.
    verify_archive(archive)
    if not offline and not os.path.lexists(target):
        target.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=target.parent) as directory:
            staged = Path(directory) / target.name
            with tarfile.open(archive, "r:gz") as source:
                members = [m for m in source if m.name.startswith(PREFIX)
                           and (m.isfile() or m.isdir())]
                source.extractall(directory, members=members, filter="data")
            verify_tree(staged / "corelib")
            try:
                staged.rename(target)
            except OSError:
                if not target.is_dir():
                    raise
    if target.is_symlink():
        raise ValueError(f"unexpected symlink at {target}")
    verify_tree(target / "corelib")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify-only", action="store_true", help="no network access or writes")
    args = parser.parse_args()
    try:
        install(ARCHIVE, TARGET, offline=args.verify_only)
        override = os.environ.get("HC_CORELIB")
        if override is not None:
            path = Path(override)
            if path.name != "src" or not path.is_absolute():
                raise ValueError("HC_CORELIB must be an absolute path to the pinned corelib/src")
            verify_tree(path.parent)
    except (ValueError, OSError, tarfile.TarError) as error:
        print(f"corelib verification failed: {error}\n"
              "Move any damaged cache aside and run make setup.", file=sys.stderr)
        return 1
    print(f"verified Cairo 2.19.6 archive and corelib at {TARGET / 'corelib'}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
