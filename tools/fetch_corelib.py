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
from dataclasses import dataclass
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import LEGACY_VERSION, UPSTREAM_VERSION, sha256_file  # noqa: E402

CACHE = Path.home() / ".cache" / "hairy-cairo"


@dataclass(frozen=True)
class Release:
    version: str
    archive_sha256: str
    tree_sha256: str

    @property
    def url(self) -> str:
        return f"https://github.com/starkware-libs/cairo/archive/refs/tags/v{self.version}.tar.gz"

    @property
    def archive(self) -> Path:
        return CACHE / "dl" / f"cairo-v{self.version}.tar.gz"

    @property
    def target(self) -> Path:
        return CACHE / f"cairo-{self.version}"


# Source archives also pinned in rs/hc-oracle/src/corelib.rs. The tree
# digest covers sorted [relative POSIX path, file SHA-256] pairs as compact JSON.
RELEASES = {
    release.version: release for release in (
        Release("2.22.0",  # 170 files
                "0654131f07c77329e1664d853852f95b4e7c0d5795149e34135a78c8bd77699d",
                "7dcc73cbc771a44fe3c01703a7b507b17ba2563609569439c6e5f65abb110ae2"),
        Release("2.19.6",  # 169 files
                "01ac598df1c936012649a2c59db69a242cd03ca9f282620adcbf9d031eba692e",
                "6f6f45f9854f89243b14c8c6468b399651cfca4b5a33dffacfb35e8c3f562180"),
    )
}
CURRENT = RELEASES[UPSTREAM_VERSION]
ARCHIVE = CURRENT.archive
TARGET = CURRENT.target


def verify_archive(path: Path, release: Release = CURRENT) -> None:
    if path.is_symlink() or not path.is_file():
        raise ValueError(f"expected regular archive at {path}")
    digest = sha256_file(path)
    if digest != release.archive_sha256:
        raise ValueError(f"{path} has SHA-256 {digest}, expected {release.archive_sha256}")


def verify_tree(corelib: Path, release: Release = CURRENT) -> None:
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
    if digest != release.tree_sha256:
        raise ValueError(f"{corelib} has tree digest {digest}, expected {release.tree_sha256}")


def install(archive: Path, target: Path, *, offline: bool, release: Release = CURRENT) -> None:
    if not offline and not os.path.lexists(archive):
        archive.parent.mkdir(parents=True, exist_ok=True)
        print(f"downloading {release.url}")
        with tempfile.TemporaryDirectory(dir=archive.parent) as directory:
            part = Path(directory) / "download"
            with urllib.request.urlopen(release.url, timeout=90) as response, part.open("xb") as output:
                shutil.copyfileobj(response, output)
            verify_archive(part, release)
            try:
                os.link(part, archive)
            except FileExistsError:
                pass  # A second installer may have finished first. Check its result below.
    verify_archive(archive, release)
    if not offline and not os.path.lexists(target):
        target.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=target.parent) as directory:
            staged = Path(directory) / release.target.name
            prefix = f"{release.target.name}/corelib/"
            with tarfile.open(archive, "r:gz") as source:
                members = [m for m in source if m.name.startswith(prefix)
                           and (m.isfile() or m.isdir())]
                source.extractall(directory, members=members, filter="data")
            verify_tree(staged / "corelib", release)
            try:
                staged.rename(target)
            except OSError:
                if not target.is_dir():
                    raise
    if target.is_symlink():
        raise ValueError(f"unexpected symlink at {target}")
    verify_tree(target / "corelib", release)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify-only", action="store_true", help="no network access or writes")
    selection = parser.add_mutually_exclusive_group()
    selection.add_argument("--target-cairo", default=UPSTREAM_VERSION, choices=tuple(RELEASES))
    selection.add_argument("--all", action="store_true", help="also prepare the legacy comparison compiler")
    args = parser.parse_args()
    selected = RELEASES[args.target_cairo]
    versions = (selected, RELEASES[LEGACY_VERSION]) if args.all else (selected,)
    try:
        for release in versions:
            install(release.archive, release.target, offline=args.verify_only, release=release)
        override = os.environ.get("HC_CORELIB")
        if override is not None:
            path = Path(override)
            if path.name != "src" or not path.is_absolute():
                raise ValueError("HC_CORELIB must be an absolute path to the pinned corelib/src")
            verify_tree(path.parent, selected)
    except (ValueError, OSError, tarfile.TarError) as error:
        print(f"corelib verification failed: {error}\n"
              "If the cache is damaged, move it aside. Then run make install or make setup again.", file=sys.stderr)
        return 1
    for release in versions:
        print(f"verified Cairo {release.version} archive and corelib at {release.target / 'corelib'}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
