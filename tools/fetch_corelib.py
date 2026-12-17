"""Fetch the Cairo corelib matching the pinned compiler (cairo-lang 2.19.6).

The crates.io packages do not ship `corelib/`, so we download the upstream source archive once,
verify its SHA-256, and extract only `corelib/` into a cache outside the repository:

    ~/.cache/hairy-cairo/cairo-2.19.6/corelib/src

Nothing is copied into the repository. Usage: python3 -I tools/fetch_corelib.py
"""

from __future__ import annotations

import sys
import tarfile
import urllib.request
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import sha256_file  # noqa: E402

URL = "https://github.com/starkware-libs/cairo/archive/refs/tags/v2.19.6.tar.gz"
# Recorded on 2026-12-17 with `shasum -a 256`; must match rs/hc-oracle/src/corelib.rs.
SHA256 = "01ac598df1c936012649a2c59db69a242cd03ca9f282620adcbf9d031eba692e"
CACHE = Path.home() / ".cache" / "hairy-cairo"
ARCHIVE = CACHE / "dl" / "cairo-v2.19.6.tar.gz"
TARGET = CACHE / "cairo-2.19.6"
PREFIX = "cairo-2.19.6/corelib/"


def main() -> int:
    if (TARGET / "corelib" / "src" / "lib.cairo").is_file():
        print(f"corelib present: {TARGET / 'corelib' / 'src'}")
        return 0
    ARCHIVE.parent.mkdir(parents=True, exist_ok=True)
    if not ARCHIVE.is_file():
        print(f"downloading {URL} (network)")
        urllib.request.urlretrieve(URL, ARCHIVE)  # noqa: S310 - fixed https URL
    actual = sha256_file(ARCHIVE)
    if actual != SHA256:
        print(f"error: {ARCHIVE} has sha256 {actual}, expected {SHA256}", file=sys.stderr)
        return 1
    with tarfile.open(ARCHIVE, "r:gz") as archive:
        members = []
        for member in archive.getmembers():
            if not member.name.startswith(PREFIX) or not (member.isfile() or member.isdir()):
                continue
            member.name = member.name[len("cairo-2.19.6/"):]
            members.append(member)
        archive.extractall(TARGET, members=members, filter="data")
    print(f"corelib extracted: {TARGET / 'corelib' / 'src'}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
