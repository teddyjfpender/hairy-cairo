"""Materialize the pinned, version-specific Cairo corpus from shared source fixtures.

Cairo 2.22 introduced E2201 for user declarations of Sierra primitives. Only
the explicit extern fixtures opt into that syntax. The original 2.19 files
remain byte-for-byte inputs to the historical forgery suite.
"""
from __future__ import annotations

import argparse
from hashlib import sha256
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import REPO, UPSTREAM_VERSION  # noqa: E402

PROFILE = REPO / "conformance/profiles" / UPSTREAM_VERSION
OUT = REPO / "build/targets" / UPSTREAM_VERSION
CORPUS = OUT / "corpus"
HISTORICAL = REPO / "conformance/corpus"
PINS = ("MANIFEST.sha256", "PROVENANCE.json")


def sources():
    for path in sorted(HISTORICAL.glob("*/program.cairo")):
        text = re.sub(rb"(?m)^(?=(?:pub )?extern (?:fn|type) )", b"#[allow(extern_outside_corelib)]\n", path.read_bytes())
        yield path.parent.name, text


def verify(root: Path):
    for file in PINS:
        if (root / file).read_bytes() != (PROFILE / file).read_bytes():
            raise ValueError(f"release pin mismatch in {file}")
    expected = {name: digest for digest, name in (line.split("  ", 1)
                for line in (PROFILE / "MANIFEST.sha256").read_text().splitlines())}
    if not expected or set(expected) != {p.relative_to(root).as_posix() for p in root.glob("*/*") if p.is_file()}:
        raise ValueError("release inventory mismatch")
    for name, digest in expected.items():
        if sha256((root / name).read_bytes()).hexdigest() != digest:
            raise ValueError(f"release artifact changed in {name}")
    if {name for name, _ in sources()} != {path.parent.name for path in root.glob("*/program.cairo")}:
        raise ValueError("release and historical case names differ")
    for name, content in sources():
        if content != (root / name / "program.cairo").read_bytes():
            raise ValueError(f"source changed in {name}")


def build(binary, *, update=False):
    OUT.mkdir(exist_ok=True, parents=True)
    with tempfile.TemporaryDirectory(prefix="hc-corpus-", dir=OUT) as tmp:
        temp = Path(tmp) / "corpus"
        temp.mkdir()
        for case, data in sources():
            folder = temp / case
            folder.mkdir()
            (folder / "program.cairo").write_bytes(data)
        with (OUT / "materialize.log").open("w") as log:
            subprocess.run([binary, "pin", "--corpus", temp], stdout=log, check=True)
        if update:
            PROFILE.mkdir(parents=True, exist_ok=True)
            for filename in PINS:
                shutil.copyfile(temp / filename, PROFILE / filename)
        verify(temp)
        previous = Path(tmp) / "previous"
        if CORPUS.exists():
            os.rename(CORPUS, previous)
        try:
            os.rename(temp, CORPUS)
        except OSError:
            if previous.exists():
                os.rename(previous, CORPUS)
            raise


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--conform", type=Path, default=REPO / "rs/target/release/hc-conform")
    action = parser.add_mutually_exclusive_group()
    action.add_argument("--update", action="store_true", help="replace release manifest for review")
    action.add_argument("--verify-only", action="store_true", help="check existing artifacts and source bytes")
    args = parser.parse_args()
    if not args.verify_only:
        build(args.conform, update=args.update)
    verify(CORPUS)
    print(f"Cairo {UPSTREAM_VERSION} validated {len(list(sources()))} programs from source to VM output.")


if __name__ == "__main__":
    main()
