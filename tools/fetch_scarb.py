"""Install or verify versioned Scarb metadata drivers without changing PATH."""
from __future__ import annotations

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import tarfile
import tempfile
from urllib.request import urlopen

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import UPSTREAM_VERSION, LEGACY_VERSION, sha256_file  # noqa: E402
from fetch_corelib import CACHE  # noqa: E402

PINS = json.loads(Path(__file__).with_name("scarb-pins.json").read_bytes())
VERSIONS = (LEGACY_VERSION, UPSTREAM_VERSION)


def host():
    arch = {"arm64": "aarch64", "amd64": "x86_64"}.get(platform.machine().lower(), platform.machine().lower())
    if sys.platform == "darwin":
        return arch + "-apple-darwin"
    if sys.platform == "linux":
        return arch + ("-unknown-linux-gnu" if platform.libc_ver()[0] == "glibc" else "-unknown-linux-musl")
    raise ValueError(f"no Scarb metadata driver pinned for {arch}/{sys.platform}")


def executable(version, root=CACHE):
    return root / f"scarb-{version}" / host() / "bin/scarb"


def install(version, root=CACHE, *, verify_only=False, archives=None):
    """Only unpack the selected binary from an authenticated archive."""
    triple = host()
    pin = PINS[version]["archives"].get(triple)
    if not pin:
        raise ValueError(f"no Scarb {version} archive pinned for {triple}")
    package = f"scarb-v{version}-{triple}"
    archive = root / "dl" / (package + ".tar.gz")
    binary = executable(version, root)
    if not verify_only and not archive.exists():
        archive.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=archive.parent) as temp:
            stage = Path(temp) / archive.name
            if archives:
                shutil.copyfile(archives / archive.name, stage)
            else:
                url = f"https://github.com/software-mansion/scarb/releases/download/v{version}/{archive.name}"
                with urlopen(url, timeout=180) as source, stage.open("wb") as target:
                    shutil.copyfileobj(source, target)
            if sha256_file(stage) != pin:
                raise ValueError(f"checksum mismatch for {archive.name}")
            os.link(stage, archive)
    if archive.is_symlink() or not archive.is_file() or sha256_file(archive) != pin:
        raise ValueError(f"missing or mismatched {archive}, run make setup or inspect existing cache")
    with tarfile.open(archive, "r:gz") as bundle:
        member = bundle.getmember(package + "/bin/scarb")
        if not member.isfile():
            raise ValueError(f"expected a regular file for {member.name}")
        with bundle.extractfile(member) as reader:
            data = reader.read()
    if not verify_only and not binary.exists():
        binary.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=binary.parent) as temp:
            stage = Path(temp) / "scarb"
            stage.write_bytes(data)
            stage.chmod(0o755)
            os.link(stage, binary)
    if binary.is_symlink() or not binary.is_file() or sha256_file(binary) != sha256(data).hexdigest():
        raise ValueError(f"missing or mismatched executable {binary}")
    lines = subprocess.check_output([binary, "--version"], text=True, timeout=20).splitlines()
    expected = ["scarb " + version, "cairo: " + version, "sierra: " + PINS[version]["sierra"]]
    if len(lines) < 3 or any(l.partition(" (")[0] != e for l, e in zip(lines, expected)):
        raise ValueError(f"unexpected Scarb toolchain for {version}: {lines}")
    return binary


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify-only", action="store_true")
    parser.add_argument("--archives", type=Path, help="local release archives, with their original names")
    parser.add_argument("--root", type=Path, default=CACHE)
    parser.add_argument("--target-cairo", choices=VERSIONS)
    args = parser.parse_args()
    if set(PINS) != set(VERSIONS):
        parser.error("review both Scarb profiles on upgrade")
    for version in ([args.target_cairo] if args.target_cairo else VERSIONS):
        print(install(version, args.root, verify_only=args.verify_only, archives=args.archives))


if __name__ == "__main__":
    main()
