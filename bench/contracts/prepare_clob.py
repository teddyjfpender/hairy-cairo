"""Build the pinned prediction-market CLOB from a local checkout in a new directory."""
from __future__ import annotations

import argparse
from hashlib import sha256
import io
import os
from pathlib import Path
import subprocess
import tarfile

REV = "d384afa49c7192906193b10b2f186441116b18b6"
LOCK = "f9f2c51c145ab34fa9e9a92501ae4cac99b437c7ff9bde0f74e8e7c92860f28c"
ORIGINAL = "ba8017509216e9631c4789d9f7cacc175185d96ddbb69794857c8bb4a2f4fc2c"


def specify_store(root):
    # Explicitly retain the 2.11.4 identity conversion on this u256.
    # Its Store implementation writes two cells. A felt252 write would
    # change the storage trace even for small values.
    path = root / "src/libraries/lockers.cairo"
    source = path.read_bytes()
    if sha256(source).hexdigest() != ORIGINAL:
        raise ValueError("unexpected locker implementation")
    old = b"Store::write(address_domain, base, packed.into()).unwrap_syscall();"
    new = b"Store::<u256>::write(address_domain, base, packed).unwrap_syscall();"
    if source.count(old) != 1:
        raise ValueError("ambiguous write")
    path.write_bytes(source.replace(old, new))


def use_default_list(root):
    # Cairo 2.22 retired the named experimental list. Use the default
    # allowlist and keep the compiler's check enabled.
    manifest = root / "Scarb.toml"
    settings = manifest.read_bytes()
    if sha256(settings).hexdigest() != "d3a2e02c4c39a1e14dd17d22a339d9b6dc91c2fabd4a6d3d92b05fd1f2772971":
        raise ValueError("unexpected manifest")
    manifest.write_bytes(settings.replace(b'allowed-libfuncs-list.name = "experimental"\n', b""))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checkout", required=True, type=Path)
    parser.add_argument("--work", required=True, type=Path)
    parser.add_argument("--toolchains", required=True, type=Path, help="VERSION/bin/scarb installations")
    parser.add_argument("--version", choices=("2.11.4", "2.22.0"), required=True)
    parser.add_argument("--check-store", action="store_true",
                        help="rebuild 2.11.4 with only the explicit Store type and check identical outputs")
    args = parser.parse_args()
    version = args.version
    if args.check_store and version != "2.11.4":
        parser.error("--check-store requires the original 2.11.4 compiler")
    folder = args.work.resolve() / "clob"
    root = folder / ("control" if args.check_store else version)
    root.mkdir(parents=True)
    archive = subprocess.check_output(["git", "-C", args.checkout, "archive", "--format=tar", REV,
                                       "src", "Scarb.toml", "Scarb.lock", "README.md"])
    with tarfile.open(fileobj=io.BytesIO(archive)) as tar:
        if any(not (m.isfile() or m.isdir()) for m in tar):
            raise ValueError("unsupported archive entry")
        tar.extractall(root, filter="data")
    lock = root / "Scarb.lock"
    if sha256(lock.read_bytes()).hexdigest() != LOCK:
        raise ValueError("wrong lockfile")
    if any(b"dojo" in f.read_bytes().lower() for f in (root / "Scarb.toml", lock)):
        raise ValueError("excluded dependency")
    if args.check_store or version == "2.22.0":
        specify_store(root)
    if version == "2.22.0":
        use_default_list(root)
    tools = args.toolchains.resolve() / version / "bin"
    env = dict(os.environ, PATH=f"{tools}{os.pathsep}{os.environ['PATH']}", CARGO_BUILD_JOBS="1",
               SCARB_CACHE=str(args.work.resolve() / "cache" / version), RAYON_NUM_THREADS="1",
               GIT_TERMINAL_PROMPT="0", NO_COLOR="1")
    scarb = tools / "scarb"
    if subprocess.check_output([scarb, "--version"], env=env, text=True).split()[:2] != ["scarb", version]:
        raise ValueError("toolchain differs from selected pin")
    subprocess.run([scarb, "--release", "build", "--workspace"], cwd=root, env=env, check=True)
    if sha256(lock.read_bytes()).hexdigest() != LOCK:
        raise ValueError("the build changed the lockfile")
    output = root / "target/release"
    artifacts = set()
    for suffix in ("contract_class", "compiled_contract_class"):
        paths = list(output.glob(f"*.{suffix}.json"))
        if len(paths) != 14:
            raise ValueError(f"expected 14 {suffix} artifacts, got {len(paths)}")
        artifacts.update(p.name for p in paths)
    if args.check_store:
        original = folder / version / "target/release"
        for name in sorted(artifacts):
            if (original / name).read_bytes() != (output / name).read_bytes():
                raise ValueError(f"explicit storage type changed {name}")
        print("Explicit storage type preserved all 14 Sierra and 14 CASM artifacts byte for byte.")


if __name__ == "__main__":
    main()
