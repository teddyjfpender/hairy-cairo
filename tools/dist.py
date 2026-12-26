"""Build the archive that people can download in place of a build, and test it.

Usage: python3 -I tools/dist.py [--jobs N] [--offline]

`make dist` runs this file in a clean checkout. It builds the programs of `make install` again, with
neutral names in place of the directories of this machine. The archive also has the pinned Cairo core
library, the licences of all parts, the files that the guide uses, `manifest.json` and `SHA256SUMS`.
Nothing is published. The archive appears in `build/dist` only if `tools/check_dist.py` accepts it.
"""

from __future__ import annotations

import argparse
from hashlib import sha256
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
import _notices  # noqa: E402
from _common import REPO, UPSTREAM_VERSION, sha256_file  # noqa: E402
import fetch_corelib  # noqa: E402
import install  # noqa: E402
from package_preview import DIR, LOCKS, command, encode, pack, revision  # noqa: E402

OUT = REPO / "build/dist"
FORMAT = "hairy-cairo/download/v1"
PROGRAMS = {"hc", "hc-check", "hc-hs", "hc-opt", "hc-oracle", "o2-run"}
CORELIB = f"lib/cairo-{UPSTREAM_VERSION}/corelib"
# The commands of the guide name these files, so they have the same place as in a checkout.
GUIDE_FILES = ["docs/guide/examples", "bench/o1/workloads/felt_loop.cairo", "conformance/corpus/amm_swap/program.cairo",
               "tools/_common.py", "tools/fetch_corelib.py", "tools/fetch_scarb.py", "tools/scarb-pins.json"]
SYSTEMS = {"Darwin": "macos", "Linux": "linux"}
MACHINES = {"aarch64": "arm64", "amd64": "x86_64"}
# Directories of a machine. No word has to end before the path: the strings of a Rust program have no
# separator. The path ends at the first byte that is no printable ASCII, or at a quote.
MACHINE_PATH = re.compile(rb"/(?:Users|home|root|(?:private/)?(?:tmp|var/folders|var/tmp)|opt|nix)/[!#-&(-~]+")

README = """# hairy-cairo {release}

hairy-cairo compiles Cairo programs and gives a proof about each result. This directory has the programs for
{system} on {machine}, built from commit {commit}.
`hc version` prints this commit, and the package version {version}, which is the same in all releases so far.

Add the programs to your PATH and check a file:

    export PATH="$PWD/bin:$PATH"
    hc certify docs/guide/examples/library/src/lib.cairo

The guide for this version, with the way to remove everything again:
https://github.com/teddyjfpender/hairy-cairo/blob/{commit}/docs/guide/download.md

A message can name a page such as `docs/guide/read-a-report.md`. The pages are not in this directory. Read them here:
https://github.com/teddyjfpender/hairy-cairo/blob/{commit}/docs/README.md

hairy-cairo is experimental. What a certificate means, and what it does not mean:
https://github.com/teddyjfpender/hairy-cairo/blob/{commit}/README.md#what-a-certificate-means

| Here | Content |
| --- | --- |
| `bin/` | The programs. Keep them together, because `hc` looks for the others next to itself. |
| `lib/` | The Cairo {cairo} core library, unchanged |
| `docs/`, `bench/`, `conformance/`, `tools/` | Only the files that the commands of the guide use |
| `manifest.json` | The commit, the versions of all tools and the pinned inputs |
| `SHA256SUMS` | The digest of each file. Check them with `shasum -a 256 -c SHA256SUMS`. |
| `LICENSE`, `THIRD_PARTY.md`, `LICENSES/` | The licence of hairy-cairo and of every part from other projects |
"""


def name() -> str:
    """The file name has no version, so that the address of the latest release stays the same."""
    machine = platform.machine().lower()
    return f"{DIR}-{SYSTEMS[platform.system()]}-{MACHINES.get(machine, machine)}.tar.gz"


def release_name(changes: str) -> str:
    """The first heading of CHANGELOG.md: the version of the release, or `Unreleased` before it has one."""
    return re.search(r"^## (.+)$", changes, re.M)[1]


def private_paths(data: bytes, own: tuple[bytes, ...] = ()) -> list[str]:
    """Every path of a machine in a file, and every place that contains one of the given words."""
    found = {match[0] for match in MACHINE_PATH.finditer(data)}
    for word in own:
        start = data.find(word)
        if start >= 0:
            found.add(data[max(0, start - 20):start + len(word) + 20])
    return sorted(text.decode("ascii", "replace") for text in found)


def neutral_names() -> dict[str, str]:
    """Rust writes the path of each source file into a program. Replace the directories of this machine."""
    sysroot = command("rustc", "--print", "sysroot", cwd=REPO / "rs")
    places = {str(_notices.cargo_home()): "cargo", sysroot: "rust", str(REPO): "hairy-cairo"}
    return {"CARGO_ENCODED_RUSTFLAGS": "\x1f".join(f"--remap-path-prefix={path}=/{to}" for path, to in places.items())}


def stage(root: Path, programs: dict[str, Path], commit: str) -> dict:
    """Write every file of the archive below root, except manifest.json. Return the manifest."""
    (root / "bin").mkdir(parents=True)
    if set(programs) != PROGRAMS:
        raise ValueError(f"expected exactly the programs {sorted(PROGRAMS)}")
    for program, source in programs.items():
        shutil.copyfile(source, root / "bin" / program)
        (root / "bin" / program).chmod(0o755)
        # The names of local symbols are of no use without the build. On macOS, strip signs the file again.
        subprocess.run(["strip", root / "bin" / program], check=True, stderr=subprocess.DEVNULL)

    release = fetch_corelib.CURRENT
    fetch_corelib.verify_archive(release.archive)
    shutil.copytree(release.target / "corelib", root / CORELIB)
    fetch_corelib.verify_tree(root / CORELIB)

    for path in GUIDE_FILES:
        (root / path).parent.mkdir(parents=True, exist_ok=True)
        if (REPO / path).is_dir():
            # Leave out what somebody has built there.
            shutil.copytree(REPO / path, root / path, ignore=shutil.ignore_patterns("target", "Scarb.lock"))
        else:
            shutil.copyfile(REPO / path, root / path)

    shutil.copyfile(REPO / "LICENSE", root / "LICENSE")
    shutil.copyfile(REPO / "THIRD_PARTY.md", root / "THIRD_PARTY.md")
    licences = root / "LICENSES"
    shutil.copytree(REPO / "LICENSES", licences)
    rust = REPO / "rs/Cargo.toml"
    lean, lean_texts = _notices.lean()
    lean_version = install.pinned("checker/lean-toolchain", r":v(\S+)$")
    if not (licences / f"lean-{lean_version}.txt").is_file():
        raise ValueError(f"LICENSES/ has no texts for the parts of Lean {lean_version}")
    with tarfile.open(release.archive, "r:gz") as source:
        (licences / "cairo-corelib.txt").write_bytes(source.extractfile(f"cairo-{UPSTREAM_VERSION}/LICENSE").read())
    (licences / "rust-crates.txt").write_text(_notices.crates(
        {"hc-cli": rust, "hc-oracle": rust, "o2-run": REPO / "bench/o2/runner/Cargo.toml"}), encoding="utf-8")
    (licences / "haskell-packages.txt").write_text(
        _notices.haskell({"hc-hs", "hc-opt"}, dict(os.environ, **install.haskell_env())), encoding="utf-8")
    (licences / "lean-release.txt").write_text(lean_texts, encoding="utf-8")
    (licences / "rust-library.html").write_bytes(_notices.rust_library())

    version = install.pinned("rs/Cargo.toml", r'^version = "([^"]+)"')
    (root / "README.md").write_text(README.format(
        release=release_name((REPO / "CHANGELOG.md").read_text(encoding="utf-8")), version=version, commit=commit,
        cairo=UPSTREAM_VERSION, system=platform.system().replace("Darwin", "macOS"), machine=platform.machine()),
        encoding="utf-8")

    # The runtime of Lean and its OpenSSL are linked as the Lean project has built them, so they still
    # name directories of that build. Accept a path only if the same bytes are in these libraries.
    shipped = b"".join(path.read_bytes() for path in sorted((lean / "lib").rglob("*.a"))
                       if path.name in ("libleanrt.a", "libcrypto.a", "libssl.a"))
    own = tuple({os.fsencode(REPO), os.fsencode(Path.home()), os.fsencode(Path.home().name)})
    from_lean = []
    for path in sorted(p for p in root.rglob("*") if p.is_file()):
        for text in private_paths(path.read_bytes(), own):
            if path.name == "hc-check" and text.encode() in shipped:
                from_lean.append(text)
            else:
                raise ValueError(f"{path.relative_to(root)} contains a path of this machine: {text}")

    manifest = {
        "format": FORMAT, "version": version, "commit": commit, "cairo": UPSTREAM_VERSION,
        "platform": {"os": platform.system(), "arch": platform.machine(),
                     "built_on": platform.mac_ver()[0] or platform.libc_ver()[1]},
        "tools": {
            "rustc": command("rustc", "--version", cwd=REPO / "rs"),
            "ghc": command("ghc-9.6.6", "--numeric-version"),
            "cabal": command("cabal", "--numeric-version"),
            "lean": command("lean", "--version", cwd=REPO / "checker"),
        },
        "pins": {lock: sha256_file(REPO / lock) for lock in LOCKS},
        "corelib": {"source": release.url, "archive_sha256": release.archive_sha256,
                    "tree_sha256": release.tree_sha256},
        "paths_from_the_lean_release": from_lean,
    }
    sums = {"manifest.json": sha256(encode(manifest)).hexdigest()}
    sums.update({str(p.relative_to(root)): sha256_file(p) for p in root.rglob("*") if p.is_file()})
    (root / "SHA256SUMS").write_text("".join(f"{digest}  {path}\n" for path, digest in sorted(sums.items())))
    return manifest


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--jobs", type=int, help="limit the parallel jobs of every build step")
    parser.add_argument("--offline", action="store_true",
                        help="download nothing, and test only the commands of the guide that need no Scarb")
    args = parser.parse_args()
    if platform.system() not in SYSTEMS:
        parser.error("only macOS and Linux are supported")
    try:
        commit = revision()
        if not install.doctor():
            return 1
        OUT.mkdir(parents=True, exist_ok=True)
        for old in (name(), name() + ".sha256"):
            (OUT / old).unlink(missing_ok=True)
        cargo = OUT / "cargo"
        programs = install.build(args.jobs, args.offline, (cargo, cargo), neutral_names())
        print("\n==> Pack the archive", flush=True)
        with tempfile.TemporaryDirectory(dir=OUT) as work:
            root, archive = Path(work) / DIR, Path(work) / name()
            manifest = stage(root, programs, commit)
            pack(archive, manifest, {str(p.relative_to(root)): p for p in root.rglob("*") if p.is_file()})
            digest = sha256_file(archive)
            sidecar = archive.with_name(archive.name + ".sha256")
            sidecar.write_text(f"{digest}  {archive.name}\n")
            print("\n==> Test the archive", flush=True)
            subprocess.run([sys.executable, "-I", REPO / "tools/check_dist.py", archive]
                           + (["--offline"] if args.offline else []), check=True)
            if revision() != commit:
                raise ValueError("the checkout changed during the build")
            for file in (archive, sidecar):
                file.replace(OUT / file.name)
    except (install.InstallError, ValueError, OSError, subprocess.SubprocessError, tarfile.TarError) as error:
        print(f"\nerror: {error}", file=sys.stderr)
        return 1
    size = (OUT / name()).stat().st_size
    print(f"\n{OUT / name()}\n  commit   {commit}\n  size     {size / 10**6:.0f} MB\n  SHA-256  {digest}\n"
          "Nothing was published.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
