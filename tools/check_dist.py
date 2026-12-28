"""Test an archive of `make dist` as a person would use it who has only this archive.

Usage: python3 -I tools/check_dist.py ARCHIVE [--offline]

The first part reads the archive: its digest, the exact list of files, the pinned core library, the
licences, the system libraries that the programs need, and that no path of the build machine is left.

The second part runs the commands of docs/guide/download.md, and the pages of the guide in between, in
one shell with an empty HOME and only the PATH of the system. On macOS the shell also cannot
read the real home directory, Homebrew or /usr/local. A first run has no network. It takes each page up
to the first command that needs Scarb, and must leave no file of ours in HOME. A second run has the
network and takes the complete pages that need Scarb. `--offline` leaves it out.
"""

from __future__ import annotations

import argparse
from hashlib import sha256
import json
from pathlib import Path
import platform
import re
import subprocess
import sys
import tarfile
import tempfile
from types import SimpleNamespace

sys.path.insert(0, str(Path(__file__).resolve().parent))
from dist import CORELIB, FORMAT, PROGRAMS, private_paths  # noqa: E402
from _common import UPSTREAM_VERSION, sha256_file  # noqa: E402
from fetch_corelib import verify_tree  # noqa: E402
from package_preview import DIR, encode  # noqa: E402
import test_docs as docs  # noqa: E402

PAGE = "docs/guide/download.md"
REASON = ("not run", "tools/check_dist.py tests this command")
DOCUMENTED = "hairy-cairo-macos-arm64.tar.gz"
LICENCES = {"Apache-2.0.txt", "GPL-3.0.txt", "LGPL-3.0.txt", "MPL-2.0.txt", "cairo-corelib.txt", "ghc-9.6.6.txt",
            "haskell-packages.txt", "lean-4.37.1.txt", "lean-release.txt", "rust-crates.txt", "rust-library.html",
            "starknet-types-core.txt"}
TOOLCHAINS = "cargo rustc rustup ghc ghc-9.6.6 cabal lake lean elan scarb hc hc-check hc-oracle"
SCARB = "tools/fetch_scarb.py"
# The Python of macOS keeps compiled files of its own library here, whatever program it runs.
APPLE = "Library/Caches/com.apple.python"


def files_in(home: Path) -> list[str]:
    """Every file or empty directory that our programs could have left in HOME."""
    names = [p.relative_to(home) for p in home.rglob("*") if not p.is_dir() or not any(p.iterdir())]
    return sorted(str(p) for p in names if not p.is_relative_to(APPLE))


def unpack(archive: Path, target: Path) -> Path:
    """Take only regular files below one directory, as the archive must have nothing else."""
    recorded = archive.with_name(archive.name + ".sha256").read_text()
    if recorded != f"{sha256_file(archive)}  {archive.name}\n":
        raise ValueError("the file .sha256 does not have the digest and the name of the archive")
    seen = set()
    with tarfile.open(archive, "r:gz") as source:
        for member in source:
            parts = Path(member.name).parts
            if not member.isfile() or parts[0] != DIR or ".." in parts or member.name in seen:
                raise ValueError(f"unexpected entry {member.name}")
            if member.mode != (0o755 if parts[1] == "bin" else 0o644) or member.uid or member.uname or member.mtime:
                raise ValueError(f"{member.name} has the attributes of a file on the build machine")
            seen.add(member.name)
            path = target / member.name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(source.extractfile(member).read())
            path.chmod(member.mode)
    return target / DIR


def contents(root: Path) -> dict:
    """Check the files without running them. Return the manifest."""
    files = {str(p.relative_to(root)): p for p in root.rglob("*") if p.is_file()}
    lines = [f"{sha256(path.read_bytes()).hexdigest()}  {name}\n" for name, path in sorted(files.items())
             if name != "SHA256SUMS"]
    if (root / "SHA256SUMS").read_text() != "".join(lines):
        raise ValueError("SHA256SUMS does not fit the files")
    raw = (root / "manifest.json").read_bytes()
    manifest = json.loads(raw)
    if (raw != encode(manifest) or manifest["format"] != FORMAT or manifest["cairo"] != UPSTREAM_VERSION
            or not re.fullmatch("[0-9a-f]{40}", manifest["commit"])
            or manifest["platform"]["os"] != platform.system() or manifest["platform"]["arch"] != platform.machine()):
        raise ValueError("the manifest is wrong, or the archive is for another platform")
    if {p.name for p in (root / "bin").iterdir()} != PROGRAMS:
        raise ValueError("bin/ does not have exactly the programs of make install")
    if {p.name for p in (root / "LICENSES").iterdir()} != LICENCES or not (root / "LICENSE").is_file():
        raise ValueError("LICENSES/ does not have exactly the expected texts")
    third = (root / "THIRD_PARTY.md").read_text(encoding="utf-8")
    if missing := [name for name in LICENCES if f"LICENSES/{name}" not in third]:
        raise ValueError(f"THIRD_PARTY.md does not explain {missing}")
    verify_tree(root / CORELIB)
    if manifest["commit"] not in (root / "README.md").read_text(encoding="utf-8"):
        raise ValueError("README.md names another commit")

    # The Lean project has compiled its runtime with these paths. tools/dist.py compares them with that release.
    left = {name: found for name, path in files.items() if (found := private_paths(path.read_bytes()))}
    expected = {name: manifest["paths_from_the_lean_release"] for name in ("bin/hc-check", "manifest.json")}
    if left != {name: found for name, found in expected.items() if found}:
        raise ValueError(f"paths of a build machine are left: {left}")
    if platform.system() == "Darwin":
        for program in sorted((root / "bin").iterdir()):
            subprocess.run(["codesign", "--verify", "--strict", program], check=True)
            listed = subprocess.run(["otool", "-L", program], capture_output=True, text=True, check=True).stdout
            needed = re.findall(r"^\t(\S+)", listed, re.M)
            if not needed or not all(path.startswith(("/usr/lib/", "/System/Library/")) for path in needed):
                raise ValueError(f"{program.name} needs a library that is no part of macOS: {needed}")
    return manifest


def step(where: str, body: str, expected: str | None = None) -> SimpleNamespace:
    return SimpleNamespace(where=where, body=body, expected=expected, mark=None)


def commands(page: str, network: bool) -> list:
    found = [block for block in docs.blocks(page) if block.mark is None or block.mark[0] == "needs"]
    first = next((n for n, block in enumerate(found) if SCARB in block.body), len(found))
    return found if network else found[:first]


def person(archive: Path, network: bool) -> int:
    """Install, use and remove the archive in one shell. Return the number of blocks."""
    pages = {page: found for page in docs.GUIDE if page.startswith("docs/") and page != PAGE
             and (found := commands(page, network)) and (not network or len(found) > len(commands(page, False)))}
    needed = ({"docs/guide/certify-a-contract.md", "docs/guide/optimize.md"} if network
              else {"docs/guide/first-program.md", "docs/guide/optimize-off-chain.md"})
    if not needed <= set(pages):
        raise ValueError("the test does not reach the pages to certify and to optimize a program")
    install = [block for block in docs.blocks(PAGE) if block.mark == REASON]
    text = docs.read(PAGE)
    remove_line = text[:text.index("\n## Remove it\n")].count("\n")
    before = [b for b in install if int(b.where.rpartition(":")[2]) <= remove_line]
    after = install[len(before):]
    if len(before) < 2 or not after:
        raise ValueError(f"{PAGE} does not have the commands to install and to remove")
    for block in install:
        block.body = block.body.replace(DOCUMENTED, archive.name)
        block.expected = block.expected and block.expected.replace(DOCUMENTED, archive.name)

    with tempfile.TemporaryDirectory(prefix="hc-dist-") as temporary:
        base = Path(temporary).resolve()
        home, work, logs, temp = (base / name for name in ("home", "a directory", "logs", "tmp"))
        for directory in (home, work, logs, temp):
            directory.mkdir()
        for file in (archive, archive.with_name(archive.name + ".sha256")):
            (work / file.name).write_bytes(file.read_bytes())
        top = f'cd "{work / DIR}"\n'
        steps = [step("no toolchain is on PATH", f"command -v {TOOLCHAINS} || true\n"), *before,
                 step("the command in README.md", f"{top}shasum -a 256 -c SHA256SUMS > /dev/null\n")]
        for page, found in pages.items():
            steps += [step(f"before {page}", f"{top}rm -rf build\n"), *found]
            if not network:
                steps.append(step(f"HOME is empty after {page}",
                                  f'find "$HOME" -type f -not -path "$HOME/{APPLE}/*"\n'))
        steps += [step("before the removal", top), *after]
        env = {"HOME": str(home), "PATH": "/usr/bin:/bin:/usr/sbin:/sbin", "TMPDIR": str(temp), "LANG": "C.UTF-8"}
        prefix: tuple[str, ...] = ()
        if platform.system() == "Darwin":
            hidden = " ".join(f'(subpath "{path}")' for path in (Path.home(), "/opt/homebrew", "/usr/local"))
            if base.is_relative_to(Path.home()):
                raise ValueError("TMPDIR is below the home directory, which the test has to hide")
            prefix = ("sandbox-exec", "-p", f"(version 1)(allow default)(deny file-read* file-write* {hidden})"
                      + ("" if network else "(deny network*)"))
            steps.insert(0, step("the real home directory is hidden", f'! ls "{Path.home()}" 2> /dev/null\n'))
        for block, (code, printed) in zip(steps, docs.session(logs, steps, env, work, prefix)):
            printed = printed.replace(str(work / DIR), "/path/to/hairy-cairo")
            if problem := docs.wrong(block, code, printed):
                docs.fail(block.where, problem)
        if left := sorted({p.name for p in work.iterdir()} - {archive.name, archive.name + ".sha256"}):
            docs.fail(PAGE, f"the removal leaves {left}")
        cache = home / ".cache/hairy-cairo"
        if cache.exists() or (not network and files_in(home)):
            docs.fail(PAGE, f"the removal leaves files in HOME: {files_in(home)[:10]}")
        return len(steps)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("archive", type=Path)
    parser.add_argument("--offline", action="store_true", help="leave out the commands of the guide that need Scarb")
    args = parser.parse_args()
    archive = args.archive.resolve()
    try:
        with tempfile.TemporaryDirectory(prefix="hc-dist-") as temporary:
            manifest = contents(unpack(archive, Path(temporary)))
        print(f"dist: the files, digests, licences and libraries of {manifest['commit']} are correct", flush=True)
        count = person(archive, network=False)
        print(f"dist: {count} steps without the network", flush=True)
        if not args.offline and not docs.errors:
            count = person(archive, network=True)
            print(f"dist: {count} steps with the network, for Scarb", flush=True)
    except (ValueError, KeyError, OSError, subprocess.SubprocessError, tarfile.TarError) as error:
        docs.fail(archive.name, str(error))
    for text in docs.errors:
        print(f"error: {text}", file=sys.stderr)
    if not docs.errors:
        print("dist: a person with only this archive can install it, follow the guide and remove it"
              + (", but the commands that need Scarb were left out" if args.offline else ""))
    return 1 if docs.errors else 0


if __name__ == "__main__":
    sys.exit(main())
