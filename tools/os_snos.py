"""Prepare the pinned generator for Cairo VM execution without requesting Cairo Native."""
import argparse
import hashlib
import io
import json
from pathlib import Path
import subprocess
import sys
import tarfile
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from os_generate import SNOS  # noqa: E402

TREE = "110fd8aa5983f69d0c15e1b2fa708752e77866e1"
LOCK = "52569e39e1f4f640f7e972e220b7746682b02fbb9181ca6e1a1d9dabb86a2701"
MANIFEST = "crates/core/generate-pie/Cargo.toml"
SIERRA = "crates/starknet-os-types/src/sierra_contract_class.rs"
BEFORE = "4caa6988b80b49d1dabdbb9dba91f7fcdc2f7cdd38f87aeaea682726ea47a510"
AFTER = "0c945f3c3c11b91ff52e227f2455ab35639b9d4976a8139256cec3945b690aa8"
MODIFIED = "915abe50b771ef9da2586a2b6cd489c4abe4e3142120ffbed0001be6dd16d837"
RPC = b'rpc-client = { path = "../../rpc-client", features = ["cairo_native"] }'
VM = b'rpc-client = { path = "../../rpc-client" }'


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def sources(repo):
    """Use committed files only, never copy worktree changes or build products."""
    git = ["git", "--no-replace-objects", "-C", repo]
    tree = subprocess.check_output([*git, "rev-parse", SNOS+"^{tree}"], text=True).strip()
    require(tree == TREE, "unexpected upstream SNOS tree")
    data = subprocess.check_output([*git, "archive", "--format=tar", SNOS])
    files = {}
    with tarfile.open(fileobj=io.BytesIO(data)) as archive:
        for member in archive:
            if member.isdir():
                continue
            path = Path(member.name)
            require(member.isfile() and not path.is_absolute() and ".." not in path.parts
                    and str(path) == member.name and member.name not in files, "unexpected archive member")
            files[member.name] = (archive.extractfile(member).read(), bool(member.mode & 0o111))
    require(len(files) == 95, "unexpected source count")
    require(digest(files["Cargo.lock"][0]) == LOCK, "unexpected upstream lockfile")
    before, mode = files[MANIFEST]
    require(before.count(RPC) == 1, "unexpected RPC dependency")
    after = before.replace(RPC, VM)
    require(digest(after) == MODIFIED, "unexpected edited manifest")
    files[MANIFEST] = after, mode
    return files


def sierra_110(files):
    """Use the repository's existing 2.22.0 compiler for Sierra 1.10.0 only."""
    original, mode = files[SIERRA]
    require(digest(original) == BEFORE, "unexpected Sierra compiler source")
    point = b"        let extracted_program = cairo_lang_class\n"
    require(original.count(point) == 1, "ambiguous compiler insertion")
    snippet = Path(__file__).with_name("snos_sierra_110.rs.inc").read_bytes()
    changed = original.replace(point, snippet + point)
    require(digest(changed) == AFTER, "unexpected compiler adapter")
    return {**files, SIERRA: (changed, mode)}


def prepare(files, out):
    require(not out.exists() and not out.is_symlink(), "destination exists")
    with tempfile.TemporaryDirectory(dir=out.parent) as tmp:
        stage = Path(tmp) / "snos"
        for name, (content, executable) in files.items():
            p = stage / name
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_bytes(content)
            p.chmod(0o755 if executable else 0o644)
        check(files, stage)
        stage.rename(out)


def check(files, out):
    """Check every source file before or after a build. Skip Git and Cargo output only."""
    found = set()
    for child in out.iterdir():
        if child.name in {".git", "target"}:
            continue
        for p in (child, *child.rglob("*")):
            require(not p.is_symlink(), "unexpected symlink")
            if p.is_dir():
                continue
            name = p.relative_to(out).as_posix()
            require(p.is_file() and name in files, f"unexpected file {name}")
            require(files[name] == (p.read_bytes(), bool(p.stat().st_mode & 0o111)), f"changed file {name}")
            found.add(name)
    require(found == set(files), "missing files")


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--source", type=Path, required=True, help="git clone containing the pinned revision")
    parser.add_argument("--sierra-110", action="store_true", help="compile Sierra 1.10.0 with hc-oracle")
    target = parser.add_mutually_exclusive_group(required=True)
    target.add_argument("--out", type=Path, help="new directory for an isolated build")
    target.add_argument("--check", type=Path, help="check a prepared directory")
    args = parser.parse_args()
    files = sources(args.source)
    if args.sierra_110:
        files = sierra_110(files)
    if args.out:
        prepare(files, args.out)
    else:
        check(files, args.check)
    print(json.dumps(dict(source=SNOS, upstream_tree=TREE, files=len(files), lock_sha256=LOCK,
                          manifest=MANIFEST, modified_sha256=MODIFIED, engine="cairo-vm",
                          sierra_110_sha256=AFTER if args.sierra_110 else None), sort_keys=True))


if __name__ == "__main__":
    main()
