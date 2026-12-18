"""Recover the pinned project sources or run selected Scarb builds, one at a time."""
from __future__ import annotations

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import tomllib

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from report import load, require, relative  # noqa: E402

PINS = {
    "beasts": "b2bfdd365dc2feb950dce6cd1d03ddac39b29131",
    "game-components": "5ba85ecd5e1e27fc228c5b98e550ee16e49967d1",
}
MIRRORS = {
    "abis": ("starkware-libs/ekubo-abis",
             ["946e1f3f97d48918d7cbd484de56bb2de8dd755e", "f4a16b95967c5596d5a3cd4e0422bb9a2e3eb017"]),
    "oracle-extension": ("onlyhyde/oracle-extension", ["993bc0eef55ae5cbcb384f83d82d98c239b23b4f"]),
}


def digest(root, files):
    entries = (f"{sha256(f.read_bytes()).hexdigest()}  {f.relative_to(root).as_posix()}\n" for f in sorted(files))
    return sha256("".join(entries).encode()).hexdigest()


def check_deps(root):
    for path in root.rglob("Scarb.*"):
        if path.name in ("Scarb.toml", "Scarb.lock"):
            require(b"dojo" not in path.read_bytes().lower(), f"excluded dependency in {path}")


def validate(root, pin):
    require(root.is_dir() and not root.is_symlink(), f"missing checkout {root}")
    paths = list(root.rglob("*"))
    require(not any(p.is_symlink() for p in paths), f"unexpected symlink in {root}")
    files = [p for p in paths if p.is_file()]
    tracked = [p for p in files if p.suffix == ".cairo" or p.name in {"Scarb.toml", "Scarb.lock"}]
    require(digest(root, tracked) == pin["source_sha256"], f"source drift in {root}")
    require(digest(root, files) == pin["tree_sha256"], f"checkout drift in {root}")
    check_deps(root)


def git(root, *args):
    return subprocess.check_output(["git", "-c", "core.autocrlf=false", "-c", "core.hooksPath=/dev/null",
                                    *args], cwd=root, env=dict(os.environ, GIT_TERMINAL_PROMPT="0"),
                                   stdin=subprocess.DEVNULL, text=True, timeout=300).strip()


def fetch(root, repo, pin):
    """Only fetch listed snapshots. Sparse rules exclude the mixed repository's unrelated package."""
    if root.exists():
        validate(root, pin)
        return
    root.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=root.parent) as scratch:
        stage = Path(scratch) / "tree"
        stage.mkdir()
        git(stage, "init", "-q")
        git(stage, "remote", "add", "origin", f"https://github.com/{repo}.git")
        git(stage, "fetch", "--no-tags", "--depth=1", "--filter=blob:none", "origin", pin["rev"])
        require(git(stage, "rev-parse", "FETCH_HEAD") == pin["rev"], "revision mismatch")
        if not pin.get("full"):
            include = pin.get("include", [])
            require(all(relative(x) and "dojo" not in x.lower() for x in include), "invalid sparse paths")
            git(stage, "sparse-checkout", "set", "--no-cone", "--", "*.cairo", "Scarb.toml",
                "Scarb.lock", ".tool-versions", ".scarb-version", *("/" + x for x in include),
                "!**/*dojo*/**", "!**/*Dojo*/**")
        git(stage, "checkout", "--quiet", "--detach", "FETCH_HEAD")
        shutil.rmtree(stage / ".git")
        validate(stage, pin)
        stage.rename(root)


def mirrors(work):
    """A process-local URL map for two disappeared origins. Retain each locked object."""
    work.mkdir(parents=True, exist_ok=True)
    config = work / "gitconfig"
    lines = []
    for name, (repo, commits) in MIRRORS.items():
        dest = work / (name + ".git")
        if not dest.exists():
            dest.mkdir()
            git(dest, "init", "--bare", "--quiet")
        for commit in commits:
            ref = f"refs/heads/pin-{commit[:12]}"
            if not (dest / ref).is_file():
                git(dest, "fetch", "--quiet", "--no-tags", f"https://github.com/{repo}.git", f"{commit}:{ref}")
            require(git(dest, "rev-parse", ref + "^{commit}") == commit, "mirror object mismatch")
        git(dest, "symbolic-ref", "HEAD", ref)
        if name == "oracle-extension":
            git(dest, "update-ref", "refs/tags/v1.1.0", commits[0])
        for owner in ("EkuboProtocol", "ekuboprotocol"):
            for suffix in (".git", ""):
                lines.extend([f'[url "{dest.as_uri()}"]', f"\tinsteadOf = https://github.com/{owner}/{name}{suffix}"])
    config.write_text("\n".join(lines) + "\n")
    return config


def adapt(dest, manifest, build):
    """Apply only the recorded dependency and allowlist changes to a private copy."""
    main = dest / manifest
    lock = main.with_suffix(".lock")
    for edit in build.get("edits", []):
        if edit == "audited":
            for path in dest.rglob("Scarb.toml"):
                text = path.read_text()
                updated = re.sub(r'(?m)^(\s*allowed-libfuncs-list\.name\s*=\s*)"experimental"', r'\1"audited"', text)
                if text != updated:
                    path.write_text(updated)
            continue
        text = main.read_text()
        if edit == "locked-revisions":
            pins = {r["name"]: r.get("source", "").split("#")[-1]
                    for r in tomllib.loads(lock.read_text())["package"]}

            def resolve(match):
                rev = pins[match[1]]
                require(re.fullmatch("[0-9a-f]{40}", rev), "missing lock revision")
                return match[1] + match[2] + 'rev = "' + rev + '"'

            text = re.sub(r'(?m)^(\w+)(\s*=.*)commit = "([a-f0-9]+)"', resolve, text)
        elif edit == "exact-openzeppelin":
            text = re.sub(r'(?m)^(openzeppelin_\w+\s*=\s*")2\.0\.0"', r'\1=2.0.0"', text)
        elif edit == "game-revisions":
            for name, rev in PINS.items():
                text = text.replace(f'{name}.git", branch = "main"', f'{name}.git", rev = "{rev}"')
        else:
            raise ValueError(f"unknown edit {edit}")
        main.write_text(text)
    if "lock" in build:
        lock.write_bytes((HERE / "locks" / (build["lock"] + ".lock")).read_bytes())
    check_deps(dest)
    return main.parent


def workspace(args, key, project, tag, build, profile):
    version = build["scarb"]
    scarb = args.toolchains / version / "bin" / "scarb"
    require(scarb.is_file(), f"missing toolchain at {scarb}")
    root = args.work / "runs" / tag / key
    root.mkdir(parents=True, exist_ok=True)
    dest = root / "copy"
    mark = root / f"{profile}.complete"
    if mark.exists():
        print("already built", key, tag, profile)
        return
    base = args.work / "src" / project["repo"].replace("/", "__")
    # Never build an arbitrary, already-edited workspace. The two profiles
    # can share a target directory, but all initial source files must agree.
    with tempfile.TemporaryDirectory(dir=root) as scratch:
        fresh = Path(scratch) / "snapshot"
        shutil.copytree(base, fresh)
        adapt(fresh, project["manifest"], build)
        if not dest.exists():
            fresh.rename(dest)
        else:
            require(dest.is_dir() and not dest.is_symlink(), f"unexpected workspace {dest}")
            for f in fresh.rglob("*"):
                if f.is_file():
                    prev = dest / f.relative_to(fresh)
                    require(not prev.is_symlink() and prev.read_bytes() == f.read_bytes(), f"workspace drift {prev}")
    cwd = (dest / project["manifest"]).parent
    check_deps(dest)
    env = {k: os.environ[k] for k in ("HOME", "PATH", "DEVELOPER_DIR", "TMPDIR", "LANG", "USER",
                                      "LOGNAME", "SHELL", "RUSTUP_HOME", "CARGO_HOME") if k in os.environ}
    env.update(PATH=f"{scarb.parent}{os.pathsep}{env['PATH']}", SCARB_CACHE=str(args.work / "cache" / version),
               GIT_TERMINAL_PROMPT="0", CARGO_BUILD_JOBS="1", RAYON_NUM_THREADS="1", NO_COLOR="1")
    if key.endswith(("ticket-master", "vesu-v1-periphery", "vesu-v2-periphery", "vesu-v1.1")):
        env["GIT_CONFIG_GLOBAL"] = str(mirrors(args.work / "mirrors"))
    actual = subprocess.check_output([scarb, "--version"], env=env, text=True).splitlines()[0].split()
    require(actual[:2] == ["scarb", version], f"Scarb version mismatch at {scarb}")
    args0 = [scarb, *(["--release"] if profile == "release" else []), "build", "--workspace"]
    if build.get("ignore_version"):
        args0.append("--ignore-cairo-version")
    log = root / f"{profile}.log"
    print("building", key, tag, profile, flush=True)
    with log.open("w") as stream:
        proc = subprocess.run(args0, cwd=cwd, env=env, stdin=subprocess.DEVNULL, stdout=stream,
                              stderr=subprocess.STDOUT, timeout=3600)
    check_deps(dest)
    require(proc.returncode == 0, f"failed to build {key}, see {log}")
    found = list(dest.glob(f"**/target/{profile}/*.contract_class.json"))
    require(len(found) == build[profile], f"output count changed for {key}, see {log}")
    mark.write_text(f"{version}\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("fetch", "validate", "build"))
    parser.add_argument("--work", type=Path, required=True)
    parser.add_argument("--project", help="one exact project key from sources.json")
    parser.add_argument("--toolchains", type=Path, help="directory of VERSION/bin/scarb installations")
    parser.add_argument("--build", choices=("stock", "pinned", "current", "compatible", "ported"))
    parser.add_argument("--profile", choices=("dev", "release"))
    args = parser.parse_args()
    args.work = args.work.resolve()
    if args.mode == "build":
        if not args.toolchains:
            parser.error("build requires --toolchains")
        args.toolchains = args.toolchains.resolve()
    sources, *_ = load()
    projects = sources["projects"]
    if args.project and args.project not in projects:
        parser.error("unknown project")
    for repo, pin in sources["repositories"].items():
        if args.project and projects[args.project]["repo"] != repo:
            continue
        root = args.work / "src" / repo.replace("/", "__")
        if args.mode == "fetch":
            fetch(root, repo, pin)
        else:
            validate(root, pin)
    if args.mode != "build":
        return
    selected = 0
    for key, p in projects.items():
        if args.project and args.project != key:
            continue
        for tag, build in p["builds"].items():
            if args.build and tag != args.build:
                continue
            for profile in ("dev", "release"):
                if profile in build and (not args.profile or args.profile == profile):
                    workspace(args, key, p, tag, build, profile)
                    selected += 1
    require(selected, "no successful original builds selected")


if __name__ == "__main__":
    main()
