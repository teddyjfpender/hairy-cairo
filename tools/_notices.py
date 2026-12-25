"""Collect the licences of everything that is linked into the programs of the download.

The names and versions come from the build itself: `cargo metadata` and the plan of cabal. The texts
come from the source packages, the toolchains and `LICENSES/`. A part without a licence text, or
with a licence that nobody has looked at, is an error.
"""

from __future__ import annotations

import json
import os
from pathlib import Path
import re
import subprocess

from _common import REPO

# Licences that allow the distribution of a program under the terms in THIRD_PARTY.md. Read the
# text of another licence before you add it here.
KNOWN = {"0BSD", "Apache-2.0", "BSD-2-Clause", "BSD-3-Clause", "BSL-1.0", "ISC", "MIT", "MPL-2.0",
         "Unicode-3.0", "Unlicense", "Zlib"}
TEXT_NAMES = re.compile(r"licen[cs]e|copying|copyright|notice", re.I)


def output(*args, cwd) -> str:
    return subprocess.run([str(a) for a in args], cwd=cwd, check=True, capture_output=True, text=True).stdout


def allowed(expression: str) -> bool:
    """Each part of an AND needs one alternative that is known. Old packages write / for OR."""
    parts = re.sub(r"[()]", "", expression).split(" AND ")
    return all(any(name.strip() in KNOWN for name in re.split(r" OR |/", part)) for part in parts)


def texts(directory: Path) -> list[str]:
    files = [p for p in sorted(directory.rglob("*")) if p.is_file()
             and TEXT_NAMES.search(p.relative_to(directory).parts[0]) and p.suffix not in (".rs", ".hs")]
    return [p.read_text(encoding="utf-8", errors="replace") for p in files]


def stored(name: str, expression: str) -> list[str]:
    """The text in LICENSES/ for a package that has none: its own file, or the text of its licence."""
    for candidate in [name, *re.split(r" OR | AND |/", re.sub(r"[()]", "", expression))]:
        path = REPO / "LICENSES" / f"{candidate.strip()}.txt"
        if path.is_file():
            return [path.read_text(encoding="utf-8")]
    return []


def listing(title: str, packages: list[tuple[str, str, str, list[str]]]) -> str:
    """One line for each (name, licence, source, texts), and each different text once."""
    numbers: dict[str, int] = {}
    shown, users, lines = [], [], []
    for name, licence, source, found in sorted(packages):
        if not found:
            raise ValueError(f"{name} ({licence}) has no licence text. Add LICENSES/{name.split()[0]}.txt")
        used = []
        for text in found:
            key = " ".join(text.split())
            if key not in numbers:
                numbers[key] = len(numbers) + 1
                shown.append(text)
                users.append([])
            users[numbers[key] - 1].append(name)
            used.append(numbers[key])
        lines.append(f"{name} | {licence} | {source} | {', '.join(map(str, used))}")
    out = [title, "", "Name and version | licence | source code | number of the licence text below", "", *lines]
    for number, (text, names) in enumerate(zip(shown, users), 1):
        out += ["", "=" * 80, f"Text {number}, for {', '.join(names)}", "=" * 80, "", text.strip()]
    return "\n".join(out) + "\n"


def crates(programs: dict[str, Path]) -> str:
    """The crates in the given Rust programs. Each program names the manifest that builds it."""
    host = re.search(r"^host: (\S+)", output("rustc", "-vV", cwd=REPO / "rs"), re.M)[1]
    linked = {}
    for program, manifest in programs.items():
        data = json.loads(output("cargo", "metadata", "--offline", "--locked", "--format-version", "1",
                                 "--filter-platform", host, "--manifest-path", manifest, cwd=REPO / "rs"))
        packages = {p["id"]: p for p in data["packages"]}
        nodes = {n["id"]: n for n in data["resolve"]["nodes"]}
        todo, seen = [i for i, p in packages.items() if p["name"] == program], set()
        if len(todo) != 1:
            raise ValueError(f"{manifest} has no package {program}")
        while todo:
            if (current := todo.pop()) in seen:
                continue
            seen.add(current)
            todo += [d["pkg"] for d in nodes[current]["deps"] if any(k["kind"] is None for k in d["dep_kinds"])]
        linked.update({i: packages[i] for i in seen if packages[i]["source"]})
    rows = []
    for package in linked.values():
        name, directory = package["name"], Path(package["manifest_path"]).parent
        licence, found = package["license"], texts(directory)
        if licence is None:
            # The crates of the Cairo compiler name a file and no licence.
            if not found or "Apache License" not in found[0] or "Version 2.0" not in found[0]:
                raise ValueError(f"the crate {name} does not say which licence it has")
            licence = "Apache-2.0"
        if not allowed(licence):
            raise ValueError(f"nobody has looked at the licence of the crate {name}: {licence}")
        rows.append((f"{name} {package['version']}", licence,
                     f"https://crates.io/crates/{name}/{package['version']}", found or stored(name, licence)))
    return listing("Rust crates in hc, hc-oracle and o2-run", rows)


def haskell(programs: set[str], env: dict[str, str]) -> str:
    """The Haskell packages in the given programs, without the libraries of GHC."""
    hs = REPO / "hs"
    units = {u["id"]: u for u in json.loads((hs / "dist-newstyle/cache/plan.json").read_text())["install-plan"]}
    todo, seen = [i for i, u in units.items() if u.get("component-name") in {f"exe:{p}" for p in programs}], set()
    if len(todo) != len(programs):
        raise ValueError(f"the plan of cabal does not have the programs {sorted(programs)}")
    while todo:
        if (current := todo.pop()) in seen:
            continue
        seen.add(current)
        unit = units[current]
        todo += [d for part in (unit, *unit.get("components", {}).values()) for d in part.get("depends", [])]
    with_compiler = subprocess.run(["cabal", "path", "-v0", "--store-dir"], cwd=hs, env=env, check=True,
                                   capture_output=True, text=True).stdout.strip()
    store = next(Path(with_compiler).glob("ghc-9.6.6*"))
    own_texts = (REPO / "LICENSES/ghc-9.6.6.txt").read_text(encoding="utf-8")
    rows = []
    for unit in (units[i] for i in seen):
        name, version = unit["pkg-name"], unit["pkg-version"]
        if unit["type"] == "pre-existing":
            if f"\n==== {name} {version} ====\n" not in own_texts:
                raise ValueError(f"LICENSES/ghc-9.6.6.txt has no text for {name} {version}")
        elif unit.get("pkg-src", {}).get("type") != "local":
            config = (store / "package.db" / f"{unit['id']}.conf").read_text(encoding="utf-8")
            licence = re.search(r"^license:\s*(\S.*)$", config, re.M)[1]
            if not allowed(licence):
                raise ValueError(f"nobody has looked at the licence of the package {name}: {licence}")
            rows.append((f"{name} {version}", licence, f"https://hackage.haskell.org/package/{name}-{version}",
                         texts_below(store / unit["id"] / "share/doc") or stored(name, licence)))
    return listing("Haskell packages in hc-hs and hc-opt. LICENSES/ghc-9.6.6.txt has the libraries of GHC.", rows)


def texts_below(directory: Path) -> list[str]:
    return [p.read_text(encoding="utf-8", errors="replace") for p in sorted(directory.rglob("*"))
            if p.is_file() and TEXT_NAMES.search(p.name)]


def lean() -> tuple[Path, str]:
    """The directory of the Lean release, and the licences that it ships."""
    prefix = Path(output("lean", "--print-prefix", cwd=REPO / "checker").strip())
    return prefix, "".join((prefix / name).read_text(encoding="utf-8") + "\n" for name in ("LICENSE", "LICENSES"))


def rust_library() -> bytes:
    sysroot = Path(output("rustc", "--print", "sysroot", cwd=REPO / "rs").strip())
    return (sysroot / "share/doc/rust/COPYRIGHT-library.html").read_bytes()


def cargo_home() -> Path:
    return Path(os.environ.get("CARGO_HOME") or Path.home() / ".cargo")
