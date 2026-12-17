"""Structure lint: the canonical layout, dependency rules and trust-base hygiene.

Checks (each failure names the rule it breaks):

  layout       every canonical path exists; docs-owned paths are enforced once docs/ exists
  deps-lean    spec/ requires nothing; checker/ requires only ../spec; imports stay in bounds
  deps-impl    hs/ and rs/ never reference checker internals; only the oracle side links upstream
  trust        no sorry/admit/axiom/native_decide/implemented_by/extern/unsafe in spec/ or
               checker/ outside tools/lean_allowlist.txt (empty)
  libfuncs     libfuncs/ is data: index.json matches the directories, each with valid
               libfunc.toml, cost.json and lower_bound.json
  manifests    conformance/corpus/MANIFEST.sha256 matches the files; every program is pinned
  cost-tables  every weight carries a status and a source; tables carry provenance
  vendoring    no upstream source is copied into the repository
  python       every Makefile python3 invocation runs isolated (-I)

Usage: python3 -I tools/lint_structure.py
"""

from __future__ import annotations

import json
import os
import re
import sys
import tomllib
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import REPO, sha256_file  # noqa: E402

CORE = [
    "README.md",
    "Makefile",
    "spec/lakefile.toml",
    "spec/lean-toolchain",
    "spec/HairyCairoSpec.lean",
    "spec/HairyCairoSpec/Casm",
    "spec/HairyCairoSpec/Sierra",
    "spec/HairyCairoSpec/Core",
    "spec/HairyCairoSpec/Cost",
    "spec/HairyCairoSpec/Refine",
    "checker/lakefile.toml",
    "checker/lean-toolchain",
    "checker/Main.lean",
    "libfuncs/index.json",
    "libfuncs/README.md",
    "hs/cabal.project",
    "rs/Cargo.toml",
    "rs/Cargo.lock",
    "rs/rustfmt.toml",
    "rs/clippy.toml",
    "conformance/README.md",
    "conformance/corpus/MANIFEST.sha256",
    "conformance/corpus/PROVENANCE.json",
    "conformance/forgeries/README.md",
    "bench/README.md",
    "bench/programs",
    "bench/cost-tables",
    "bench/results",
    "tools/lint_structure.py",
    "tools/lean_allowlist.txt",
]
DOC_CHAPTERS = [
    "00-overview", "01-compat", "02-trust-base", "03-pipeline-and-IRs", "04-certificates",
    "05-lean-spec", "06-cost-model", "07-optimiser", "08-two-implementations",
    "09-conformance-and-forgeries", "10-benchmarks", "11-layout-and-dependency-rules",
    "12-coding-standards", "13-roadmap", "14-risks",
]
DOCS_OWNED = ["SPEC.md", "REQUIREMENTS.md", "docs/adr"] + [f"docs/spec/{c}.md" for c in DOC_CHAPTERS]
HS_PACKAGES = ["hc-core", "hc-sierra", "hc-casm", "hc-compile", "hc-cert", "hc-opt", "hc-front", "hc-cli"]
RS_CRATES = ["hc-core", "hc-sierra", "hc-casm", "hc-oracle", "hc-conform", "hc-bench", "hc-cli"]
# Crates that may link the upstream compiler. Everything else is hairy-cairo's own code.
RS_ORACLE_SIDE = {"hc-oracle", "hc-conform", "hc-bench"}
BANNED_LEAN = re.compile(r"\b(sorry|admit|axiom|native_decide|implemented_by|extern|unsafe)\b")
SPEC_IMPORTS = re.compile(r"^(HairyCairoSpec(\.|$)|Init(\.|$)|Std(\.|$))")
CHECKER_IMPORTS = re.compile(r"^(HairyCairoSpec(\.|$)|HairyCairoChecker(\.|$)|Init(\.|$)|Std(\.|$)|Lean\.Data\.)")
# Mentioning the checker in prose is fine; linking or reaching into it is not.
CHECKER_INTERNALS = re.compile(r"HairyCairoChecker|\.\./checker|checker/\.lake|checker/HairyCairo")
LIBFUNC_STATUSES = {"unimplemented", "reproduced", "certified", "improved"}
PINNED = ["program.cairo", "program.sierra.json", "program.sierra", "program.casm.json", "run.json"]
SKIP_DIRS = {".git", ".lake", "target", "dist-newstyle", "__pycache__"}

errors: list[str] = []


def fail(rule: str, message: str) -> None:
    errors.append(f"[{rule}] {message}")


def walk(root: Path):
    """Every file and directory under `root`, pruning build output and VCS directories."""
    for directory, subdirs, names in os.walk(root):
        subdirs[:] = sorted(d for d in subdirs if d not in SKIP_DIRS)
        for name in sorted(subdirs + names):
            yield Path(directory) / name


def files(root: Path, suffix: str):
    return (p for p in walk(root) if p.is_file() and p.name.endswith(suffix))


def strip_lean_comments(text: str) -> str:
    """Removes nested block comments and line comments (strings are not special-cased)."""
    out, depth, i = [], 0, 0
    while i < len(text):
        if text.startswith("/-", i):
            depth, i = depth + 1, i + 2
        elif depth and text.startswith("-/", i):
            depth, i = depth - 1, i + 2
        elif not depth and text.startswith("--", i):
            while i < len(text) and text[i] != "\n":
                i += 1
        else:
            if not depth:
                out.append(text[i])
            i += 1
    return "".join(out)


def check_layout() -> None:
    for rel in CORE:
        if not (REPO / rel).exists():
            fail("layout", f"missing {rel}")
    if (REPO / "docs").exists() or (REPO / "SPEC.md").exists():
        for rel in DOCS_OWNED:
            if not (REPO / rel).exists():
                fail("layout", f"missing {rel}")
    else:
        print("note: docs/, SPEC.md and REQUIREMENTS.md not present yet; enforced once docs/ exists")
    for package in HS_PACKAGES:
        cabal = REPO / "hs" / package / f"{package}.cabal"
        if not cabal.is_file():
            fail("layout", f"missing {cabal.relative_to(REPO)}")
        elif "test-suite" not in cabal.read_text():
            fail("layout", f"{package} has no test-suite")
    for crate in RS_CRATES:
        if not (REPO / "rs" / crate / "Cargo.toml").is_file():
            fail("layout", f"missing rs/{crate}/Cargo.toml")
    project = (REPO / "hs" / "cabal.project").read_text()
    listed = re.findall(r"^\s+(hc-[a-z-]+)\s*$", project, re.MULTILINE)
    if sorted(listed) != sorted(HS_PACKAGES):
        fail("layout", f"hs/cabal.project packages {listed} != {HS_PACKAGES}")
    members = tomllib.loads((REPO / "rs" / "Cargo.toml").read_text())["workspace"]["members"]
    if sorted(members) != sorted(RS_CRATES):
        fail("layout", f"rs workspace members {members} != {RS_CRATES}")


def check_lean_deps() -> None:
    spec = tomllib.loads((REPO / "spec" / "lakefile.toml").read_text())
    if spec.get("require"):
        fail("deps-lean", "spec/ must not require any package")
    checker = tomllib.loads((REPO / "checker" / "lakefile.toml").read_text())
    requires = checker.get("require", [])
    if [(r.get("name"), r.get("path")) for r in requires] != [("HairyCairoSpec", "../spec")]:
        fail("deps-lean", f"checker/ must require exactly HairyCairoSpec at ../spec, found {requires}")
    for root, allowed in (("spec", SPEC_IMPORTS), ("checker", CHECKER_IMPORTS)):
        for path in files(REPO / root, ".lean"):
            for module in re.findall(r"^import\s+(\S+)", path.read_text(), re.MULTILINE):
                if not allowed.match(module):
                    fail("deps-lean", f"{path.relative_to(REPO)} imports {module}")
    toolchains = {(REPO / p / "lean-toolchain").read_text().strip() for p in ("spec", "checker")}
    if len(toolchains) != 1:
        fail("deps-lean", f"spec/ and checker/ pin different toolchains: {toolchains}")


def check_impl_deps() -> None:
    for root in ("hs", "rs"):
        for suffix in (".hs", ".rs", ".cabal", ".toml", ".project"):
            for path in files(REPO / root, suffix):
                text = path.read_text()
                if CHECKER_INTERNALS.search(text):
                    fail("deps-impl", f"{path.relative_to(REPO)} references checker internals")
    for crate in RS_CRATES:
        manifest = tomllib.loads((REPO / "rs" / crate / "Cargo.toml").read_text())
        deps = set(manifest.get("dependencies", {})) | set(manifest.get("dev-dependencies", {}))
        upstream = {d for d in deps if d.startswith("cairo-lang-") or d == "hc-oracle"}
        if upstream and crate not in RS_ORACLE_SIDE:
            fail("deps-impl", f"rs/{crate} depends on {sorted(upstream)}; only {sorted(RS_ORACLE_SIDE)} may")


def check_trust() -> None:
    allowlist = {
        line.strip()
        for line in (REPO / "tools" / "lean_allowlist.txt").read_text().splitlines()
        if line.strip() and not line.startswith("#")
    }
    for root in ("spec", "checker"):
        for path in files(REPO / root, ".lean"):
            rel = str(path.relative_to(REPO))
            code = strip_lean_comments(path.read_text())
            for number, line in enumerate(code.splitlines(), 1):
                for match in BANNED_LEAN.finditer(line):
                    key = f"{rel}:{match.group(1)}"
                    if key not in allowlist:
                        fail("trust", f"{rel}:{number}: `{match.group(1)}` (not in tools/lean_allowlist.txt)")


def check_libfuncs() -> None:
    root = REPO / "libfuncs"
    index = json.loads((root / "index.json").read_text())
    ids = index.get("ids", [])
    dirs = sorted(p.name for p in root.iterdir() if p.is_dir())
    if sorted(ids) != dirs:
        missing, extra = sorted(set(ids) - set(dirs)), sorted(set(dirs) - set(ids))
        fail("libfuncs", f"index.json and directories differ: missing {missing[:5]}, extra {extra[:5]}")
    if index.get("count") != len(ids):
        fail("libfuncs", "index.json count does not match its ids")
    for name in dirs:
        directory = root / name
        present = sorted(p.name for p in directory.iterdir())
        if present != ["cost.json", "libfunc.toml", "lower_bound.json"]:
            fail("libfuncs", f"{name}: expected exactly libfunc.toml, cost.json, lower_bound.json; found {present}")
            continue
        meta = tomllib.loads((directory / "libfunc.toml").read_text())
        if meta.get("id") != name:
            fail("libfuncs", f"{name}: id {meta.get('id')!r} does not match the directory")
        if meta.get("status") not in LIBFUNC_STATUSES:
            fail("libfuncs", f"{name}: bad status {meta.get('status')!r}")
        if meta.get("status") in {"certified", "improved"} and not meta.get("lean_module"):
            fail("libfuncs", f"{name}: status {meta['status']} requires lean_module")
        for data in ("cost.json", "lower_bound.json"):
            value = json.loads((directory / data).read_text())
            if "status" not in value:
                fail("libfuncs", f"{name}/{data}: missing status")
    for path in root.rglob("*"):
        if path.is_file() and path.suffix not in {".toml", ".json", ".md"}:
            fail("libfuncs", f"{path.relative_to(REPO)}: libfuncs/ holds data only")


def check_manifests() -> None:
    corpus = REPO / "conformance" / "corpus"
    listed: dict[str, str] = {}
    for line in (corpus / "MANIFEST.sha256").read_text().splitlines():
        digest, _, rel = line.partition("  ")
        listed[rel] = digest
    programs = sorted(p.name for p in corpus.iterdir() if (p / "program.cairo").is_file())
    if len(programs) < 10:
        fail("manifests", f"corpus has {len(programs)} programs; at least 10 required")
    expected = {f"{p}/{f}" for p in programs for f in PINNED}
    if set(listed) != expected:
        fail("manifests", f"MANIFEST.sha256 entries differ from pinned files: {sorted(set(listed) ^ expected)[:5]}")
    for rel, digest in listed.items():
        path = corpus / rel
        if path.is_file() and sha256_file(path) != digest:
            fail("manifests", f"{rel}: sha256 mismatch")


def check_cost_tables() -> None:
    tables = sorted((REPO / "bench" / "cost-tables").glob("*.json"))
    if not tables:
        fail("cost-tables", "no cost tables")
    for path in tables:
        table = json.loads(path.read_text())
        if "provenance" not in table:
            fail("cost-tables", f"{path.name}: missing provenance")
        weights = [("step", table.get("step")), ("memory_hole", table.get("memory_hole"))]
        weights += list(table.get("builtins", {}).items())
        for name, weight in weights:
            if not isinstance(weight, dict) or weight.get("status") not in {"CALIBRATED", "UNCALIBRATED"}:
                fail("cost-tables", f"{path.name}: {name} lacks a CALIBRATED/UNCALIBRATED status")
            elif not weight.get("source"):
                fail("cost-tables", f"{path.name}: {name} lacks a source")


def check_vendoring() -> None:
    if any(p.name == "corelib" and p.is_dir() for p in walk(REPO)):
        fail("vendoring", "a corelib/ directory is inside the repository; it belongs in the cache")
    for path in files(REPO / "rs", ".rs"):
        if "starkware-libs/cairo" in path.read_text() and "corelib.rs" not in path.name:
            fail("vendoring", f"{path.relative_to(REPO)} looks copied from upstream")


def check_python() -> None:
    for number, line in enumerate((REPO / "Makefile").read_text().splitlines(), 1):
        if re.search(r"\bpython3\b(?! -I)", line) and not line.lstrip().startswith("#"):
            fail("python", f"Makefile:{number}: python3 must run with -I")


def main() -> int:
    for check in (check_layout, check_lean_deps, check_impl_deps, check_trust, check_libfuncs,
                  check_manifests, check_cost_tables, check_vendoring, check_python):
        try:
            check()
        except (OSError, KeyError, ValueError) as error:
            fail(check.__name__.removeprefix("check_"), f"could not run: {error}")
    for error in errors:
        print(error, file=sys.stderr)
    print(f"lint_structure: {len(errors)} problem(s)")
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main())
