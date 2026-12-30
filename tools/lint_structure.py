"""Structure lint: the canonical layout, dependency rules and trust-base hygiene.

Checks (each failure names the rule it breaks):

  layout       every canonical path exists; docs-owned paths are enforced once docs/ exists
  deps-lean    spec/ requires nothing; checker/ requires only ../spec; imports stay in bounds
  deps-impl    hs/ and rs/ never reference checker internals; only the oracle side links upstream
  trust        no sorry/admit/axiom/native_decide/implemented_by/extern/unsafe/opaque/partial def/
               csimp/skipKernelTC/ofReduceBool in spec/ or checker/ outside
               tools/lean-allowlist.txt (empty); while REQ-SND-1 (`check_sound`) is unproved, the
               README must say the trust base is a target
  libfuncs     libfuncs/ is data: index.json matches the directories, each with valid
               libfunc.toml, cost.json and lower_bound.json
  manifests    conformance/corpus/MANIFEST.sha256 matches the files; every program is pinned;
               the corpus holds at least MIN_CORPUS programs
  forgeries    every Sierra->CASM forgery recipe names a known class and obligation, a corpus
               case, and that case's pinned Sierra and CASM digests; at least MIN_RECIPES exist
  cost-tables  every weight carries a status and a source; tables carry provenance
  vendoring    no upstream source is copied into the repository
  python       every Makefile python3 invocation runs isolated (-I)
  partial      only `make quick` may run a part of a test script, and no other rule depends on it
  tracked      no tracked file is build output, larger than 20 MB or a compiled program, and none
               contains a path below a home directory or a temporary directory

Usage: python3 -I tools/lint_structure.py
"""

from __future__ import annotations

from functools import cache
import json
import os
import re
import subprocess
import sys
import tomllib
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import REPO, UPSTREAM_VERSION, sha256_file  # noqa: E402

CORE = [
    "README.md",
    "Makefile",
    "spec/lakefile.toml",
    "spec/lean-toolchain",
    "spec/HairyCairoSpec.lean",
    "spec/HairyCairoSpec/Felt.lean",
    "spec/README.md",
    "spec/HairyCairoSpec/Casm",
    "spec/HairyCairoSpec/Sierra",
    "spec/HairyCairoSpec/Core",
    "spec/HairyCairoSpec/Cost",
    "spec/HairyCairoSpec/Refine",
    "checker/lakefile.toml",
    "checker/lean-toolchain",
    "checker/HairyCairoChecker.lean",
    "checker/HairyCairoChecker",
    "checker/Main.lean",
    "checker/README.md",
    "checker/test/accept",
    "checker/test/reject",
    "libfuncs/index.json",
    "libfuncs/README.md",
    "hs/cabal.project",
    "hs/cabal.project.freeze",
    "bench/o1/runner/Cargo.lock",
    "bench/o2/runner/Cargo.lock",
    "bench/host/runner/Cargo.lock",
    "rs/Cargo.toml",
    "rs/Cargo.lock",
    "rs/rustfmt.toml",
    "rs/clippy.toml",
    "rs/rust-toolchain.toml",
    "conformance/README.md",
    "conformance/corpus",
    "conformance/profiles/2.22.0/MANIFEST.sha256",
    "conformance/profiles/2.22.0/PROVENANCE.json",
    "conformance/sierra/retained",
    "conformance/forgeries/README.md",
    "conformance/forgeries/encoding",
    "conformance/forgeries/envelope",
    "conformance/forgeries/sierra-casm",
    "bench/README.md",
    "bench/programs",
    "bench/cost-tables",
    "bench/results",
    "tools/lint_structure.py",
    "tools/axiom_audit.lean",
    "tools/run_checker_tests.py",
    "tools/check_type_sizes.py",
    "tools/gen_libfuncs.py",
    "tools/fetch_corelib.py",
    "tools/check_corelib.py",
    "tools/lean-allowlist.txt",
    "tools/README.md",
]
# Top-level entries the canonical tree allows (11 §11.1); `build/` is ignored build output.
TOP_LEVEL = {
    "README.md", "CONTRIBUTING.md", "CHANGELOG.md", "LICENSE", "LICENSES", "THIRD_PARTY.md", "SPEC.md", "REQUIREMENTS.md", "REQUIREMENTS.addendum.md", "Makefile", ".gitignore", ".git", "build",
    "docs", "spec", "checker", "libfuncs", "hs", "rs", "conformance", "bench", "tools",
}
IGNORED_TOP_LEVEL = {".DS_Store"}
DOC_CHAPTERS = [
    "00-overview", "01-compat", "02-trust-base", "03-pipeline-and-IRs", "04-certificates",
    "05-lean-spec", "06-cost-model", "07-optimiser", "08-two-implementations",
    "09-conformance-and-forgeries", "10-benchmarks", "11-layout-and-dependency-rules",
    "12-coding-standards", "13-roadmap", "14-risks", "15-front-end",
]
DOCS_OWNED = ["CONTRIBUTING.md", "CHANGELOG.md", "docs/README.md", "SPEC.md", "REQUIREMENTS.md", "docs/adr/README.md", "docs/adr/0000-template.md"] + [f"docs/spec/{c}.md" for c in DOC_CHAPTERS]
HS_PACKAGES = ["hc-core", "hc-sierra", "hc-casm", "hc-compile", "hc-cert", "hc-opt", "hc-front", "hc-cli"]
RS_CRATES = ["hc-core", "hc-sierra", "hc-casm", "hc-compile", "hc-oracle", "hc-conform", "hc-bench", "hc-cli"]
# DEP-9: the packages each Haskell package may depend on (a DAG; 11 §11.3).
HS_ALLOWED = {
    "hc-core": set(),
    "hc-sierra": {"hc-core"},
    "hc-casm": {"hc-core"},
    "hc-compile": {"hc-core", "hc-sierra", "hc-casm"},
    "hc-cert": {"hc-core", "hc-sierra", "hc-casm", "hc-compile"},
    "hc-opt": {"hc-core", "hc-sierra", "hc-casm", "hc-compile"},
    "hc-front": {"hc-core", "hc-sierra"},
    "hc-cli": {"hc-core", "hc-sierra", "hc-casm", "hc-compile", "hc-cert", "hc-opt", "hc-front"},
}
# DEP-10: the crates each Rust crate may depend on. Production crates (hc-core, hc-sierra,
# hc-casm, hc-compile, hc-cli) never reach hc-oracle or the upstream test runner (DEP-6).
# hc-compile (the production Sierra->CASM compiler, M1 rs track) sits where hs/hc-compile sits
# in the Haskell graph (DEP-9).
RS_ALLOWED = {
    "hc-core": set(),
    "hc-sierra": {"hc-core"},
    "hc-casm": {"hc-core"},
    "hc-compile": {"hc-core", "hc-sierra", "hc-casm"},
    "hc-cli": {"hc-core", "hc-sierra", "hc-casm", "hc-compile"},
    "runner": set(),
    "hc-oracle": {"hc-core"},
    "hc-conform": {"hc-core", "hc-sierra", "hc-casm", "hc-compile", "hc-oracle"},
    "hc-bench": {"hc-core", "hc-sierra", "hc-casm", "hc-compile", "hc-oracle"},
}
# A production crate may never link either upstream consumer.
RS_UPSTREAM_LINKERS = {("rs", "hc-oracle")}
RS_WORKSPACES = {
    "rs": (RS_CRATES, UPSTREAM_VERSION),
}
# DEP-7: text that marks a file as copied from upstream cairo-lang.
UPSTREAM_MARKERS = re.compile(r"Copyright\s+(\(c\)\s+)?StarkWare|Licensed under the Apache License")
# Anything that lets a definition or proof bypass the kernel (review finding M1-9 added the last
# five: `opaque` hides a body, `partial def` is an opaque constant, `@[csimp]` swaps code,
# `debug.skipKernelTC` skips the kernel, `ofReduceBool` trusts the compiler).
BANNED_LEAN = re.compile(
    r"\b(sorry|admit|axiom|native_decide|implemented_by|extern|unsafe|opaque|partial def|csimp"
    r"|skipKernelTC|ofReduceBool)\b"
)
SPEC_IMPORTS = re.compile(r"^(HairyCairoSpec(\.|$)|Init(\.|$)|Std(\.|$))")
CHECKER_IMPORTS = re.compile(r"^(HairyCairoSpec(\.|$)|HairyCairoChecker(\.|$)|Init(\.|$)|Std(\.|$)|Lean\.Data\.)")
# Mentioning the checker in prose is fine; linking or reaching into it is not.
CHECKER_INTERNALS = re.compile(r"HairyCairoChecker|\.\./checker|checker/\.lake|checker/HairyCairo")
LIBFUNC_STATUSES = {"unimplemented", "reproduced", "certified", "improved"}
DICTIONARY_SCOPES = {
    "felt252_dict_new": "external_arena",
    "felt252_dict_entry_get": "external_dictionary",
    "felt252_dict_entry_finalize": "external_dictionary",
    "felt252_dict_squash": "external_squash",
}
PROOF_SCOPES = {
    *DICTIONARY_SCOPES.values(), "deferred", "external_system", "external_air", "allocation",
    "gas_metadata", "runtime_table", "runtime_return", "external_debug", "external_random", "external_cheatcode",
    "external_rc96", "comparison_token", "external_circuit",
}
MIN_CORPUS = 40
MIN_RECIPES = 200
# Forgery classes and the obligations that must reject them (docs/spec/09 §9.3, 04 §4.3).
FORGERY_CLASSES = {"F-HINT", "F-INSTANCE", "F-AP", "F-STACK", "F-GAS", "F-BRANCH", "F-RELOC",
                   "F-ENCODE", "F-REFS", "F-ENTRY", "F-BIND", "F-COST", "F-CERT"}
OBLIGATION = re.compile(r"^OBL-(GLUE|LF)-[A-Z]+$")
RECIPE_FORMAT = "hc-forgery/sierra-casm/v1"
PINNED = ["program.cairo", "program.sierra.json", "program.sierra", "program.casm.json", "run.json"]
SKIP_DIRS = {".git", ".lake", "target", "dist-newstyle", "__pycache__"}
# The other checks skip build directories. This one reads the list of git, so that it sees a build
# directory that somebody added.
BUILD_OUTPUT = re.compile(
    r"(^|/)(target|build|dist-newstyle|\.lake|__pycache__|node_modules|\.venv)/"
    r"|\.(o|a|so|dylib|rlib|rmeta|hi|dyn_o|dyn_hi|olean|ilean|pyc|exe|dll|wasm|jar|class)$"
)
# The first bytes of programs for Linux and macOS, with 64 and 32 bits, and of WebAssembly.
COMPILED = (b"\x7fELF", b"\xcf\xfa\xed\xfe", b"\xce\xfa\xed\xfe", b"\xca\xfe\xba\xbe", b"\0asm", b"!<arch>\n")
MAX_TRACKED = 20 * 10**6
# Absolute paths below a home directory or a temporary directory. A relative path such as a/tmp/b, a
# URL and a placeholder such as $WORK/tmp are no matches. A letter may stand before the path if it ends a
# compiler flag such as -I, an escape such as \n or %20, or a colour code. JSON may write \/ for a slash, a URL
# %2F, and some tools write a whole path with - for each slash.
PRIVATE_PATH = re.compile(
    rb"(?:(?<![\w.})~\\-])|(?<=[^\w-]-[A-Z])|(?<=\A-[A-Z])|(?<=-isystem)|(?<=-iquote)|(?<=\\[nrt])|(?<=%[0-9A-F]{2})"
    rb"|(?<=\[[Km])|(?<=[\[;]\dm)|(?<=[\[;]\d\dm)|(?<=[\[;]\d\d\dm))"
    rb"(?:\\?/|%2F)(?:(?:Users|home)(?:\\?/|%2F)[\w.-]+"
    rb"|(?:private(?:\\?/|%2F))?(?:tmp|var(?:\\?/|%2F)folders|var(?:\\?/|%2F)tmp)(?:\\?/|%2F)[\w.-])"
    rb"|[A-Za-z]:\\{1,2}Users\\|(?<!\w)-Users-\w+-"
)
# Every match has one of these words, and starts at most this many bytes before it (%2Fprivate%2Fvar%2F).
# test_lint_structure.py compares the search below with a plain search.
PRIVATE_WORDS, PRIVATE_LEAD = (b"Users", b"home", b"tmp", b"folders"), 19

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


COMMENT_START, COMMENT_EDGE = re.compile(r"/-|--"), re.compile(r"/-|-/")


def strip_lean_comments(text: str) -> str:
    """Removes nested block comments and line comments (strings are not special-cased)."""
    out, depth, i = [], 0, 0
    while found := (COMMENT_EDGE if depth else COMMENT_START).search(text, i):
        if not depth:
            out.append(text[i:found.start()])
        if found[0] == "--":
            i = text.find("\n", found.end())
            if i < 0:
                return "".join(out)
            continue
        depth, i = depth + (1 if found[0] == "/-" else -1), found.end()
    if not depth:
        out.append(text[i:])
    return "".join(out)


@cache
def lean_code(path: Path) -> str:
    """A Lean file without its comments. Two checks read all of them."""
    return strip_lean_comments(path.read_text())


def check_layout() -> None:
    for rel in CORE + DOCS_OWNED:
        if not (REPO / rel).exists():
            fail("LAYOUT", f"missing {rel}")
    for entry in sorted(p.name for p in REPO.iterdir()):
        if entry not in TOP_LEVEL | IGNORED_TOP_LEVEL:
            fail("LAYOUT", f"top-level entry {entry} is not in the canonical tree (11 §11.1)")
    for package in HS_PACKAGES:
        cabal = REPO / "hs" / package / f"{package}.cabal"
        if not cabal.is_file():
            fail("LAYOUT", f"missing {cabal.relative_to(REPO)}")
        elif "test-suite" not in cabal.read_text():
            fail("LAYOUT", f"{package} has no test-suite")
    project = (REPO / "hs" / "cabal.project").read_text()
    listed = re.findall(r"^\s+(hc-[a-z-]+)\s*$", project, re.MULTILINE)
    if sorted(listed) != sorted(HS_PACKAGES):
        fail("LAYOUT", f"hs/cabal.project packages {listed} != {HS_PACKAGES}")
    for root, (crates, _) in RS_WORKSPACES.items():
        for crate in crates:
            if not (REPO / root / crate / "Cargo.toml").is_file():
                fail("LAYOUT", f"missing {root}/{crate}/Cargo.toml")
        members = tomllib.loads((REPO / root / "Cargo.toml").read_text())["workspace"]["members"]
        if sorted(members) != sorted(crates):
            fail("LAYOUT", f"{root} workspace members {members} != {crates}")


def check_lean_deps() -> None:
    spec = tomllib.loads((REPO / "spec" / "lakefile.toml").read_text())
    if spec.get("require"):
        fail("DEP-1", "spec/ must not require any package")
    checker = tomllib.loads((REPO / "checker" / "lakefile.toml").read_text())
    requires = checker.get("require", [])
    if [(r.get("name"), r.get("path")) for r in requires] != [("HairyCairoSpec", "../spec")]:
        fail("DEP-2", f"checker/ must require exactly HairyCairoSpec at ../spec, found {requires}")
    for root, rule, allowed in (("spec", "DEP-1", SPEC_IMPORTS), ("checker", "DEP-2", CHECKER_IMPORTS)):
        for path in files(REPO / root, ".lean"):
            for module in re.findall(r"^import\s+(\S+)", path.read_text(), re.MULTILINE):
                if not allowed.match(module):
                    fail(rule, f"{path.relative_to(REPO)} imports {module}")
    toolchains = {(REPO / p / "lean-toolchain").read_text().strip() for p in ("spec", "checker")}
    if len(toolchains) != 1:
        fail("DEP-2", f"spec/ and checker/ pin different toolchains: {toolchains}")


# ADR 0047 specifies these two public receipt fields. Require both exact
# labels in the decoder and continue rejecting every other reference.
LIR_RECEIPT_LABELS = (
    '"theorem": "HairyCairoChecker.LirSierra.backward",',
    '"composition": "HairyCairoChecker.LirSierra.check_sound_typed",',
)


# Public wire identities are data. Keep each exact spelling local to
# its consumer, including the quotes and declaration around the name.
PUBLIC_LABELS = {
    "rs/hc-cli/src/lir.rs": LIR_RECEIPT_LABELS,
    "rs/hc-cli/src/certify/cairo.rs": ('const THEOREM: &str = "HairyCairoChecker.V1.Contract.follows";',),
}


def check_impl_deps() -> None:
    for root in ("hs", "rs"):
        for suffix in (".hs", ".rs", ".cabal", ".toml", ".project"):
            for path in files(REPO / root, suffix):
                text = path.read_text()
                for label in PUBLIC_LABELS.get(path.relative_to(REPO).as_posix(), ()):
                    if text.count(label) != 1:
                        fail("DEP-3", f"expected a single public receipt field {label}")
                    text = text.replace(label, "", 1)
                if CHECKER_INTERNALS.search(text):
                    fail("DEP-3", f"{path.relative_to(REPO)} references checker internals")


def check_upstream_pin() -> None:
    for root, (crates, release) in RS_WORKSPACES.items():
        workspace = tomllib.loads((REPO / root / "Cargo.toml").read_text())
        deps = workspace["workspace"]["dependencies"]
        for name, spec in deps.items():
            if name.startswith("cairo-lang-"):
                version = spec if isinstance(spec, str) else spec.get("version")
                if version != f"={release}":
                    fail("DEP-6", f"{root} pins {name} at {version!r}, expected ={release}")
        # Check transitive versions too. A mixed lockfile can silently
        # mislabel the compiler, cost tables and the selected corelib.
        locked = tomllib.loads((REPO / root / "Cargo.lock").read_text())["package"]
        for package in locked:
            name, version = package["name"], package["version"]
            # The lexer token crate has its own semver line.
            expected = "1.0.0" if name == "cairo-lang-primitive-token" else release
            if name.startswith("cairo-lang-") and version != expected:
                fail("DEP-6", f"{root}/Cargo.lock contains {name} {version}, expected {expected}")
        for crate in crates:
            upstream = {d for d in crate_deps(root, crate) if d.startswith("cairo-lang-")}
            if upstream and (root, crate) not in RS_UPSTREAM_LINKERS:
                fail("DEP-6", f"{root}/{crate} links {sorted(upstream)}, only the oracle and test runner may")
            if (root, crate) in RS_UPSTREAM_LINKERS:
                declared = tomllib.loads((REPO / root / crate / "Cargo.toml").read_text())["dependencies"]
                for dep in upstream:
                    if dep not in deps or not isinstance(declared[dep], dict) or not declared[dep].get("workspace"):
                        fail("DEP-6", f"{root}/{crate} must inherit the pinned {dep} from the workspace")


def crate_deps(root: str, crate: str) -> set[str]:
    manifest = tomllib.loads((REPO / root / crate / "Cargo.toml").read_text())
    return set(manifest.get("dependencies", {})) | set(manifest.get("dev-dependencies", {}))


def cabal_deps(package: str) -> set[str]:
    """hc-* packages named in any build-depends field (sublibraries count as their package)."""
    text = (REPO / "hs" / package / f"{package}.cabal").read_text()
    deps: set[str] = set()
    for field in re.finditer(r"build-depends:(.*?)(?=^\s*[a-z-]+:|^\S|\Z)", text, re.DOTALL | re.MULTILINE):
        deps |= set(re.findall(r"\b(hc-[a-z]+(?:-[a-z]+)*)(?::[a-z-]+)?\b", field.group(1)))
    return deps - {package}


def check_package_graphs() -> None:
    for package in HS_PACKAGES:
        extra = cabal_deps(package) - HS_ALLOWED[package]
        if extra:
            fail("DEP-9", f"hs/{package} depends on {sorted(extra)}; allowed {sorted(HS_ALLOWED[package])}")
    for root, (crates, _) in RS_WORKSPACES.items():
        for crate in crates:
            extra = {d for d in crate_deps(root, crate) if d.startswith("hc-")} - RS_ALLOWED[crate]
            if extra:
                fail("DEP-10", f"{root}/{crate} depends on {sorted(extra)}, allowed {sorted(RS_ALLOWED[crate])}")


TRUST_TARGET = "the trust-base claim is a target, not yet a fact"
CHECK_SOUND = re.compile(r"^\s*theorem\s+(\S+\.)?check_sound\b", re.MULTILINE)


def check_trust_claim() -> None:
    """REQ-SND-1: until `check_sound` is proved, the README must not present the trust base as
    established (review finding M1-6/M1-9)."""
    proved = any(CHECK_SOUND.search(lean_code(p))
                 for root in ("spec", "checker") for p in files(REPO / root, ".lean"))
    stated = TRUST_TARGET in (REPO / "README.md").read_text()
    if not proved and not stated:
        fail("REQ-SND-1", f"check_sound is not proved, so README.md must say \"{TRUST_TARGET}\"")
    if proved and stated:
        fail("REQ-SND-1", "check_sound is proved: update README.md's trust-base status")


def check_trust() -> None:
    allowlist = {
        line.strip()
        for line in (REPO / "tools" / "lean-allowlist.txt").read_text().splitlines()
        if line.strip() and not line.startswith("#")
    }
    for root in ("spec", "checker"):
        for path in files(REPO / root, ".lean"):
            rel = str(path.relative_to(REPO))
            code = lean_code(path)
            for number, line in enumerate(code.splitlines(), 1):
                for match in BANNED_LEAN.finditer(line):
                    key = f"{rel}:{match.group(1)}"
                    if key not in allowlist:
                        fail("DEP-5", f"{rel}:{number}: `{match.group(1)}` (not in tools/lean-allowlist.txt)")


OPERATIONS = "operations.sierra-ops"


def check_libfuncs() -> None:
    root = REPO / "libfuncs"
    index = json.loads((root / "index.json").read_text())
    ids = index.get("ids", [])
    dirs = sorted(p.name for p in root.iterdir() if p.is_dir())
    if sorted(ids) != dirs:
        missing, extra = sorted(set(ids) - set(dirs)), sorted(set(dirs) - set(ids))
        fail("DEP-4", f"index.json and directories differ: missing {missing[:5]}, extra {extra[:5]}")
    if index.get("count") != len(ids):
        fail("DEP-4", "index.json count does not match its ids")
    for name in dirs:
        directory = root / name
        present = sorted(p.name for p in directory.iterdir())
        if present != ["cost.json", "libfunc.toml", "lower_bound.json"]:
            fail("DEP-4", f"{name}: expected exactly libfunc.toml, cost.json, lower_bound.json; found {present}")
            continue
        meta = tomllib.loads((directory / "libfunc.toml").read_text())
        if meta.get("id") != name:
            fail("DEP-4", f"{name}: id {meta.get('id')!r} does not match the directory")
        if meta.get("status") not in LIBFUNC_STATUSES:
            fail("DEP-4", f"{name}: bad status {meta.get('status')!r}")
        if meta.get("status") in {"certified", "improved"} and not meta.get("lean_module"):
            fail("DEP-4", f"{name}: status {meta['status']} requires lean_module")
        if "proof_scope" in meta and meta["proof_scope"] not in PROOF_SCOPES:
            fail("DEP-4", f"{name}: unknown proof scope {meta['proof_scope']!r}")
        if (name.endswith("_syscall") and meta.get("status") in {"certified", "improved"}
                and meta.get("proof_scope") != "external_system"):
            fail("DEP-4", f"{name}: syscall records require an external System contract")
        if (name == "cheatcode" and meta.get("status") in {"certified", "improved"}
                and meta.get("proof_scope") != "external_cheatcode"):
            fail("DEP-4", f"{name}: test host requests require an explicit cheatcode contract")
        if (name in ("print", "trace") and meta.get("status") in {"certified", "improved"}
                and meta.get("proof_scope") != "external_debug"):
            fail("DEP-4", f"{name}: debug host outputs require a separate scope")
        if (name in DICTIONARY_SCOPES and meta.get("status") in {"certified", "improved"}
                and meta.get("proof_scope") != DICTIONARY_SCOPES[name]):
            fail("DEP-4", f"{name}: missing dictionary contract scope")
        for data in ("cost.json", "lower_bound.json"):
            value = json.loads((directory / data).read_text())
            if "status" not in value:
                fail("DEP-4", f"{name}/{data}: missing status")
    # The shared operation descriptions (ADR 0055) are the only other data file.
    if not (root / OPERATIONS).is_file():
        fail("DEP-4", f"libfuncs/{OPERATIONS} is missing")
    for path in root.rglob("*"):
        if path.is_file() and path != root / OPERATIONS and path.suffix not in {".toml", ".json", ".md"}:
            fail("DEP-4", f"{path.relative_to(REPO)}: libfuncs/ holds data only")


def check_manifests() -> None:
    corpus = REPO / "conformance" / "corpus"
    listed: dict[str, str] = {}
    for line in (REPO / "conformance/profiles/2.22.0/MANIFEST.sha256").read_text().splitlines():
        digest, _, rel = line.partition("  ")
        listed[rel] = digest
    programs = sorted(p.name for p in corpus.iterdir() if (p / "program.cairo").is_file())
    if len(programs) < MIN_CORPUS:
        fail("MANIFEST", f"corpus has {len(programs)} programs; at least {MIN_CORPUS} required")
    expected = {f"{p}/{f}" for p in programs for f in PINNED}
    if set(listed) != expected:
        fail("MANIFEST", f"MANIFEST.sha256 entries differ from pinned files: {sorted(set(listed) ^ expected)[:5]}")
    for rel, digest in listed.items():
        path = corpus / rel
        if path.is_file() and sha256_file(path) != digest:
            fail("MANIFEST", f"{rel}: sha256 mismatch")


def check_forgeries() -> None:
    # The recipes derive from the pinned 2.22.0 corpus.
    check_recipes(REPO / "conformance" / "forgeries" / "sierra-casm",
                  REPO / "conformance" / "profiles" / "2.22.0" / "MANIFEST.sha256")


def check_recipes(folder: Path, manifest: Path) -> None:
    pinned: dict[str, str] = {}
    for line in manifest.read_text().splitlines():
        digest, _, rel = line.partition("  ")
        pinned[rel] = digest
    recipes = sorted(folder.rglob("*.json"))
    if len(recipes) < MIN_RECIPES:
        fail("FORGERIES", f"{len(recipes)} Sierra->CASM recipes in {folder.name}; at least {MIN_RECIPES} required")
    for path in recipes:
        rel = path.relative_to(REPO)
        recipe = json.loads(path.read_text())
        if recipe.get("format") != RECIPE_FORMAT:
            fail("FORGERIES", f"{rel}: format {recipe.get('format')!r} is not {RECIPE_FORMAT}")
            continue
        if recipe.get("class") not in FORGERY_CLASSES or path.parent.name != recipe["class"].lower():
            fail("FORGERIES", f"{rel}: class {recipe.get('class')!r} unknown or in the wrong directory")
        if not OBLIGATION.match(str(recipe.get("reject"))):
            fail("FORGERIES", f"{rel}: reject {recipe.get('reject')!r} is not an obligation id")
        case, base = recipe.get("case"), recipe.get("base_sha256", {})
        for kind, file in (("sierra", "program.sierra.json"), ("casm", "program.casm.json")):
            if pinned.get(f"{case}/{file}") != base.get(kind):
                fail("FORGERIES", f"{rel}: base {kind} digest does not match corpus {case}/{file}")
        if not recipe.get("edits"):
            fail("FORGERIES", f"{rel}: no edits")


def check_cost_tables() -> None:
    tables = sorted((REPO / "bench" / "cost-tables").glob("*.json"))
    if not tables:
        fail("COST-TABLE", "no cost tables")
    for path in tables:
        table = json.loads(path.read_text())
        if "provenance" not in table:
            fail("COST-TABLE", f"{path.name}: missing provenance")
        weights = [("step", table.get("step")), ("memory_hole", table.get("memory_hole"))]
        weights += list(table.get("builtins", {}).items())
        for name, weight in weights:
            if not isinstance(weight, dict) or weight.get("status") not in {"CALIBRATED", "UNCALIBRATED"}:
                fail("COST-TABLE", f"{path.name}: {name} lacks a CALIBRATED/UNCALIBRATED status")
            elif not weight.get("source"):
                fail("COST-TABLE", f"{path.name}: {name} lacks a source")


def check_vendoring() -> None:
    this = Path(__file__).resolve()
    for path in walk(REPO):
        if path.name == "corelib" and path.is_dir():
            fail("DEP-7", "a corelib/ directory is inside the repository; it belongs in the cache")
        if path.suffix in {".rs", ".cairo", ".hs", ".lean", ".py"} and path.is_file() and path != this:
            text = path.read_text(errors="replace")
            # Every match has one of these words, and a file without them needs no slow search.
            if ("StarkWare" in text or "Apache License" in text) and UPSTREAM_MARKERS.search(text):
                fail("DEP-7", f"{path.relative_to(REPO)} carries an upstream copyright or license header")
    for path in files(REPO / "rs", ".rs"):
        if "starkware-libs/cairo" in path.read_text() and "corelib.rs" not in path.name:
            fail("DEP-7", f"{path.relative_to(REPO)} looks copied from upstream")


def check_submodules() -> None:
    if (REPO / ".gitmodules").exists():
        fail("DEP-8", ".gitmodules exists; git submodules are not allowed")


def check_python() -> None:
    for number, line in enumerate((REPO / "Makefile").read_text().splitlines(), 1):
        if re.search(r"\bpython3\b(?! -I)", line) and not line.lstrip().startswith("#"):
            fail("PYTHON", f"Makefile:{number}: python3 must run with -I")


def partial_runs(makefile: str) -> list[str]:
    """Rules of a Makefile, other than `quick`, that run or need a partial test (tools/_groups.py, tools/quick.py)."""
    problems, target = [], ""
    for number, line in enumerate(makefile.replace("\\\n", "  ").splitlines(), 1):
        if line.startswith("#"):
            continue
        if not line.startswith("\t") and (rule := re.match(r"([^:=#]+):(?!=)(.*)", line)):
            target = rule[1].strip()
            if "quick" in rule[2].split() and target != ".PHONY":
                problems.append(f"{target} depends on quick, which runs only some tests")
        if target != "quick" and re.search(r"--only(?![\w-])|\bquick\.py\b|\$\(MAKE\).* quick\b", line):
            problems.append(f"{target or 'line ' + str(number)} runs only a part of a test: {line.strip()}")
    return problems


def check_partial() -> None:
    for problem in partial_runs((REPO / "Makefile").read_text()):
        fail("PARTIAL", problem)


def private_path(data: bytes) -> re.Match | None:
    """The same as `PRIVATE_PATH.search(data)`, but it looks only near the words that a match must have."""
    starts = set()
    for word in PRIVATE_WORDS:
        at = data.find(word)
        while at >= 0:
            starts.update(range(max(0, at - PRIVATE_LEAD), at + 1))
            at = data.find(word, at + 1)
    return next(filter(None, (PRIVATE_PATH.match(data, start) for start in sorted(starts))), None)


def tracked_problems(root: Path) -> list[str]:
    """What must never be published: build output, very large files and private paths."""
    listed = subprocess.run(["git", "ls-files", "-z"], cwd=root, capture_output=True, check=True).stdout
    names = [os.fsdecode(name) for name in listed.split(b"\0") if name]
    if not names:
        raise ValueError("git lists no files")
    problems = []
    for name in names:
        path = root / name
        if BUILD_OUTPUT.search(name):
            problems.append(f"{name} is build output")
        elif path.is_symlink():
            if PRIVATE_PATH.search(os.fsencode(os.readlink(path))):
                problems.append(f"{name} links to a private path")
        elif not path.is_file():
            continue  # Deleted in the working tree.
        elif path.stat().st_size > MAX_TRACKED:
            problems.append(f"{name} has {path.stat().st_size} bytes, the limit is {MAX_TRACKED}")
        else:
            data = path.read_bytes()
            if data.startswith(COMPILED):
                problems.append(f"{name} is a compiled program")
            if found := private_path(data):
                line = data.count(b"\n", 0, found.start()) + 1
                problems.append(f"{name}:{line} contains the private path {found[0].decode()}")
    return problems


def check_tracked() -> None:
    for problem in tracked_problems(REPO):
        fail("TRACKED", problem)


def main() -> int:
    for check in (check_layout, check_lean_deps, check_impl_deps, check_trust, check_trust_claim,
                  check_libfuncs,
                  check_upstream_pin, check_package_graphs, check_vendoring, check_submodules,
                  check_manifests, check_forgeries, check_cost_tables, check_python, check_partial, check_tracked):
        try:
            check()
        except (OSError, KeyError, ValueError) as error:
            fail(check.__name__.removeprefix("check_").upper(), f"could not run: {error}")
    for error in errors:
        print(error, file=sys.stderr)
    print(f"lint_structure: {len(errors)} problem(s)")
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main())
