"""Check INV-SYN-1 through INV-SYN-4 and the pinned Cairo crate loader.

Usage: python3 -I tools/check_syntax.py rs/target/release/hc-parse-dump PATH_TO_HC_SYNTAX

The pinned compiler's local test inputs are read from Cargo's cache only for the
duration of the check. No upstream source or generated dumps are committed.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from typing import Iterable, Iterator

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import REPO, UPSTREAM_VERSION, upstream_crate  # noqa: E402

BINARY = ". * / % + - & ^ | == != <= >= < > && || .. ..= = *= /= %= += -=".split()


def source_crate(name: str, target: str) -> Path:
    return upstream_crate(name) if target == UPSTREAM_VERSION else upstream_crate(name, target)


def parser_cases(target: str) -> Iterator[tuple[str, str]]:
    """Extract the cairo_code sections used by the pinned parser's own tests."""
    crate = source_crate("cairo-lang-parser", target)
    fixtures = crate / "src" / "parser_test_data"
    pattern = re.compile(r"^//! > cairo_code\n(.*?)(?=^//! > |\Z)", re.MULTILINE | re.DOTALL)
    for file in sorted(fixtures.rglob("*")):
        if not file.is_file() or file.suffix == ".cairo":
            continue
        contents = file.read_text(encoding="utf-8")
        for section in pattern.finditer(contents):
            code = section.group(1).rstrip("\n")
            if code.startswith(">>> file: "):
                code = (crate / code.removeprefix(">>> file: ")).read_text(encoding="utf-8")
            line = contents.count("\n", 0, section.start()) + 2
            yield f"{file.relative_to(fixtures)}:{line}", code


def pipeline_cases(target: str) -> Iterator[tuple[str, str]]:
    """Distinct inline sources from the other compiler stages in Cargo.lock."""
    pattern = re.compile(
        r"^//! > (cairo_code|module_code|function_code|expr_code|function_body)\n"
        r"(.*?)(?=^//! > |\Z)", re.MULTILINE | re.DOTALL,
    )
    seen: set[str] = set()
    for name in ("semantic", "lowering", "sierra-generator", "plugins", "runner", "starknet"):
        root = source_crate("cairo-lang-" + name, target) / "src"
        for file in sorted(root.rglob("*")):
            if not file.is_file() or not any("test" in p for p in file.relative_to(root).parts[:-1]):
                continue
            if file.suffix in {".rs", ".cairo", ".json", ".bin"}:
                continue
            contents = file.read_text(encoding="utf-8")
            for match in pattern.finditer(contents):
                section, code = match.groups()
                code = code.rstrip("\n")
                # Some fixtures point outside the published crate.
                if not code.strip() or code.startswith(">>> file: "):
                    continue
                if section in {"expr_code", "function_body"}:
                    code = "fn probe() {\n" + code + "\n}"
                if code in seen:
                    continue
                seen.add(code)
                line = contents.count("\n", 0, match.start()) + 2
                yield f"{name}/{file.relative_to(root)}:{line}", code


def mutation_cases(cases: Iterable[tuple[str, str]]) -> Iterator[tuple[str, str]]:
    """Exercise recovery boundaries. The oracle decides which edits are legal."""
    fragments = (" ", "\n", "a", "_", "0x__", "@", "*", "%", "/", "+", "=", ":", ">", "--",
                 "::", ";", "{}", "[", "]", "{", "}", ",", ".", "..", "(x)", "'str'", "x::",
                 "<T>", ":T", "?", "fn ", "struct ", "pub ", "#", "$", "||", "&", "|", "~",
                 "!", "true", "(const)", "_u8", "..=", "::<>", "in", "return", '"q"')
    seen: set[str] = set()
    for name, source in cases:
        digest = hashlib.sha256(source.encode("utf-8")).digest()
        for offset in (0, 8):
            position = int.from_bytes(digest[offset:offset + 4], "big") % len(source)
            removed = digest[offset + 4] % 5
            token = fragments[digest[offset + 5] % len(fragments)]
            changed = source[:position] + token + source[position + removed:]
            if changed != source and changed not in seen:
                seen.add(changed)
                yield f"{name} at character {position}, replacing {removed} with {token!r}", changed


def operator_cases() -> Iterator[tuple[str, str]]:
    """Pairwise precedence, associativity, consecutive comparisons and postfix operators."""
    for left, right in itertools.product(BINARY, repeat=2):
        expr = f"a {left} b {right} c"
        yield expr, "fn f() { " + expr + " }"
    for prefix, right in itertools.product(["-", "@", "*", "!", "~", "&", "&&"], BINARY):
        expr = f"{prefix}a.b()[i]? {right} c"
        yield expr, "fn f() { " + expr + " }"


def materialize(work: Path, cases: Iterable[tuple[str, str]]) -> dict[Path, str]:
    paths = {}
    for i, (name, code) in enumerate(cases):
        file = work / f"case-{i}.cairo"
        file.write_text(code, encoding="utf-8")
        paths[file] = name
    return paths


def invoke(program: Path, *args: str | Path) -> bytes:
    result = subprocess.run([program, *args], capture_output=True, check=False)
    if result.returncode:
        diagnostic = result.stderr.decode(errors="replace").strip().replace("\n", " ")
        raise RuntimeError(f"{program.name} exited {result.returncode}: {diagnostic}")
    return result.stdout


def batch(program: Path, files: Iterable[Path], *options: str) -> list[bytes]:
    paths = list(files)
    records = []
    for i in range(0, len(paths), 128):
        block = paths[i:i + 128]
        data = invoke(program, *options, "--batch", *block)
        rows = data.removesuffix(b"\n").split(b"\n")
        if len(rows) != len(block) or any(row != b"!" and not row.startswith(b"(SyntaxFile") for row in rows):
            raise RuntimeError(f"{program.name} returned invalid batch records")
        records.extend(rows)
    return records


def compare(name: str, files: dict[Path, str], oracle: Path, native: Path, target: str, positive_only: bool) -> bool:
    if not files:
        raise RuntimeError(f"no test inputs in {name}")
    expected = batch(oracle, files)
    actual = batch(native, files, "--target-cairo", target)
    failed = 0
    for label, reference, parsed in zip(files.values(), expected, actual, strict=True):
        if positive_only and reference == b"!":
            print(f"[INV-SYN-3] {label}: pinned oracle rejects positive input", file=sys.stderr)
        elif parsed == reference:
            continue
        elif b"!" in (parsed, reference):
            verdict = "rejected" if parsed == b"!" else "accepted"
            print(f"[INV-SYN-3] {label}: native parser {verdict} against oracle", file=sys.stderr)
        else:
            at = len(os.path.commonprefix([reference, parsed]))
            excerpt = slice(max(0, at - 35), at + 65)
            print(f"[INV-SYN-4] {label}: dump differs at byte {at}, "
                  f"upstream {reference[excerpt]!r}, native {parsed[excerpt]!r}", file=sys.stderr)
        failed += 1
    rejected = expected.count(b"!")
    print(f"{name}: {len(files) - failed}/{len(files)} agreed "
          f"({len(files) - rejected} accepted, {rejected} rejected by oracle)")
    return failed == 0


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("oracle", type=Path, help="hc-parse-dump")
    parser.add_argument("native", type=Path, help="hc-syntax")
    parser.add_argument("--target-cairo", choices=("2.19.6", "2.22.0"), default=UPSTREAM_VERSION,
                        help="Cairo grammar matching the supplied hc-parse-dump")
    parser.add_argument("--corelib", type=Path)
    parser.add_argument("--corpus", type=Path, default=REPO / "conformance" / "corpus")
    args = parser.parse_args()
    target = args.target_cairo
    cache = Path.home() / ".cache" / "hairy-cairo" / f"cairo-{target}" / "corelib" / "src"
    core = (args.corelib or Path(os.environ.get("HC_CORELIB", cache))).resolve()
    corpus_files = {p: p.parent.name for p in sorted(args.corpus.glob("*/program.cairo"))}
    core_files = {p: str(p.relative_to(core)) for p in sorted(core.rglob("*.cairo"))}
    ok = compare("corpus", corpus_files, args.oracle, args.native, target, True)
    ok &= compare("corelib", core_files, args.oracle, args.native, target, True)
    paths = invoke(args.native, "--target-cairo", target, "--crate", core)
    loaded = {Path(p).resolve() for p in paths.decode().splitlines()}
    if loaded != set(core_files):
        for p in sorted(loaded.symmetric_difference(core_files)):
            print(f"[FE-SYN-6] {p}: crate loader and corelib source set differ", file=sys.stderr)
        ok = False
    else:
        print(f"crate loader: {len(loaded)} distinct corelib files")
    with tempfile.TemporaryDirectory(prefix="hc-syntax-") as tmp:
        pipeline = list(pipeline_cases(target))
        for title, cases in (
            ("upstream parser fixtures", parser_cases(target)),
            ("other compiler stages", pipeline),
            ("mutated compiler fixtures", mutation_cases(pipeline)),
            ("operator pairs", operator_cases()),
        ):
            ok &= compare(title, materialize(Path(tmp), cases), args.oracle, args.native, target, False)
    if ok:
        print("INV-SYN-1..4 passed (UTF-8 ranges, AST roundtrip, acceptance and canonical dumps)")
    return 0 if ok else 1


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, RuntimeError) as exc:
        sys.exit(f"[INV-SYN-3] {exc}")
