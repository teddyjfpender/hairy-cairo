"""Differential ByteArray checks for both native CLIs, gas modes and corelib paths.

Run python3 -I tools/check_bytearrays.py --oracle HC_ORACLE --hs HC_HS --rust HC.
The Rust CLI deliberately delegates its native frontend to the selected hc-hs.
The independent Cairo oracle compiles the same inputs and runs all Sierra programs.
The two backends must match the oracle's CASM and metered gas metadata on
the native Sierra. The oracle reports VM steps in both modes.
"""

from __future__ import annotations

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import textwrap
from typing import Iterator

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import UPSTREAM_VERSION  # noqa: E402
from check_projects import invoke  # noqa: E402
from check_sierra import casm  # noqa: E402
from fetch_corelib import RELEASES  # noqa: E402


@dataclass(frozen=True)
class Sample:
    values: tuple[int, ...]
    args: tuple[int, ...] = ()
    status: str = "success"


@dataclass(frozen=True, kw_only=True)
class ModeSample(Sample):
    """Same arguments in both modes with one exact expected outcome per mode."""
    unmetered_status: str
    unmetered_values: tuple[int, ...]


@dataclass(frozen=True)
class Case:
    name: str
    source: str
    samples: tuple[Sample, ...] = ()  # No samples denotes a semantic rejection.


@dataclass(frozen=True)
class ProjectCase(Case):
    edition: str = "2024_07"


def packed(raw: bytes) -> tuple[int, ...]:
    """Canonical ByteArray Serde, retaining leading, trailing and embedded zeros."""
    n, remainder = divmod(len(raw), 31)
    words = (int.from_bytes(raw[i:i + 31], "big") for i in range(0, n * 31, 31))
    return n, *words, int.from_bytes(raw[n * 31:], "big"), remainder


def cases() -> Iterator[Case]:
    # The three source reproducers in docs/milestones/completeness-baseline.md.
    yield Case("word", """
        fn main() -> u8 {
            let mut text: ByteArray = "";
            text.append_word_rev('abc', 3);
            text.at(0).unwrap()
        }
    """, (Sample((99,)),))
    yield Case("iter", """
        fn main() -> u32 {
            let text: ByteArray = "abc";
            let mut sum = 0_u32;
            for b in text { sum += b.into(); };
            sum
        }
    """, (Sample((294,)),))
    yield Case("collect", """
        fn main() -> u32 {
            let a = array![10_u8, 12];
            let text: ByteArray = a.into_iter().collect();
            text.len()
        }
    """, (Sample((2,)),))

    # Return the whole serialized byte sequence through the VM panic channel.
    # A checksum or only checking the first and last bytes can miss a reversal.
    prefix = b"abcdefghijklmnopqrstuvwxyz123"
    samples = []
    for size in (0, 1, 2, 3, 15, 16, 17, 30, 31, 32):
        raw = bytes((37 * i) % 256 for i in range(size))
        samples.append(Sample(packed(prefix + raw[::-1]), (int.from_bytes(raw, "big"), size), "panic"))
    samples.append(Sample((int.from_bytes(b"n_bytes too big", "big"),), (0, 33), "panic"))
    yield Case("word_boundaries", """
        fn main(word: felt252, len: usize) {
            let mut text: ByteArray = "PREFIX";
            ByteArrayTrait::append_word_rev(ref text, word: word, len: len);
            let mut words: Array<felt252> = array![];
            text.serialize(ref words);
            panic(words)
        }
    """.replace("PREFIX", prefix.decode()), tuple(samples))

    yield Case("iter_exhaustion", """
        fn main() -> (u8, u8, u8, u8) {
            let text: ByteArray = "a";
            let mut iter: core::byte_array::ByteArrayIter = IntoIterator::into_iter(text);
            let first = iter.next().unwrap();
            let again = Iterator::next(ref iter).unwrap_or(17);
            let empty: ByteArray = "";
            let mut other = empty.into_iter();
            (first, again, iter.next().unwrap_or(19), other.next().unwrap_or(23))
        }
    """, (Sample((97, 17, 19, 23)),))
    yield Case("iter_clone", """
        fn main() -> (u8, u8, u8, usize) {
            let text: ByteArray = "abcdefghijklmnopqrstuvwxyz0123456789";
            let mut a = text.into_iter();
            let first = a.nth(29).unwrap();
            let mut b = a.clone();
            (first, a.next().unwrap(), b.nth(1).unwrap(), a.count())
        }
    """, (Sample((51, 52, 53, 5)),))

    sample = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789"
    yield Case("iter_roundtrip", """
        fn main(extra: u8) {
            let mut input: ByteArray = "SAMPLE";
            input.append_byte(extra);
            let output = input.into_iter().collect::<ByteArray>();
            let mut words: Array<felt252> = array![];
            output.serialize(ref words);
            panic(words)
        }
    """.replace("SAMPLE", sample.decode()),
        tuple(Sample(packed(sample + bytes([byte])), (byte,), "panic") for byte in (0, 255)))
    yield Case("collect_context", """
        fn build(bytes: Array<u8>) -> ByteArray {
            bytes.into_iter().map(|b| b + 1).take(2).collect()
        }
        fn main() -> (u8, u8, usize, usize) {
            let text = build(array![0, 9, 255]);
            let empty: Array<u8> = array![];
            let other: ByteArray = empty.into_iter().collect();
            let values: Array<u8> = array![1_u8, 2, 3].into_iter().collect();
            (text[0], text[1], other.len(), values.len())
        }
    """, (Sample((1, 10, 0, 3)),))
    yield Case("collect_trait", """
        fn main() -> (u8, u8) {
            let one: ByteArray = FromIterator::from_iter(array![9_u8, 17]);
            let two = FromIterator::<ByteArray, u8>::from_iter(one);
            (two[0], two[1])
        }
    """, (Sample((9, 17)),))
    yield Case("collect_named", """
        fn main() -> (u8, u8) {
            let one = FromIterator::<T: ByteArray, A: u8>::from_iter::<I: Array<u8>>(
                iter: array![33_u8, 246],
            );
            let two = one.into_iter().collect::<B: ByteArray>();
            (two[0], two[1])
        }
    """, (Sample((33, 246)),))
    yield Case("collect_generic", """
        fn build<T, +FromIterator<T, u8>>(input: Array<u8>) -> T {
            input.into_iter().collect()
        }
        fn main() -> (u8, u8) {
            let text = build::<ByteArray>(array![49, 71]);
            let array = build::<Array<u8>>(array![89, 251]);
            (text[0], *array.at(1))
        }
    """, (Sample((49, 251)),))
    yield Case("reverse_complete", """
        fn main() {
            let text: ByteArray = "SAMPLE";
            let mut words: Array<felt252> = array![];
            text.rev().serialize(ref words);
            panic(words)
        }
    """.replace("SAMPLE", sample.decode()), (Sample(packed(sample[::-1]), status="panic"),))

    # The standalone compiler selects the legacy visibility rules. Keep
    # the same source in a modern package to exercise the real restriction.
    cursor = 'fn main() { let t: ByteArray = ""; let _ = t.into_iter().inner; }'
    yield Case("private_cursor_standalone", cursor, (Sample(()),))
    yield ProjectCase("private_cursor_legacy", cursor, (Sample(()),), "2023_10")
    yield ProjectCase("reject_private_cursor_modern", cursor)

    for name, body in (
        ("immutable", 'let t: ByteArray = ""; t.append_word_rev(1, 1);'),
        ("length_type", 'let mut t: ByteArray = ""; t.append_word_rev(1, 1_u64);'),
        ("word_type", 'let mut t: ByteArray = ""; t.append_word_rev(1_u8, 1);'),
        ("word_label", 'let mut t: ByteArray = ""; t.append_word_rev(value: 1, len: 1);'),
        ("missing_ref", 'let t: ByteArray = ""; ByteArrayTrait::append_word_rev(t, 1, 1);'),
        ("moved", 'let t: ByteArray = "a"; let _ = t.into_iter().count(); let _ = t.len();'),
        ("collect_type", 'let _: ByteArray = array![5_u16].into_iter().collect();'),
        ("collect_snapshot", 'let _: ByteArray = array![1_u8].span().into_iter().collect();'),
        ("collect_target", 'let _ = array![1_u8].into_iter().collect::<u8>();'),
        ("collect_bound", 'let _ = FromIterator::<ByteArray, u16>::from_iter(array![1_u16]);'),
        ("collect_name", 'let _ = array![9_u8].into_iter().collect::<Wrong: ByteArray>();'),
        ("collect_owner", 'let _ = FromIterator::<Bad: ByteArray, u8>::from_iter(array![1_u8]);'),
        ("ambiguous", 'let _ = array![1_u8].into_iter().collect();'),
    ):
        yield Case("reject_" + name, "fn main() { " + body + " }")
    yield Case("reject_collect_missing_bound", """
        fn build<T>(input: Array<u8>) -> T { input.into_iter().collect() }
        fn main() -> u8 { 17 }
    """)
    # A FromIterator bound alone permits returning T but not discarding it.
    yield Case("reject_collect_discard", """
        fn discard<T, +FromIterator<T, u8>>(input: Array<u8>) {
            let _ = input.into_iter().collect::<T>();
        }
        fn main() -> u8 { 17 }
    """)


def replay(oracle: Path, program: Path, sample: Sample, flags: list[str], env: dict[str, str]) -> int:
    arguments = [item for value in sample.args for item in ("--arg", str(value))]
    result = json.loads(invoke(oracle, "run", program, *arguments, *flags, env=env))
    got = result["status"], tuple(int(v) for v in result["values"])
    status, values = sample.status, sample.values
    if isinstance(sample, ModeSample) and "--no-gas" in flags:
        status, values = sample.unmetered_status, sample.unmetered_values
    if got != (status, values):
        raise ValueError(f"{program.name} {sample.args} gave {got}, expected {status} {values}")
    steps = result["resources"]["steps"]
    if type(steps) is not int or steps <= 0:
        raise ValueError(f"invalid VM step count in {program.name}")
    return steps


def check(args, folder: Path, case: Case, metered: bool) -> Counter[str]:
    here = folder / case.name / ("metered" if metered else "unmetered")
    here.mkdir(parents=True)
    source = file = here / "program.cairo"
    if isinstance(case, ProjectCase):
        source = here / "workspace"
        file = source / "src/lib.cairo"
        file.parent.mkdir(parents=True)
        (source / "cairo_project.toml").write_text(
            f'[crate_roots]\nprogram = "src"\n[config.global]\nedition = "{case.edition}"\n',
            encoding="utf-8")
    file.write_text(textwrap.dedent(case.source).strip() + "\n", encoding="utf-8")
    ref = here / "reference.json"
    flags = [] if metered else ["--no-gas"]
    env = dict(os.environ, HC_CORELIB=str(args.corelib))
    invalid = not case.samples
    stock = invoke(args.oracle, "compile", source, "-o", ref, *flags, env=env, reject=invalid)
    if isinstance(case, ProjectCase) and invalid and (b"E2059" not in stock or ref.exists()):
        raise ValueError(f"expected a visibility rejection, got {stock[:250]!r}")
    expected = [replay(args.oracle, ref, test, flags, env) for test in case.samples]
    first = None
    reference_casm = here / "oracle.casm"
    reference_meta = here / "oracle.gas.json"
    native_env = dict(env, HC_HS=str(args.hs.absolute()), HC_ORACLE=str(here / "no-oracle"))
    totals: Counter[str] = Counter()
    for indexed in (False, True):
        if indexed:
            native_env["HC_CORELIB"] = str(args.corelib)
        else:
            native_env.pop("HC_CORELIB", None)
        for name, compiler in (("hs", args.hs), ("rust", args.rust)):
            label = name + ("-indexed" if indexed else "-builtin")
            program, output = here / (label + ".json"), here / (label + ".casm")
            meta = here / (label + ".gas.json")
            metadata = ["--gas-meta", meta] if metered else []
            diagnostic = invoke(compiler, "compile-cairo", source, "-o", program, "--frontend", "native",
                                "--target-cairo", args.target_cairo, "--casm", output, *flags, *metadata,
                                native=True, env=native_env, reject=invalid)
            if invalid:
                if isinstance(case, ProjectCase) and b"E2059" not in diagnostic:
                    raise ValueError(f"{label} missed the visibility check: {diagnostic[:220]!r}")
                if b"FE-SEM-1" not in diagnostic or any(p.exists() for p in [program, output, meta]):
                    raise ValueError(f"{label} did not give a clean semantic refusal")
                totals[f"{label}/refused"] += 1
                continue
            # Replay each distinct native program once. Every generated
            # artifact is compared across both CLIs and corelib paths.
            if first is None:
                first = program.read_bytes()
                totals["programs"] += 1
                invoke(args.oracle, "casm", program, "-o", reference_casm, *flags, env=env)
                if metered:
                    invoke(args.oracle, "gas-meta", program, "-o", reference_meta, env=env)
                for test, upstream in zip(case.samples, expected):
                    used = replay(args.oracle, program, test, flags, env)
                    totals["samples"] += 1
                    totals["same_steps"] += int(used == upstream)
            elif program.read_bytes() != first:
                raise ValueError(f"{label} changed the native Sierra across CLIs or corelib paths")
            if casm(output) != casm(reference_casm):
                raise ValueError(f"{label} CASM differs from Cairo on the same Sierra")
            if metered and meta.read_bytes() != reference_meta.read_bytes():
                raise ValueError(f"{label} gas metadata differs from Cairo on the same Sierra")
            totals[f"{label}/accepted"] += 1
            totals[f"{label}/metadata"] += int(metered)
    return totals


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    for tool in ("oracle", "hs", "rust"):
        parser.add_argument("--" + tool, type=Path, required=True)
    parser.add_argument("--corelib", type=Path, help="pinned corelib/src for indexed resolution")
    parser.add_argument("--target-cairo", default=UPSTREAM_VERSION, choices=sorted(RELEASES))
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--only", action="append", help="case name substring")
    args = parser.parse_args()
    args.corelib = args.corelib or RELEASES[args.target_cairo].target / "corelib" / "src"
    selected = [case for case in cases() if not args.only or any(token in case.name for token in args.only)]
    if not selected or args.jobs < 1 or not (args.corelib / "byte_array.cairo").is_file():
        parser.error("select at least one case, a positive job count and a pinned corelib/src")
    version = invoke(args.oracle, "version", env=dict(os.environ)).decode().strip()
    if version != "cairo-lang " + args.target_cairo:
        parser.error(f"incorrect oracle version {version}")

    with tempfile.TemporaryDirectory(prefix="hc-bytearrays-") as work:
        def evaluate(task):
            case, metered = task
            try:
                return check(args, Path(work), case, metered)
            except (KeyError, OSError, subprocess.TimeoutExpired, ValueError) as error:
                mode = "metered" if metered else "unmetered"
                return f"{case.name} {mode} {str(error).replace(work, '$WORK')}"

        tasks = [(case, metered) for case in selected for metered in (True, False)]
        with ThreadPoolExecutor(args.jobs) as pool:
            results = list(pool.map(evaluate, tasks))
    failures = [r for r in results if isinstance(r, str)]
    for problem in failures:
        print(problem, file=sys.stderr)
    totals: Counter[str] = Counter()
    for count in results:
        if isinstance(count, Counter):
            totals.update(count)
    for label in ("hs-builtin", "rust-builtin", "hs-indexed", "rust-indexed"):
        print(f"{label} {totals[label+'/accepted']} CASM matches, {totals[label+'/metadata']} gas metadata matches, "
              f"{totals[label+'/refused']} semantic refusals")
    print(f"ByteArray Cairo {args.target_cairo}, {len(selected)} cases, "
          f"{totals['programs']} native programs, {totals['samples']} VM comparisons, "
          f"{totals['same_steps']} identical VM step counts, {len(failures)} failures")
    return int(bool(failures))


if __name__ == "__main__":
    sys.exit(main())
