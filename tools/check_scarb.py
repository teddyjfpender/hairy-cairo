"""Compile the verified project's examples through the public native hc CLI.

The pinned examples are read from fetch_corelib's checked download into
a temporary directory. No upstream source is stored in this repository.
The original modules and Cairo project stay byte-for-byte intact. Temporary
Scarb manifests describe the same library and a local workspace consumer.

Usage: python3 -I tools/check_scarb.py HC_ORACLE HC HC_HS HC_CHECK [--jobs 2]
"""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
import json
import os
from pathlib import Path
import subprocess
import sys
import tarfile
import tempfile
import textwrap

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import UPSTREAM_VERSION, sha256_file  # noqa: E402
from check_sierra import casm  # noqa: E402
from fetch_corelib import RELEASES, Release, verify_archive, verify_tree  # noqa: E402


def write(path: Path, body: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(textwrap.dedent(body).strip() + "\n", encoding="utf-8")


# Native and pinned programs get the same inputs. Construct arrays and
# boxes in the VM instead of supplying invalid integer addresses or
# comparing relocated pointers between two differently sized programs.
CONSUMER = """
    use examples::complex_input::{A, complex_input};
    use examples::fib_array::fib as fib_array;
    use examples::fib_box::fib as fib_box;

    fn main() -> felt252 {
        examples::fib::fib(0, 1, 12)
    }
    fn boxed(n:felt252) -> felt252 {
        fib_box(BoxTrait::new(0), BoxTrait::new(1), BoxTrait::new(n)).unbox()
    }
    fn arrays(n:u32) -> (felt252, felt252, u32) {
        let (data, last, size) = fib_array(n);
        (*data.at(0), last, size)
    }
    fn complex() -> u256 {
        let one = A { val: 7, arr: array![9, 11] };
        let two = A { val: 13, arr: array![17, 19] };
        complex_input(2, array![3, 5], one, array![two])
    }
    fn select(x: felt252) -> felt252 {
        examples::corelib_usage::foo(Some((x, 2))).unwrap_or(3)
    }
"""


def workspace(root: Path, release: Release) -> int:
    verify_archive(release.archive, release)
    prefix = f"cairo-{release.version}/examples/"
    modules = 0
    with tarfile.open(release.archive, "r:gz") as tar:
        for member in tar:
            if not member.isfile() or not member.name.startswith(prefix):
                continue
            name = member.name[len(prefix):]
            if Path(name).name != name or not (name.endswith(".cairo") or name == "cairo_project.toml"):
                continue
            source = tar.extractfile(member)
            if source is None:
                raise ValueError(f"missing file in verified archive: {name}")
            destination = root / "examples" / "src" / name
            destination.parent.mkdir(parents=True, exist_ok=True)
            destination.write_bytes(source.read())
            modules += name.endswith(".cairo") and name != "lib.cairo"
    expected = {"2.22.0": 20, "2.19.6": 19}[release.version]
    if modules != expected:
        raise ValueError(f"expected {expected} modules in examples/, got {modules}")
    write(root / "Scarb.toml", """
        [workspace]
        members = ["examples", "consumer"]
        [workspace.package]
        version = "0.1.0"
        [workspace.dependencies]
        examples = {path = "examples"}
    """)
    write(root / "examples" / "Scarb.toml", """
        [package]
        name = "examples"
        version.workspace = true
        edition = "2023_10"
        [lib]
    """)
    write(root / "consumer" / "Scarb.toml", """
        [package]
        name = "consumer"
        version.workspace = true
        edition = "2024_07"
        [dependencies]
        examples.workspace = true
    """)
    write(root / "consumer" / "src" / "lib.cairo", CONSUMER)
    # hc-oracle consumes Cairo project files. The native command reads the
    # selected Scarb package directly, including workspace inheritance.
    write(root / "cairo_project.toml", """
        [crate_roots]
        consumer = "consumer/src"
        examples = "examples/src"
        [config.override.examples]
        edition = "2023_10"
        [config.override.consumer]
        edition = "2024_07"
        [config.override.consumer.dependencies]
        examples = {discriminator = "examples"}
    """)
    return modules


@dataclass(frozen=True)
class Call:
    name: str
    inputs: tuple[int, ...]
    expected: tuple[int, ...]


# The entry points together visit all shared modules, including the boxed and
# aggregate arguments that require the local consumer above.
CHAIN = 2983601812257526058392313707108836238840329806591080289419104518889245857387
PEDERSEN = 2151680050850558576753658069693146429350618838199373217695410689374331200218
CASES = {
    "examples": (
        Call("enum_flow::main", (), (300,)),
        Call("fib::fib", (0, 1, 11), (89,)),
        Call("fib_caller::fib_caller", (), ()),
        Call("fib_counter::fib", (0, 1, 11), (89, 11)),
        Call("fib_local::fib", (6,), (13,)),
        Call("fib_loop::fib", (0, 1, 11), (89,)),
        Call("fib_match::fib", (6,), (13,)),
        Call("fib_struct::fib", (0, 1, 11), (89, 11)),
        Call("fib_u128::fib", (0, 1, 11), (89,)),
        Call("fib_u128_checked::fib", (0, 1, 11), (0, 89)),
        Call("fib_u128_checked::fib", (2**128 - 1, 1, 1), (1, 0)),
        Call("fib_unary::fib", (6,), (13,)),
        Call("hash_chain::hash_chain", (5,), (CHAIN,)),
        Call("hash_chain_gas::hash_chain", (5,), (CHAIN,)),
        Call("match_or::main", (), ()),
        Call("pedersen_test::test_pedersen", (), (PEDERSEN,)),
    ),
    "consumer": (
        Call("main", (), (144,)),
        Call("arrays", (9,), (1, 34, 9)),
        Call("boxed", (11,), (89,)),
        Call("complex", (), (86, 0)),
        Call("select", (123,), (123,)),
    ),
}


def invoke(*cmd: str | Path, env: dict[str, str], code: int = 0,
           diagnostic: str | tuple[str, ...] = "") -> bytes:
    process = subprocess.run(cmd, capture_output=True, timeout=120, env=env)
    detail = process.stderr.decode("utf-8", errors="replace")
    expected = (diagnostic,) if isinstance(diagnostic, str) else diagnostic
    if process.returncode != code or any(phrase not in detail for phrase in expected):
        context = " ".join(detail.splitlines()[:6]) or "no diagnostic"
        raise ValueError(f"{Path(cmd[0]).name} {cmd[1]} expected exit {code} {diagnostic}, "
                         f"got {process.returncode} {context}")
    return process.stdout


def environment(args: argparse.Namespace, work: Path, *, native: bool = False) -> dict[str, str]:
    result = dict(os.environ, HC_CORELIB=str(args.corelib.resolve()))
    if native:
        result["HC_HS"] = str(args.hs.resolve())
        result["HC_ORACLE"] = str(work / "forbidden-oracle")
        if not args.full_corelib:
            del result["HC_CORELIB"]
    return result


def evaluate(args: argparse.Namespace, root: Path, work: Path, package: str, metered: bool) -> tuple[str, int, str]:
    label = package + ("-metered" if metered else "-unmetered")
    target = work / label
    target.mkdir()
    oracle_env = environment(args, work)
    native_env = environment(args, work, native=True)
    reference = target / "reference.json"
    source = root / package
    upstream = source / "src" if package == "examples" else root
    native_input = source / "Scarb.toml" if package == "examples" else source
    sierra, actual, cert, meta = (target / filename for filename in
                                  ("program.sierra.json", "program.casm.json", "program.cert.json", "program.meta"))
    original, costs = target / "oracle.casm.json", target / "oracle.meta"
    flags = [] if metered else ["--no-gas"]
    try:
        invoke(args.oracle, "compile", upstream, "-o", reference, *flags, env=oracle_env)
        charge = ["--gas-meta", meta] if metered else []
        invoke(args.hc, "compile-cairo", native_input, "--frontend", "native", "--target-cairo", args.target_cairo, "-o", sierra,
               "--casm", actual, "--cert-v1", cert, *charge, *flags, env=native_env)
        # Verify the native Sierra independently. The program emitted by
        # the reference frontend need only agree at execution, not in layout.
        invoke(args.oracle, "casm", sierra, "-o", original, *flags, env=oracle_env)
        if casm(original) != casm(actual):
            raise ValueError("Rust CASM differs from the pinned backend on native Sierra")
        if metered:
            invoke(args.oracle, "gas-meta", sierra, "-o", costs, env=oracle_env)
            if costs.read_bytes() != meta.read_bytes():
                raise ValueError("gas metadata differs from pinned backend")
        invoke(args.checker, "sierra-casm", sierra, actual, cert,
               *(["--meta", meta] if metered else flags), env=native_env)
        scope = json.loads(cert.read_bytes())["scope"]
        if scope != "complete":
            raise ValueError(f"incomplete certificate scope {scope}")
        calls = CASES[package]
        if package == "examples" and args.target_cairo == "2.22.0":
            calls += (Call("trim_unused_params::overwritten_in_loop", (0,), (17,)),
                      Call("trim_unused_params::overwritten_in_loop", (9,), (17,)))
        for case in calls:
            entry = f"{package}::{case.name}"
            inputs = [word for value in case.inputs for word in ("--arg", str(value))]
            for binary in (reference, sierra):
                report = json.loads(invoke(args.oracle, "run", binary, "--entry", entry,
                                           *inputs, *flags, env=oracle_env))
                values = tuple(int(v) for v in report["values"])
                if report["entry"] != entry or report["status"] != "success" or values != case.expected:
                    raise ValueError(f"{binary.name} {entry}{case.inputs} expected {case.expected}, "
                                     f"got {report['status']} {values}")
        return label, len(calls), scope
    except (OSError, ValueError, KeyError, subprocess.TimeoutExpired) as error:
        raise ValueError(f"{label} {error}") from error


def refusals(args: argparse.Namespace, root: Path, work: Path) -> int:
    env = environment(args, work, native=True)
    unexpected = work / "unexpected.json"
    count = 0

    def reject(source: Path, code: int, *diagnostic: str) -> None:
        nonlocal count
        invoke(args.hc, "compile-cairo", source, "-o", unexpected, "--frontend", "native", "--target-cairo", args.target_cairo,
               env=env, code=code, diagnostic=diagnostic)
        if unexpected.exists():
            raise ValueError(f"{source} wrote an artifact after rejection")
        count += 1

    reject(root / "Scarb.toml", 3, "select a workspace member")
    header = '[package]\nname = "trial"\nversion = "1.0.0"\nedition = "2024_07"\n'
    fields = (
        ("registry", '[dependencies]\nexternal="1.0.0"', 3, "expected local path dependency"),
        ("broken", '[dependencies]\nexternal.workspace=true', 1, "cannot inherit dependencies.external outside a Scarb workspace"),
        ("redefined", '[package]\nauthors=[]', 1, "duplicate manifest field package"),
        ("duplicate", '[dependencies]\nhelper={path="helper",path="other"}', 1, "duplicate manifest field path"),
        ("mixed", '[dependencies]\nhelper={path="helper",git="url"}', 1, "cannot specify both git and path"),
        ("selector", '[dependencies]\nhelper={path="helper",rev="abc"}', 1, "invalid git selector"),
        ("version", '[dependencies]\nhelper={path="helper",version="^2"}', 1, "version 1.0.0 does not satisfy ^2"),
        ("invalid", '[dependencies]\nhelper={path="helper",version=">=1 <2"}', 1, "invalid version requirement"),
        ("rename", '[dependencies]\nother={path="helper"}', 1, "dependency other resolves to package helper"),
        ("feature", '[dependencies]\nhelper={path="helper",features=["absent"]}', 1, "unknown requested feature absent"),
        ("missing", '[dependencies]\nhelper={path="absent"}', 1, "missing Scarb.toml for dependency helper"),
        ("dev", '[dev-dependencies]\nhelper={path="absent"}', 1, "missing Scarb.toml for dependency helper"),
    )
    for name, body, code, diagnostic in fields:
        project = work / name
        write(project / "Scarb.toml", header + body)
        write(project / "src" / "lib.cairo", "fn main()->u32{3}")
        write(project / "helper" / "Scarb.toml", header.replace("trial", "helper"))
        write(project / "helper" / "src" / "lib.cairo", "pub fn value()->u32{4}")
        reject(project, code, diagnostic)
    other = work / "ambiguous"
    for package in ("left", "right"):
        write(other / package / "Scarb.toml", header)
        write(other / package / "src" / "lib.cairo", "fn main()->u32{1}")
    write(other / "Scarb.toml", '[workspace]\nmembers=["left","right"]')
    reject(other / "left", 1, "duplicate Scarb workspace target trial")
    write(other / "right" / "Scarb.toml", header.replace("trial", "right"))
    write(other / "left" / "Scarb.toml", header + "[dependencies]\nabsent.workspace=true")
    reject(other / "left", 1, "missing workspace dependency absent")
    write(other / "left" / "Scarb.toml", header + '[dependencies]\nright.path="../right"')
    write(other / "right" / "src" / "lib.cairo", "pub mod broken;")
    broken = other / "right" / "src" / "broken.cairo"
    write(other / "left" / "src" / "lib.cairo", "fn main()->u32{right::broken::inner::value()}")
    diagnostics = (
        ("pub fn value( -> u32 { 1 }", 1, 19, "expected identifier"),
        ("pub fn value()->u32 { false }", 1, 27, "expected core::integer::u32"),
        ("pub fn value()->u32 { let abc = 2; 7 }", 1, 31, "unused variable abc"),
        ("use missing::f; pub fn value()->u32{f()}", 1, 5, "unresolved import"),
        ("#[cfg(and(x))] pub fn value()->u32 { 2 }", 1, 11, "invalid configuration"),
        ("pub fn value()->u32 { unimplemented_call!() }", 3, 27, "unresolved inline macro"),
    )
    for source, code, column, reason in diagnostics:
        # The line starts in an out-of-line file, inside an inline module in
        # a dependency, following a UTF-8 comment and CRLF line boundaries.
        text = f"// π🦀\r\npub mod inner {{\r\n    {source}\r\n}}\r\n"
        broken.write_bytes(text.encode("utf-8"))
        reject(other / "left", code, f"right/src/broken.cairo:3:{column}:", reason)
    # Even a valid project must not overwrite a dependency or an inherited
    # workspace manifest. Compare the whole source tree after these probes.
    for path in (root / "Scarb.toml", root / "examples" / "Scarb.toml", root / "examples" / "src" / "fib.cairo"):
        invoke(args.hc, "compile-cairo", root / "consumer", "-o", path, "--frontend", "native", "--target-cairo", args.target_cairo,
               env=env, code=1, diagnostic="input")
        count += 1
    return count


def check_metadata(scarb: Path, root: Path) -> str:
    # An optional installed Scarb validates just the manifest graph. Its
    # compiler and Sierra version never supply the reference artifacts.
    report = json.loads(invoke(scarb, "--offline", "--manifest-path", root / "Scarb.toml",
                               "metadata", "--format-version", "1", env=dict(os.environ)))
    names = {package["name"] for package in report["packages"]}
    if not {"consumer", "examples"} <= names:
        raise ValueError(f"Scarb omitted a workspace package, got {sorted(names)}")
    return report["app_version_info"]["version"]


def fingerprint(root: Path) -> dict[Path, str]:
    return {item.relative_to(root): sha256_file(item) for item in root.rglob("*")
            if item.is_file() and item.suffix in {".toml", ".cairo"}}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("oracle", "hc", "hs", "checker"):
        parser.add_argument(name, type=Path)
    parser.add_argument("--target-cairo", choices=tuple(RELEASES), default=UPSTREAM_VERSION)
    parser.add_argument("--corelib", type=Path, default=os.environ.get("HC_CORELIB"))
    parser.add_argument("--full-corelib", action="store_true", help="use the full optional index for native builds")
    parser.add_argument("--scarb", type=Path, help="also check local manifest resolution via offline Scarb metadata")
    parser.add_argument("--jobs", type=int, default=2)
    args = parser.parse_args()
    release = RELEASES[args.target_cairo]
    if args.corelib is None:
        args.corelib = release.target / "corelib" / "src"
    if args.jobs < 1:
        parser.error("expected a positive job count")
    try:
        if args.corelib.name != "src":
            raise ValueError("expected the path to corelib/src")
        verify_tree(args.corelib.parent, release)
        version = invoke(args.oracle, "version", env=dict(os.environ)).decode().strip()
        if version != f"cairo-lang {release.version}":
            raise ValueError(f"unexpected oracle version {version!r}")
        with tempfile.TemporaryDirectory(prefix="hc-scarb-") as tmp:
            work = Path(tmp)
            root = work / "project"
            modules = workspace(root, release)
            snapshot = fingerprint(root)
            if args.scarb:
                release = check_metadata(args.scarb, root)
                print(f"Scarb {release} recognized both workspace members offline")
            entries = [(name, mode) for name in CASES for mode in (True, False)]
            with ThreadPoolExecutor(args.jobs) as pool:
                checks = [pool.submit(evaluate, args, root, work, *task) for task in entries]
                checked = 0
                errors = []
                for job in checks:
                    try:
                        label, calls, scope = job.result()
                        checked += calls
                        print(f"{label} passed {calls} VM comparisons with a {scope} Sierra-to-CASM certificate")
                    except ValueError as error:
                        errors.append(str(error))
            rejected = 0
            try:
                rejected = refusals(args, root, work)
            except ValueError as error:
                errors.append(str(error))
            if fingerprint(root) != snapshot:
                raise ValueError("project sources or manifests changed during compilation")
            if errors:
                raise ValueError("\n".join(errors))
            print(f"Pinned Scarb workspace passed {modules} upstream modules, {checked} VM comparisons "
                  f"and {rejected} expected refusals")
        return 0
    except (OSError, ValueError, KeyError, tarfile.TarError, subprocess.TimeoutExpired) as error:
        print(f"Scarb compatibility failed: {error}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
