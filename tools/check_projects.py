"""Differential checks for native Cairo packages, patterns, traits and field updates.

Usage: python3 -I tools/check_projects.py HC_ORACLE HC_HS [--jobs 2]

Each fixture is materialized outside the checkout. The pinned frontend and
independent native compiler both read the same Cairo sources. Local Scarb
packages have an equivalent cairo_project.toml for the pinned oracle. The
oracle must compile each positive case and execute its main function with
the expected output. Invalid inputs must produce actual compiler diagnostics.
Both compilers refuse a program with a warning by default. With --allow-warnings
both must accept it, and the two programs must give the same result.
"""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from typing import Iterator

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import UPSTREAM_VERSION  # noqa: E402
from _project_builtins import builtins  # noqa: E402
from _project_callables import callables  # noqa: E402
from _project_clone import clones, dereferences  # noqa: E402
from _project_iterators import iterators  # noqa: E402
from _project_language import (  # noqa: E402
    Project, closures, fields_and_lints, macros, markers, nopanic, operators, ownership, patterns, printing, projections,
    snapshot_members, traits,
)
from _project_ranges import ranges  # noqa: E402
from _project_traits import nested_equality  # noqa: E402

CACHE = Path.home() / ".cache" / "hairy-cairo" / f"cairo-{UPSTREAM_VERSION}" / "corelib" / "src"


# Warnings that the native front end can also only report. It still treats a deprecated or unstable
# library item and a pattern without its argument as errors.
ALLOWED = {"E0001", "E2064", "E2069", "E2070", "E2100", "E3000", "E3004"}


def packages() -> Iterator[Project]:
    yield Project("modules/forward", """
        use operations::double;
        mod operations;
        fn main() -> u32 { double(11) }
    """, (22,), {"src/operations.cairo": "pub fn double(x:u32) -> u32 { x + x }"})
    yield Project("modules/reexport", """
        use api::{number as x, sum};
        pub mod parts { pub mod numbers; }
        mod api { pub use super::parts::numbers::{self as number, add as sum}; }
        fn main() -> u32 { sum(x::VALUE, 3) }
    """, (13,), {"src/parts/numbers.cairo": "pub const VALUE: u32 = 10; pub fn add(a:u32,b:u32) -> u32 { a+b }"})
    yield Project("modules/redirect", """
        #[path("support/math.cairo")]
        mod local;
        fn main() -> u32 { local::square(11) }
    """, (121,), {"src/support/math.cairo": "pub(crate) fn square(x:u32) -> u32 { x*x }"})
    yield Project("modules/wildcard", """
        mod inner { pub fn get() -> u32 { 13 } }
        mod visible { pub use super::inner::*; }
        use visible::*;
        fn main() -> u32 { get() }
    """, (13,))
    yield Project("modules/gas_cfg", """
        #[cfg(test)] mod nonexistent;
        #[cfg(not(gas: "disabled"))] fn mode() -> u32 { 4 }
        #[cfg(gas: "disabled")] fn mode() -> u32 { 5 }
        fn main() -> u32 { mode() }
    """, (4,), unmetered=(5,))
    yield Project("modules/prelude", """
        use core::array::{ArrayTrait as NativeArray, Array as Storage};
        fn main() -> u32 {
            let mut values: Storage<u32> = NativeArray::new();
            values.append(97); values.pop_front().unwrap()
        }
    """, (97,), indexed=True)
    yield Project("modules/enum_alias", """
        mod flags { #[derive(Copy, Drop)] pub enum Value { Number: u32, Empty } }
        use flags::Value::{Number as N, Empty};
        fn read(v:flags::Value) -> u32 { match v { N(n) => n, Empty => 0 } }
        fn main() -> u32 { read(N(17)) + read(Empty) }
    """, (17,))
    dep_source = "pub fn triple(x:u32) -> u32 { x * 3 }"
    dep_config = """
        [config.override.app]
        edition = "2024_07"
        [config.override.app.dependencies]
        arithmetic = { discriminator = "arithmetic" }
    """
    dep_files = {
        "deps/arithmetic/src/lib.cairo": dep_source,
        "deps/arithmetic/Scarb.toml": '[package]\nname = "arithmetic"\nedition = "2024_07"\nversion = "1.0.0"\n',
        "Scarb.toml": '[package]\nname = "app"\nversion = "1.0.0"\nedition = "2024_07"\n'
                      '[dependencies]\narithmetic = { path = "deps/arithmetic" }\n',
    }
    for scarb in ("Scarb.toml", None):
        label = "scarb_path" if scarb else "crate_roots"
        yield Project("modules/" + label, "use arithmetic::triple; fn main() -> u32 { triple(14) }",
                      (42,), dep_files, config=dep_config, scarb=scarb)
    # Associated result ranges in a dependency can use block expressions
    # and constants from that dependency's module, not the caller's scope.
    decimal = """
        #[feature("bounded-int-utils")]
        use core::internal::bounded_int::{BoundedInt,DivRemHelper};
        const RADIX:felt252 = 10;
        type Exact<const K:felt252> = BoundedInt<K,K>;
        pub impl Decimal of DivRemHelper<u8,Exact<RADIX>> {
            type DivT = BoundedInt<0,25>;
            type RemT = BoundedInt<0,{RADIX - 1}>;
        }
    """
    decimal_app = """
        #[feature("bounded-int-utils")]
        use core::internal::bounded_int::{BoundedInt,div_rem,upcast};
        use arithmetic::Decimal;
        fn split(n:u8)->(u8,u8) {
            let d:NonZero<BoundedInt<10,10>>=10;
            let (tens,units)=div_rem(n,d);
            (upcast(tens),upcast(units))
        }
        fn main()->((u8,u8),(u8,u8)){(split(255),split(7))}
    """
    yield Project("modules/associated_ranges", decimal_app, (25,5,0,7),
                  {**dep_files, "deps/arithmetic/src/lib.cairo": decimal},
                  config=dep_config, scarb="Scarb.toml", indexed=True)
    for label, block in (("empty", "{}"), ("unit", "{9;}")):
        yield Project("reject/constant_block_" + label, """
            #[feature("bounded-int-utils")]
            use core::internal::bounded_int::BoundedInt;
            fn take(x:BoundedInt<0,BLOCK>)->BoundedInt<0,9>{x}
            fn main()->u32{1}
        """.replace("BLOCK", block))
    yield Project("reject/unlisted_dependency", "use arithmetic::triple; fn main() -> u32 { triple(10) }",
                  files=dep_files)
    yield Project("reject/crate_private", "use arithmetic::triple; fn main() -> u32 { triple(10) }",
                  files={**dep_files, "deps/arithmetic/src/lib.cairo": dep_source.replace("pub ", "pub(crate) ")},
                  config=dep_config, scarb="Scarb.toml")
    yield Project("reject/private", "mod m { fn value() -> u32 { 1 } } fn main() -> u32 { m::value() }")
    yield Project("reject/ambiguous_globs", """
        mod a { pub fn read() -> u32 { 1 } } mod b { pub fn read() -> u32 { 2 } }
        use a::*; use b::*;
        fn main() -> u32 { read() }
    """)
    yield Project("reject/self_package", "fn f() -> u32 { 4 } fn main() -> u32 { app::f() }")
    yield Project("reject/duplicate", "fn main() {} fn main() {}")
    yield Project("reject/import_cycle", "use x as y; use y as x; fn main() {}")
    yield Project("reject/orphan_module", "mod absent; fn main() {}")


def configurations() -> Iterator[Project]:
    enabled = 'cfg_set = ["special", ["feature", "fast"]]\n'
    yield Project("cfg/values", """
        #[cfg(and(special,not(test),feature:"fast"))] fn main()->u32 { 13 }
        #[cfg(or(not(special),test,feature:"slow"))] fn main()->u32 { 42 }
    """, (13,), config=enabled)
    yield Project("cfg/modules", """
        #[cfg(feature:'fast')] mod fast;
        #[cfg(not(feature:"fast"))] mod absent;
        fn main()->u32 { fast::score() }
    """, (19,), {"src/fast.cairo": "pub fn score()->u32 {19}"}, config=enabled)
    yield Project("cfg/trait_impl", """
        trait Pick<T> {
            #[cfg(special)] fn select(self:T)->T;
            #[cfg(not(special))] fn absent(self:T)->T;
        }
        impl Number of Pick<u32> {
            #[cfg(special)] fn select(self:u32)->u32 { self }
            #[cfg(not(special))] fn select(self:u32)->u32 { 2 }
        }
        fn main()->u32 { 17_u32.select() }
    """, (17,), config=enabled)
    # Cairo's config plugin only rewrites items, trait bodies and impl bodies.
    yield Project("cfg/fields", """
        #[derive(Copy,Drop)] struct A { x:u32, #[cfg(test)] y:u32 }
        #[derive(Copy,Drop)] enum E { A, #[cfg(test)] B }
        fn main()->u32 { match E::B { E::A => 0, E::B => A {x:1,y:7}.y } }
    """, (7,))
    yield Project("reject/cfg_missing_field", """
        #[derive(Copy,Drop)] struct A { x:u32, #[cfg(test)] y:u32 }
        fn main()->u32 { A {x:1}.x }
    """, error="E0003")
    yield Project("reject/cfg_statement", "fn main()->u32 { #[cfg(test)] let _x=3_u32; 1 }", error="E2155")
    yield Project("reject/cfg_predicate", "#[cfg(not(test,special))] fn main()->u32 { 1 }", error="E2200")
    gas = """
        #[cfg(gas:"disabled")] fn main()->u32 { 4 }
        #[cfg(not(gas:"disabled"))] fn main()->u32 { 5 }
    """
    yield Project("cfg/empty_overrides_gas", gas, (5,), config="cfg_set = []\n")
    yield Project("cfg/value_overrides_gas", gas, (4,), config='cfg_set = [["gas", "disabled"]]\n')
    yield Project("cfg/scarb_target", """
        #[cfg(target:"lib")] fn main()->u32 { 7 }
        #[cfg(not(target:"lib"))] fn main()->u32 { 3 }
    """, (7,), {"Scarb.toml": '[package]\nname="app"\nversion="1.0.0"\nedition="2024_07"\n'},
                  config='cfg_set = [["target","lib"]]\n', scarb="Scarb.toml")


def scarb_features() -> Iterator[Project]:
    """Compare native Scarb selection to explicit pinned Cairo cfg sets."""
    def package(name: str) -> str:
        return f'[package]\nname="{name}"\nversion="1.0.0"\nedition="2024_07"\n'

    def config(name: str, selected: tuple[str, ...], deps: tuple[str, ...] = ()) -> str:
        flags = [["target", "lib"]] + [["feature", flag] for flag in selected]
        fields = f'\n[config.override.{name}]\nedition="2024_07"\ncfg_set={json.dumps(flags)}\n'
        if deps:
            fields += f"[config.override.{name}.dependencies]\n"
            fields += "".join(f'{dep} = {{ discriminator = "{dep}" }}\n' for dep in deps)
        return fields

    root = package("app")
    flags = '[features]\ndefault=["fast"]\nfast=["extra"]\nextra=["fast"]\nother=[]\n'
    yield Project("features/default", """
        #[cfg(feature: "other")] mod missing;
        #[cfg(and(feature:"default",feature:"fast",feature:"extra"))] mod implementation;
        fn main()->u32 { implementation::answer() }
    """, (15,), {
        "Scarb.toml": root + flags,
        "src/implementation.cairo": "pub fn answer()->u32 { 15 }",
    }, config=config("app", ("default", "fast", "extra")), scarb="Scarb.toml")
    options = '[features]\ndefault=["standard"]\nstandard=[]\nfast=[]\n'
    library = """
        #[cfg(feature:"standard")] fn initial()->u32 { 1 }
        #[cfg(not(feature:"standard"))] fn initial()->u32 { 0 }
        #[cfg(feature:"fast")] fn increment()->u32 { 10 }
        #[cfg(not(feature:"fast"))] fn increment()->u32 { 0 }
        pub fn score()->u32 { initial()+increment() }
    """
    for label, setting, forwarded, selected, score in (
        ("normal", "", False, ("default", "standard"), 1),
        ("no_defaults", ",default-features=false", False, (), 0),
        ("direct", ',features=["fast"]', False, ("default", "standard", "fast"), 11),
        ("forward", ",default-features=false", True, ("fast",), 10),
    ):
        manifest = root + '[dependencies]\nmath={path="deps/math"' + setting + "}\n"
        if forwarded:
            manifest += '[features]\ndefault=["math/fast"]\n'
        yield Project("features/" + label, "fn main()->u32 { math::score() }", (score,), {
            "Scarb.toml": manifest, "deps/math/Scarb.toml": package("math") + options,
            "deps/math/src/lib.cairo": library,
        }, config=config("app", ("default",) if forwarded else (), ("math",)) + config("math", selected),
                      scarb="Scarb.toml")
    # Both parents select one shared package. The right edge keeps defaults.
    # The left edge selects fast while disabling defaults on its own edge.
    yield Project("features/diamond", "fn main()->u32 { left::read()+right::read() }", (22,), {
        "Scarb.toml": root + '[dependencies]\nleft.path="deps/left"\nright.path="deps/right"\n',
        "deps/math/Scarb.toml": package("math") + options,
        "deps/math/src/lib.cairo": library,
        "deps/left/Scarb.toml": package("left")
            + '[dependencies]\nmath = {path="../math",features=["fast"],default-features=false}\n',
        "deps/right/Scarb.toml": package("right") + '[dependencies]\nmath.path="../math"\n',
        "deps/left/src/lib.cairo": "pub fn read()->u32 { math::score() }",
        "deps/right/src/lib.cairo": "pub fn read()->u32 { math::score() }",
    }, config=config("app", (), ("left", "right")) + config("left", (), ("math",))
              + config("right", (), ("math",)) + config("math", ("default", "standard", "fast")),
                  scarb="Scarb.toml")


def workspaces() -> Iterator[Project]:
    workspace = """
        [workspace]
        members = ["packages/*", "deps/*"]
        [workspace.package]
        edition = "2024_07"
        version = "1.0.0"
        [workspace.dependencies]
        arithmetic = {path = "deps/arithmetic"}
    """
    package = """
        [package]
        name = "app"
        edition.workspace = true
        version.workspace = true
        [dependencies]
        arithmetic.workspace = true
    """
    arithmetic = """
        [package]
        name = "arithmetic"
        edition = {workspace = true}
        version.workspace = true
    """
    config = """
        [config.override.app]
        edition = "2024_07"
        [config.override.app.dependencies]
        arithmetic = { discriminator = "arithmetic" }
    """
    files = {
        "Scarb.toml": workspace,
        "packages/app/Scarb.toml": package,
        "deps/arithmetic/Scarb.toml": arithmetic,
        "deps/arithmetic/src/lib.cairo": "pub fn square(x:u32)->u32 { x*x }",
    }
    source = "use arithmetic::square; fn main() -> u32 { square(7) }"
    yield Project("workspace/member", source, (49,), files, config=config,
                  scarb="packages/app", root="packages/app/src")
    yield Project("workspace/inline", source, (49,), {
        **files, "packages/app/Scarb.toml": package.replace("arithmetic.workspace = true",
                                                            "arithmetic = { workspace = true }"),
    }, config=config, scarb="packages/app/Scarb.toml", root="packages/app/src")
    for label, version, requirement in (
        ("versions", "1.2.4+build.3", ">=1.2, <1.3"),
        ("prerelease", "1.2.3-rc.10", ">=1.2.3-rc.2, <1.2.3"),
    ):
        yield Project(f"workspace/{label}", source, (49,), {
            **files,
            "Scarb.toml": workspace.replace('version = "1.0.0"', f'version = "{version}"')
                                   .replace('path = "deps/arithmetic"', f'path = "deps/arithmetic", version = "{requirement}"'),
        }, config=config, scarb="packages/app", root="packages/app/src")
    yield Project("workspace/metadata", source, (49,), {
        **files,
        "Scarb.toml": workspace.replace("deps/arithmetic", r"deps/arithmet\u0069c"),
        "packages/app/Scarb.toml": package + '''
            [package.metadata]
            notes = """
            # Embedded configuration text is documentation.
            [dependencies]
            imaginary = "1.2.3"
            """
        ''',
    }, config=config, scarb="packages/app", root="packages/app/src")
    yield Project("workspace/single", "fn main()->u32 { 11 }", (11,), {
        "Scarb.toml": workspace.replace('"packages/*", "deps/*"', '"packages/?pp"'),
        "packages/app/Scarb.toml": package.partition("[dependencies]")[0],
    }, scarb="Scarb.toml", root="packages/app/src")
    yield Project("workspace/root_package", source, (49,), {
        **{k: v for k, v in files.items() if not k.startswith("packages/")},
        "Scarb.toml": workspace + package,
    }, config=config, scarb="Scarb.toml")
    yield Project("workspace/transitive", source, (49,), {
        **files, "Scarb.toml": workspace + '\nops = {path = "deps/ops"}\n',
        "deps/arithmetic/Scarb.toml": arithmetic + "\n[dependencies.ops]\nworkspace = true\n",
        "deps/arithmetic/src/lib.cairo": "pub fn square(x:u32)->u32 { ops::multiply(x,x) }",
        "deps/ops/Scarb.toml": arithmetic.replace('"arithmetic"', '"ops"'),
        "deps/ops/src/lib.cairo": "pub fn multiply(x:u32, y:u32)->u32 { x*y }",
    }, config=config + """
        [config.override.arithmetic]
        edition = "2024_07"
        [config.override.arithmetic.dependencies]
        ops = { discriminator = "ops" }
    """, scarb="packages/app", root="packages/app/src")
    yield Project("reject/workspace_private", source, files={
        **files, "deps/arithmetic/src/lib.cairo": "fn square(x:u32)->u32 { x*x }",
    }, config=config, scarb="packages/app", root="packages/app/src")


def materialize(project: Project, directory: Path) -> None:
    roots = {"app": project.root}
    roots.update({p.split("/")[1]: p.removesuffix("/lib.cairo") for p in project.files
                  if p.startswith("deps/") and p.endswith("/src/lib.cairo")})
    config = "[crate_roots]\n" + "".join(f'{k} = "{v}"\n' for k, v in roots.items())
    config += f'\n[config.global]\nedition = "{project.edition}"\n'
    if project.features:
        config += "[config.global.experimental_features]\n"
        flags = set(project.features) | {"negative_impls", "associated_item_constraints"}
        config += "".join(f"{flag} = {str(flag in project.features).lower()}\n" for flag in sorted(flags))
    for path, text in {**project.files, f"{project.root}/lib.cairo": project.source,
                       "cairo_project.toml": config + project.config}.items():
        file = directory / path
        file.parent.mkdir(parents=True, exist_ok=True)
        file.write_text(text, encoding="utf-8")


def invoke(*args: str | Path, env: dict[str, str], reject: bool = False, native: bool = False,
           warning: str | None = None, error: str | None = None) -> bytes:
    p = subprocess.run(args, capture_output=True, timeout=60, env=env)
    err = p.stderr.decode("utf-8", errors="replace")
    if reject:
        # An unsupported feature, crash or missing binary does not establish
        # that the compiler detected an erroneous program.
        diagnostic = r"FE-(?:SEM|SYN)-[1-9]" if native else r"error(?:\[E\d+\])?:"
        if warning is not None:
            diagnostic = re.escape(f"warning[{warning}]:")
        if error is not None:
            diagnostic = re.escape(f"error[{error}]:")
        if p.returncode == 1 and re.search(diagnostic, err):
            return p.stderr
        reason = "expected rejection"
    elif not p.returncode:
        return p.stdout
    else:
        reason = "expected success"
    summary = " ".join(err.strip().splitlines()[:3])
    raise ValueError(f"{Path(args[0]).name} {args[1]} {reason}, exit {p.returncode} {summary}")


def check_scarb_inputs(case: Project, compiler: Path, directory: Path, source: Path, env: dict[str, str]) -> None:
    """Every consulted manifest must be protected from accidental overwrite."""
    p = subprocess.run([compiler, "compile-cairo", source, "-o", "-", "--frontend", "native", "--with-sources"],
                       capture_output=True, timeout=60, env=env)
    lines = [line.removeprefix("hc-sources ") for line in p.stderr.decode().splitlines()
             if line.startswith("hc-sources ")]
    if p.returncode or len(lines) != 1:
        raise ValueError("expected one hc-sources record from native frontend")
    expected = {f"{case.root}/lib.cairo"}
    expected.update(name for name in case.files if name.endswith(("Scarb.toml", ".cairo")))
    base = directory.resolve()
    paths = [Path(name).resolve() for name in json.loads(lines[0])]
    actual = {path.relative_to(base).as_posix() for path in paths if path.is_relative_to(base)}
    if expected != actual:
        raise ValueError(f"wrong source list, missing {sorted(expected - actual)}, extra {sorted(actual - expected)}")


def check_allowed(args: argparse.Namespace, directory: Path, source: Path, mode: str, flags: list[str],
                  env: dict[str, str], native: dict[str, str]) -> None:
    """A warning must not change what the program does. An error that comes with it still stops both compilers."""
    runs, refused = [], []
    for compiler, command, own in ((args.oracle, "compile", env), (args.hs, "compile-cairo", native)):
        sierra = directory / f"{mode}_{command}_allowed.json"
        p = subprocess.run([compiler, command, directory if own is env else source, "-o", sierra, "--allow-warnings",
                            *flags], capture_output=True, text=True, timeout=60, env=own)
        if p.returncode and re.search(r"^error\[" if own is env else "FE-SEM-1", p.stderr, re.M):
            refused.append(command)
            continue
        if p.returncode or not re.search(r"^warning[\[:]", p.stderr, re.M):
            raise ValueError(f"{command} --allow-warnings: exit {p.returncode} {p.stderr.strip()[:300]}")
        result = json.loads(invoke(args.oracle, "run", sierra, *flags, env=env))
        runs.append((result["status"], result["values"]))
    if len(refused) == 1:
        raise ValueError(f"with --allow-warnings only {refused[0]} refuses the program")
    if not refused and runs[0] != runs[1]:
        raise ValueError(f"with allowed warnings the official program gives {runs[0]}, the native one {runs[1]}")


def evaluate(case: Project, args: argparse.Namespace, work: Path) -> list[str]:
    directory = work / case.name
    materialize(case, directory)
    source = directory / case.scarb if case.scarb else directory
    env = dict(os.environ, HC_CORELIB=str(args.corelib))
    native = dict(env, HC_ORACLE=str(work / "nonexistent-oracle"))
    if not (case.indexed or args.full_corelib):
        native.pop("HC_CORELIB", None)
    errors = []
    for mode, flags in (("metered", []), ("unmetered", ["--no-gas"])):
        expected = case.unmetered if flags and case.unmetered is not None else case.expected
        reference = directory / f"{mode}_oracle.json"
        local = directory / f"{mode}_native.json"
        try:
            invoke(args.oracle, "compile", directory, "-o", reference, *flags,
                   env=env, reject=expected is None, warning=case.warning, error=case.error)
            native_result = invoke(
                args.hs, "compile-cairo", source, "-o", local, "--frontend", "native", *flags,
                env=native, reject=expected is None, native=True,
            )
            if expected is None:
                if case.error in {"E2115", "E2116"} and b"nopanic" not in native_result:
                    raise ValueError("native diagnostic did not identify the nopanic obligation")
                if case.error == "E2143" and b"E2143" not in native_result:
                    raise ValueError("native diagnostic did not identify the inline obligation")
                if case.error in {"E3001", "E3002"}:
                    obligation = b"Copy" if case.error == "E3001" else b"Drop"
                    if obligation not in native_result:
                        raise ValueError(f"native diagnostic did not identify missing {obligation.decode()}")
                if case.warning in ALLOWED:
                    check_allowed(args, directory, source, mode, flags, env, native)
                continue
            if case.scarb and not flags:
                check_scarb_inputs(case, args.hs, directory, source, native)
            texts = []
            for sierra in (reference, local):
                # The program prints on the same stream, before the report.
                output = invoke(args.oracle, "run", sierra, *flags, env=env).decode()
                start = output.rindex("{\n  \"")
                texts.append(output[:start])
                result = json.loads(output[start:])
                values = tuple(int(v) for v in result["values"])
                if result["status"] != case.status or values != expected:
                    raise ValueError(f"{sierra.name}: expected {case.status} {expected}, got {result['status']} {values}")
            if texts[0] != texts[1] or case.printed not in texts[0] or bool(case.printed) != bool(texts[0]):
                raise ValueError(f"expected the text {case.printed!r}, got {texts[0]!r} and {texts[1]!r}")
        except (KeyError, OSError, subprocess.TimeoutExpired, ValueError) as error:
            errors.append(f"{case.name} {mode}: {str(error).replace(str(work), '$WORK')}")
    return errors


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("oracle", type=Path)
    parser.add_argument("hs", type=Path)
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--only", action="append", help="case name substring")
    parser.add_argument("--corelib", type=Path, default=Path(os.environ.get("HC_CORELIB", CACHE)))
    parser.add_argument("--full-corelib", action="store_true", help="enable the pinned index for every native case")
    args = parser.parse_args()
    projects = [*packages(), *workspaces(), *configurations(), *scarb_features(), *traits(), *projections(),
                *macros(), *fields_and_lints(), *nopanic(), *patterns(), *operators(), *ownership(), *closures(),
                *markers(), *nested_equality(), *ranges(), *iterators(), *builtins(), *clones(), *dereferences(),
                *callables(), *printing(), *snapshot_members()]
    cases = [case for case in projects
             if not args.only or any(label in case.name for label in args.only)]
    if not cases or args.jobs < 1 or len(cases) != len({case.name for case in cases}):
        parser.error("expected unique projects and positive case and job counts")
    with tempfile.TemporaryDirectory(prefix="hc-projects-") as tmp, ThreadPoolExecutor(args.jobs) as pool:
        results = list(pool.map(lambda case: evaluate(case, args, Path(tmp)), cases))
    for errors in results:
        for error in errors:
            print(error, file=sys.stderr)
    failed = sum(bool(errors) for errors in results)
    negatives = sum(case.expected is None and case.unmetered is None for case in cases)
    positives = sum(case.expected is not None for case in cases)
    mixed = len(cases) - positives - negatives
    suffix = f", {mixed} mode-dependent" if mixed else ""
    print(f"native projects: {len(cases) - failed}/{len(cases)} agreed in both gas modes "
          f"({positives} execution cases, {negatives} diagnostics{suffix})")
    return 1 if failed else 0


if __name__ == "__main__":
    raise SystemExit(main())
