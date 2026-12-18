"""Differential checks for native Cairo packages, patterns, traits and field updates.

Usage: python3 -I tools/check_projects.py HC_ORACLE HC_HS [--jobs 2]

Each fixture is materialized outside the checkout. The pinned frontend and
independent native compiler both read the same Cairo sources. Local Scarb
packages have an equivalent cairo_project.toml for the pinned oracle. The
oracle must compile each positive case and execute its main function with
the expected output. Invalid inputs must produce actual compiler diagnostics.
"""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field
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

CACHE = Path.home() / ".cache" / "hairy-cairo" / f"cairo-{UPSTREAM_VERSION}" / "corelib" / "src"


@dataclass(frozen=True)
class Project:
    name: str
    source: str
    expected: tuple[int, ...] | None = None
    files: dict[str, str] = field(default_factory=dict)
    features: tuple[str, ...] = ()
    config: str = ""
    edition: str = "2024_07"
    unmetered: tuple[int, ...] | None = None
    indexed: bool = False
    scarb: str | None = None
    root: str = "src"
    warning: str | None = None
    error: str | None = None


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


def traits() -> Iterator[Project]:
    identity = "trait Identity<T> { fn id(self: T) -> T; }\n"
    generic = identity + "impl Generic<T> of Identity<T> { fn id(self:T) -> T { self } }\n"
    single = identity + "impl NumId of Identity<u32> { fn id(self:u32) -> u32 { self } }\n"
    ambiguous = single + "impl Inc of Identity<u32> { fn id(self:u32) -> u32 { self + 1 } }\n"
    named = "fn invoke<T, impl I:Identity<T>>(x:T) -> T { I::id(x) }\n"
    convert = """
        trait Convert<T> { type Out; fn convert(self:T) -> Self::Out; }
        impl Id<A> of Convert<A> {
            type Out = A;
            fn convert(self:A) -> A { self }
        }
    """
    main = "fn main() -> u32 { invoke(7_u32) }"
    yield Project("trait/generic", generic + "fn main() -> u32 { 7_u32.id() }", (7,))
    yield Project("trait/qualified", generic + "fn main() -> u32 { Identity::<u32>::id(8) }", (8,))
    yield Project("trait/impl_args", generic + "fn main() -> u32 { Generic::<u32>::id(9) }", (9,))
    yield Project("trait/impl_alias", generic + "impl Alias = Generic<u32>; fn main() -> u32 { Alias::id(10) }", (10,))
    yield Project("trait/named", generic + named + main, (7,))
    yield Project("trait/named_type", generic + named + "fn main() -> u32 { invoke::<T: u32>(7) }", (7,))
    yield Project("trait/anonymous", single + "fn invoke<T, +Identity<T>>(x:T) -> T { x.id() }" + main, (7,))
    yield Project("trait/explicit", ambiguous + named + """
        fn main() -> (u32,u32) { (invoke::<u32, NumId>(7), invoke::<u32, Inc>(7)) }
    """, (7, 8))
    yield Project("trait/default", """
        trait Id<T> { fn id(self:T) -> T { self } }
        impl Impl<A> of Id<A> {}
        fn main() -> u32 { 13_u32.id() }
    """, (13,))
    yield Project("trait/snapshot", """
        trait Read<T> { fn read(self:@T) -> T; }
        impl Reader<T, +Copy<T>> of Read<T> { fn read(self:@T) -> T { *self } }
        fn main() -> u32 { 31_u32.read() }
    """, (31,))
    yield Project("trait/method_args", """
        trait Pair<T> { fn pair<U>(self:T, other:U) -> (T,U); }
        impl Impl<A> of Pair<A> { fn pair<U>(self:A, other:U) -> (A,U) { (self, other) } }
        fn main() -> (u32,u64) { 7_u32.pair::<u64>(2) }
    """, (7, 2))
    yield Project("trait/in_module", """
        mod foo { pub trait Identity<T> { fn id(self:T) -> T; }
                  impl Id<T> of Identity<T> { fn id(self:T) -> T { self } } }
        use foo::Identity as Id;
        fn main() -> u32 { 7_u32.id() }
    """, (7,))
    yield Project("trait/generated", """
        #[generate_trait]
        impl Twice of Double { fn twice(mut self:u32) -> u32 { self += self; self } }
        fn main() -> u32 { 4_u32.twice() }
    """, (8,))
    yield Project("trait/associated", convert + "fn invoke<T, impl I: Convert<T>>(x:T) -> I::Out { I::convert(x) }"
                  + main, (7,))
    yield Project("trait/associated_input", convert + """
        fn invoke<T, impl I: Convert<T>, +Drop<T>>(x:T, y:I::Out) -> I::Out { y }
        fn main() -> u32 { invoke(7_u32, 3) }
    """, (3,))
    constrained = "fn invoke<T, impl I: Convert<T>[Out: T]>(x:T) -> T { I::convert(x) }" + main
    negative = """
        trait Marker<T> { fn read(self:T) -> T; }
        impl None<T, -Identity<T>> of Marker<T> { fn read(self:T) -> T { self } }
        fn main() -> u32 { 7_u32.read() }
    """
    yield Project("trait/constraint", convert + constrained, (7,), features=("associated_item_constraints",))
    yield Project("trait/negative", identity + negative, (7,), features=("negative_impls",))
    yield Project("reject/constraint_disabled", convert + constrained)
    yield Project("reject/negative_disabled", identity + negative)
    yield Project("reject/negative_function", identity + "fn invoke<T, -Identity<T>>(x:T) -> T { x }" + main,
                  features=("negative_impls",))
    yield Project("reject/negative_violated", single + negative, features=("negative_impls",))
    yield Project("reject/alias_type", generic + "impl Alias = Generic<u32>; fn main() -> u64 { Alias::id(7_u64) }")
    yield Project("reject/trait_ambiguous", ambiguous + "fn main() -> u32 { 7_u32.id() }")
    yield Project("reject/trait_missing", identity + "impl NumId of Identity<u32> {} fn main() {}")
    yield Project("reject/trait_type", identity + """
        impl NumId of Identity<u32> { fn id(self:u64) -> u64 { self } }
        fn main() -> u64 { 7_u64.id() }
    """)
    yield Project("reject/trait_qualifier", generic + "fn main() -> u32 { Identity::<u64>::id(7_u32) }")


def projections() -> Iterator[Project]:
    head = """
        #[derive(Copy, Drop)] struct Pair { a:u32, b:u32 }
        #[derive(Copy, Drop)] struct Outer { inner:Pair, tag:u32 }
        fn increment(ref x:u32, k:u32) -> u32 { x += k; x }
        fn bump(ref x:u32, ref y:u32) -> u32 { x += 1; y += x; x + y }
        fn main() -> (u32,u32,u32) {
            let mut outer = Outer { inner:Pair { a:2, b:4 }, tag:9 };
    """
    tail = "\n (outer.inner.a, outer.inner.b, outer.tag) }"
    operations = [
        ("field/compound", "outer.inner.a += 9; outer.inner.b *= outer.tag; outer.tag = outer.inner.a;", (11, 36, 11)),
        ("field/nested", "outer.tag = increment(ref outer.inner.a, outer.inner.b);", (6, 4, 6)),
        ("field/disjoint", "outer.tag = bump(ref outer.inner.a, ref outer.inner.b);", (3, 7, 10)),
        ("field/disjoint_levels", "outer.inner.b = bump(ref outer.inner.a, ref outer.tag);", (3, 15, 12)),
        ("field/nested_arg", "outer.tag = increment(ref outer.inner.a, increment(ref outer.inner.a, 2));", (8, 4, 8)),
        ("field/same", "outer.tag = bump(ref outer.inner.a, ref outer.inner.a);", (5, 4, 8)),
        ("reject/immutable_field", "let local = outer; local.tag = 5;", None),
        ("reject/snapshot_field", "let mut local = @outer; local.tag = 5;", None),
        ("reject/field_type", "outer.inner.a = 4_u64;", None),
    ]
    for name, operation, expected in operations:
        yield Project(name, head + operation + tail, expected)
    yield Project("field/noncopy", """
        #[derive(Drop)] struct Bag { data: Array<u32>, count:u32 }
        fn add(ref bag:Bag, value:u32) { bag.data.append(value); bag.count += 1; }
        fn main() -> (u32,u32) {
            let mut b = Bag { data:array![], count:0 };
            add(ref b, 7); add(ref b, 8);
            (b.count, b.data.pop_front().unwrap())
        }
    """, (2, 7))
    yield Project("field/method", """
        #[derive(Copy,Drop)] struct Pair { a:u32, b:u32 }
        #[generate_trait]
        impl Inc of Increment { fn bump(ref self:u32) { self += 1; } }
        fn main() -> u32 { let mut p = Pair {a:1, b:2}; p.b.bump(); p.b }
    """, (3,))
    yield Project("field/overlap", """
        #[derive(Copy,Drop)] struct Pair { a:u32, b:u32 }
        fn mutate(ref x:Pair, ref y:u32) { x.a = 1; x.b = 3; y = 2; }
        fn main() -> (u32,u32) { let mut p = Pair { a:8, b:7 }; mutate(ref p, ref p.a); (p.a,p.b) }
    """, (2, 3))


def macros() -> Iterator[Project]:
    gate = '#[feature("deprecated-consteval-int-macro")] '
    expression = "consteval_int!((7&3)^5)"
    yield Project("macro/consteval", gate + "fn main()->u32 { " + expression + " }", (6,))
    yield Project("macro/consteval_module", gate + "mod child; fn main()->u32 { child::value() }", (6,), {
        "src/child.cairo": "pub fn value()->u32 { " + expression + " }",
    })
    yield Project("macro/consteval_statement", "fn main()->u32 { " + gate + "let n=" + expression + "; n }", (6,))
    yield Project("reject/consteval_ungated", "fn main()->u32 { " + expression + " }", warning="E2200")
    yield Project("reject/consteval_adjacent", gate + "const N:u32=2; fn main()->u32 { "
                  + expression + " }", warning="E2200")
    yield Project("reject/consteval_feature_shape", "#[feature(1)] fn main()->u32 { 3 }", error="E2152")
    flag = ("user_defined_inline_macros",)
    twice = "macro twice { ($x:expr) => { $x * 2 }; } "
    sum_macro = "macro sum { ($($x:expr),*) => { 0 $(+ $x)* }; } "
    convert = """
        trait FromNum<T> { fn from_num(self:T) -> u32; }
        macro implement {
            ($impl_name:ident, $item:ident) => {
                impl $impl_name of $defsite::FromNum<$item> {
                    fn from_num(self:$item) -> u32 { self.into() }
                }
            };
        }
        implement!(FromByte, u8);
        implement!(FromShort, u16);
        fn main() -> u32 { 3_u8.from_num() + 7_u16.from_num() }
    """
    yield Project("macro/precedence", twice + "fn main() -> u32 { twice!(1 + 2) }", (5,), features=flag)
    yield Project("macro/arguments", """
        macro classify {
            (named $x:ident) => { $x + 1 };
            ($x:expr, $y:expr) => { ($x) + ($y) };
        }
        fn main() -> (u32, u32) { let n = 6; (classify!(named n), classify!(2 * 5, 9)) }
    """, (7, 19), features=flag)
    yield Project("macro/repetition", sum_macro + """
        fn main() -> (u32, u32, u32) { (sum!(), sum!(1, 3, 9), sum!(1, 3, 9,)) }
    """, (0, 13, 13), features=flag)
    yield Project("macro/optional", """
        macro optional { ($($x:expr)?) => { 9 $(+ $x)? }; }
        fn main() -> u32 { optional!() + optional!(2) }
    """, (20,), features=flag)
    yield Project("macro/recursive", """
        macro count {
            [] => { 0 };
            [$head:expr $(, $tail:expr)*] => { 1 + $defsite::count![$($tail),*] };
        }
        fn main() -> u32 { count![1, 2, 3 + 4, 5] }
    """, (4,), features=flag)
    yield Project("macro/defsite", """
        mod helpers;
        use helpers::plus as add;
        fn helper(x:u32) -> u32 { x + 2 }
        fn main() -> (u32, u32) { (add!(10), helper(10)) }
    """, (14, 12), {"src/helpers.cairo": """
        fn helper(x:u32) -> u32 { x + 4 }
        pub macro plus { ($n:expr) => { $defsite::helper($n) }; }
    """}, features=flag)
    yield Project("macro/callsite", """
        macro read { () => { { let x = 3_u32; $callsite::x + x } }; }
        fn main() -> u32 { let x = 11_u32; read!() }
    """, (14,), features=flag)
    yield Project("macro/builtin", """
        macro items { [$($v:expr),*] => { array![$($v),*] }; }
        fn main() -> u32 { let mut x = items![7_u32,9_u32]; x.pop_front().unwrap() }
    """, (7,), features=flag, indexed=True)
    yield Project("macro/statement", """
        macro make { ($name:ident) => { expose!(let $name = 7_u32;); }; }
        macro local { () => { let tmp = 8_u32; tmp * 2 }; }
        fn main() -> (u32, u32) { make!(answer); (answer, { local!() }) }
    """, (7, 16), features=flag)
    yield Project("macro/items", """
        macro local {
            ($name:ident) => {
                fn private_value() -> u32 { 4 }
                expose! { fn $name() -> u32 { private_value() + 1 } }
            };
        }
        local!(get);
        fn main() -> u32 { get() }
    """, (5,), features=flag)
    yield Project("macro/generate_impls", convert, (10,), features=flag)
    yield Project("reject/macro_disabled", twice + "fn main() -> u32 { twice!(1) }")
    yield Project("reject/macro_no_match", twice + "fn main() -> u32 { twice!() }", features=flag)
    yield Project("reject/macro_unbound", "macro bad { ($x:expr) => { $missing }; } fn main() -> u32 { bad!(7) }",
                  features=flag)
    yield Project("reject/macro_cross", """
        macro mix { ([$($x:expr),*], [$($y:expr),*]) => { 0 $(+ $x + $y)* }; }
        fn main() -> u32 { mix!([1],[2]) }
    """, features=flag)
    yield Project("reject/macro_leak", """
        macro temp { () => { let x = 7_u32; }; }
        fn main() -> u32 { temp!(); x }
    """, features=flag)
    yield Project("reject/macro_capture", """
        macro temp { () => { x }; }
        fn main() -> (u32,u32) { let x = 7_u32; (temp!(), x) }
    """, features=flag)


def fields_and_lints() -> Iterator[Project]:
    pair = "#[derive(Copy,Drop)] struct Pair { a:u32,b:u32 }\n"
    build = "fn main() -> (u32,u32) { let x=Pair { a:2,b:7 }; let y=Pair { "
    tail = " }; (y.a,y.b) }"
    for name, fragment, values in (
        ("field/update", "a:13, ..x", (13, 7)),
        ("field/update_none", "..x", (2, 7)),
        ("reject/update_all", "a:13, b:7, ..x", None),
        ("reject/update_order", "..x, b:13", None),
        ("reject/update_type", "a:x.a, ..1_u32", None),
    ):
        yield Project(name, pair + build + fragment + tail, values)
    yield Project("field/update_ordered", pair + """
        fn next(ref n:u32) -> u32 { n += 1; n }
        fn base(ref n:u32) -> Pair { Pair { a:0, b:next(ref n) } }
        fn main() -> (u32,u32,u32) {
            let mut n=10;
            let p = Pair { a:next(ref n), ..base(ref n) };
            (p.a,p.b,n)
        }
    """, (11, 12, 12))
    yield Project("field/update_noncopy", """
        #[derive(Drop)] struct Bag { data:Array<u32>, count:u32 }
        fn main() -> (u32,u32) {
            let b = Bag { data:array![7], count:2 };
            let mut x = Bag { count:1, ..b };
            (x.count, x.data.pop_front().unwrap())
        }
    """, (1, 7))
    private = """
        mod owner {
            #[derive(Copy, Drop)] pub struct Pair { pub a:u32, b:u32 }
            pub fn get() -> Pair { Pair { a:2, b:7 } }
        }
    """
    yield Project("field/wildcard", private + "fn main()->u32 { let owner::Pair { a, .. } = owner::get(); a }", (2,))
    yield Project("field/legacy", private + "fn main()->u32 { owner::get().b }", (7,), edition="2023_10")
    yield Project("reject/private_read", private + "fn main()->u32 { owner::get().b }")
    yield Project("reject/private_ctor", private + "fn main()->u32 { owner::Pair { a:2, b:1 }.a }")
    yield Project("reject/private_update", private + "fn main()->u32 { owner::Pair { a:2, ..owner::get() }.a }")
    yield Project("reject/private_pattern", private + "fn main()->u32 { let owner::Pair { b, .. } = owner::get(); b }")
    yield Project("lint/shadow", "fn main()->u32 { let x = 2_u32; let x = x + 5; x }", (7,))
    yield Project("lint/allow", "#[allow(unused_variables)] fn main()->u32 { let x = 3_u32; 7 }", (7,))
    yield Project("lint/impl_param", """
        fn ignore<T, impl D:Drop<T>>(x:T) -> u32 { 7 }
        fn main()->u32 { ignore(3_u32) }
    """, (7,))
    for name, body in (
        ("unused", "let x = 2_u32; 7"),
        ("shadowed", "let x = 2_u32; let x = 3_u32; x"),
        ("nested", "let x = 2_u32; let y = { let x = 3_u32; x }; y"),
        ("unused_tuple", "let (a,b) = (1_u32,2_u32); a"),
        ("unused_pattern", "let e = Some(3_u32); match e { Some(x) => 3, None => 0 }"),
        ("unused_closure", "let f = |x:u32| 2_u32; f(5)"),
    ):
        yield Project("reject/" + name, "fn main() -> u32 { " + body + " }", warning="E0001")
    yield Project("reject/unused_const", "fn main()->u32 { const UNREAD:u32 = 7; 2 }", warning="E2070")
    yield Project("reject/unused_import", "use core::array::ArrayTrait; fn main()->u32 { 2 }", warning="E2100")
    local = "mod m { pub fn f() -> u32 { 2 } } "
    imported = "use m::f; fn main()->u32 { 3 }"
    yield Project("reject/local_import", local + imported, warning="E2100")
    yield Project("lint/allowed_import", local + "#[allow(unused_imports)] " + imported, (3,))
    yield Project("lint/legacy_import", local + imported, (3,), edition="2023_10")


def nopanic() -> Iterator[Project]:
    """Source contracts are checked before the final panic ABI is inferred."""
    trait = "trait Q<T> { fn q(self:T)->T nopanic; } impl W of Q<u32> { fn q(self:u32)->u32 nopanic { self } } "
    weaker = trait.replace("->T nopanic;", "->T;")
    generic = "fn call<T, +Q<T>>(x:T)->T nopanic { x.q() } "
    yield Project("nopanic/trait", trait + generic + "fn main()->u32 nopanic { call(7_u32) }", (7,))
    yield Project("nopanic/generic", """
        #[inline(always)] fn id<T>(x:T) -> T nopanic { x }
        fn main()->u32 nopanic { id(11) }
    """, (11,))
    yield Project("nopanic/method", """
        fn main() -> u32 nopanic {
            let mut a = array![3_u32];
            a.append(9);
            match a.pop_front() { Some(x) => x, None => 0 }
        }
    """, (3,))
    yield Project("nopanic/boolean", "fn main()->bool nopanic { true && false || true }", (1,))
    yield Project("nopanic/box", "fn main()->u32 nopanic { BoxTrait::new(3).unbox() }", (3,))
    yield Project("nopanic/auto_snapshot", "fn main()->u32 nopanic { let b=BoxTrait::new(3_u32); *b.as_snapshot().unbox() }", (3,))
    yield Project("nopanic/snapshot", "fn main()->u32 nopanic { let a=3_u32; *(@a) }", (3,))
    yield Project("nopanic/extern", """
        extern fn felt252_add(a:felt252,b:felt252)->felt252 nopanic;
        extern fn felt252_sub(a:felt252,b:felt252)->felt252 nopanic;
        extern fn felt252_mul(a:felt252,b:felt252)->felt252 nopanic;
        fn main()->(felt252,felt252,felt252) nopanic {
            (felt252_add(2,3), felt252_sub(8,3), felt252_mul(2,3))
        }
    """, (5, 5, 6))
    yield Project("nopanic/assign", """
        fn swap(ref x:felt252, ref y:felt252) nopanic { let t=x; x=y; y=t; }
        fn main()->(felt252,felt252) nopanic { let mut x=7; let mut y=2; swap(ref x, ref y); (x,y) }
    """, (2, 7))
    for name, source in (
        ("assign_op", "fn add(ref x:felt252) nopanic { x+=1; } fn main() {}"),
        ("operator", "fn main()->felt252 nopanic { 3+2 }"),
        ("negative", "fn main()->felt252 nopanic { let x=3; -x }"),
        ("comparison", "fn main()->bool nopanic { 3_u32==3 }"),
        ("unary", "fn main()->bool nopanic { !true }"),
        ("unused_generic", "fn f<T,+Add<T>>(x:T,y:T)->T nopanic { x+y } fn main() {}"),
        ("plain_call", "fn f()->u32 { 3 } fn main()->u32 nopanic { f() }"),
        ("generic_call", "fn id<T>(x:T)->T { x } fn main()->u32 nopanic { id(1) }"),
        ("inline", "#[inline(always)] fn f()->u32 { 3 } fn main()->u32 nopanic { f() }"),
        ("dead_call", "fn f()->u32 { 3 } fn main()->u32 nopanic { if false { f() } else { 1 } }"),
        ("closure", "fn main()->u32 nopanic { let f=|x:u32| nopanic { x }; f(2) }"),
        ("trait", weaker + "fn main()->u32 nopanic { 2_u32.q() }"),
        ("impl", weaker + "fn main()->u32 nopanic { W::q(2) }"),
        ("witness", weaker + generic + "fn main()->u32 nopanic { call(2_u32) }"),
        ("unwrap", "fn main()->u32 nopanic { Some(3).unwrap() }"),
        ("array_len", "fn main()->u32 nopanic { let a=array![3_u32]; a.len() }"),
        ("cast", "fn main()->felt252 nopanic { 3_u32.into() }"),
        ("iterator", "fn main()->u32 nopanic { for _ in 0_u32..3 {} 1 }"),
    ):
        yield Project("reject/nopanic_" + name, source, error="E2115")
    yield Project("reject/nopanic_extern", "extern fn op(x:u32)->u32; fn main()->u32 { 3 }", error="E2116")


def patterns() -> Iterator[Project]:
    """Exercise first-match order, binding scope, ownership and side effects."""
    yield Project("pattern/ordered_products", """
        fn pick(x: (Option<u32>, Option<u32>)) -> u32 {
            match x {
                (Some(0), Some(n)) => n + 100,
                (Some(n), _) | (_, Some(n)) => n,
                (None, None) => 50,
            }
        }
        fn main() -> (u32, u32, u32, u32) {
            (pick((Some(0),Some(4))), pick((Some(7),Some(9))),
             pick((None,Some(3))), pick((None,None)))
        }
    """, (104, 7, 3, 50))
    yield Project("pattern/nested_arms", """
        fn choose(x: Option<Option<u32>>) -> u32 {
            match x {
                Some(Some(1)) | Some(Some(2)) => 30,
                Some(Some(y)) => y,
                Some(None) => 20,
                None => 10,
            }
        }
        fn main() -> (u32, u32, u32, u32) {
            (choose(Some(Some(2))), choose(Some(Some(5))), choose(Some(None)), choose(None))
        }
    """, (30, 5, 20, 10))
    yield Project("pattern/struct_payload", """
        #[derive(Copy,Drop)]
        struct Entry { key: u32, value: Option<u32> }
        fn pick(e: Option<Entry>) -> u32 {
            match e {
                Some(Entry {key: 9, value: Some(x)}) => x,
                Some(Entry {key, ..}) => key,
                None => 0,
            }
        }
        fn main() -> (u32, u32, u32) {
            (pick(Some(Entry {key:9, value:Some(17)})), pick(Some(Entry {key:8, value:None})), pick(None))
        }
    """, (17, 8, 0))
    yield Project("pattern/snapshot_binding", """
        #[derive(Copy,Drop)]
        enum Token { Pair: (u32, u32), End }
        fn read(t: @Token) -> u32 {
            match t {
                Token::End => 7,
                other => match other { Token::Pair((x,y)) => *x + *y, _ => 0 },
            }
        }
        fn main() -> (u32, u32) { (read(@Token::End), read(@Token::Pair((2,3)))) }
    """, (7, 5))
    yield Project("pattern/non_copy", """
        fn take(value: Option<Option<Array<u32>>>) -> u32 {
            match value { Some(Some(mut a)) => a.pop_front().unwrap(), _ => 0 }
        }
        fn main() -> (u32, u32) { (take(Some(Some(array![7]))), take(Some(None))) }
    """, (7, 0))
    yield Project("pattern/one_evaluation", """
        fn next(ref n: u32) -> (Option<u32>, bool) { n+=1; (Some(n), n==1) }
        fn main() -> (u32,u32,u32) {
            let mut n=0;
            let a = match next(ref n) {
                (Some(0),true) => 5,
                (Some(v),true) | (Some(v),false) => v + 10,
                _ => 99,
            };
            let b = if let (Some(v), false) = next(ref n) && v > 1 { v } else { 9 };
            (a,b,n)
        }
    """, (11, 2, 2))
    yield Project("pattern/let_chain", """
        fn inc(ref n: u32) -> Option<u32> { n+=1; Some(n) }
        fn test(x: Option<Option<u32>>, ref n: u32) -> u32 {
            if let Some(inner) = x && let Some(v) = inner && v > 3 && let Some(k) = inc(ref n) {
                v + k
            } else { 0 }
        }
        fn main() -> (u32, u32, u32, u32, u32) {
            let mut n=0;
            (test(None,ref n), test(Some(None),ref n), test(Some(Some(2)),ref n),
             test(Some(Some(6)),ref n), n)
        }
    """, (0, 0, 0, 7, 1))
    yield Project("pattern/let_else", """
        fn pick(x:(Option<u32>,Option<u32>)) -> u32 {
            let (Some(a),Some(b))=x else {return 17;};
            a+b
        }
        fn main() -> (u32,u32,u32) {
            (pick((Some(7),Some(4))), pick((Some(1),None)), pick((None,Some(3))))
        }
    """, (11, 17, 17))
    yield Project("pattern/while_let", """
        fn main() -> (u32, u32, u32) {
            let mut a=array![1_u32,2,3,4,5];
            let mut b=array![2_u32,3,4];
            let mut s=0;
            while let (Some(x),Some(y))=(a.pop_front(),b.pop_front()) {
                if x == 2 { continue; }
                s+=x*y;
            }
            (s,a.len(),b.len())
        }
    """, (14, 1, 0))
    yield Project("pattern/alias_reuse", """
        #[derive(Copy,Drop)]
        enum Bit { Off, On }
        use Bit::{On,Off};
        fn inspect(pair: (Bit,Bit)) -> u32 {
            match pair { (On,On) => 2, (On,Off) | (Off,On) => 1, (Off,Off) => 0 }
        }
        fn main() -> (u32, u32) { (inspect((On,On)), inspect((Off,On))) }
    """, (2, 1))
    yield Project("pattern/irrefutable_array", """
        fn main() -> u32 { let [x,y]=[3,4]; x+y }
    """, (7,))
    choices = "#[derive(Copy, Drop)] enum Choice { A:u32, B:u32, C } "
    for name, arms, code in (
        ("missing_binding", "Choice::A(a)|Choice::B(_)=>a,_=>0", "E2048"),
        ("different_binding", "Choice::A(_x)|Choice::B(_y)=>1,_=>0", "E2048"),
        ("mut_binding", "Choice::A(mut x)|Choice::B(x)=>x,_=>0", "E2040"),
        ("missing_arm", "Choice::A(x)=>x,Choice::B(_)=>1", "E3004"),
        ("guard", "Choice::A(x) if x>2 => x, _=>0", "E1001"),
    ):
        source = choices + "fn main()->u32 { match Choice::A(3) { " + arms + " } }"
        yield Project("reject/pattern_" + name, source, error=code)
    for name, body, code in (
        ("numeric_suffix", "match 3_u32 {3_u64=>1,_=>0}", "E2302"),
        ("numeric_snapshot", "match @3_u32 {3=>1,_=>0}", "E2315"),
        ("numeric_missing", "match 3_u32 {3=>1}", "E3004"),
        ("missing_pair", "match (true,false) {(true,_)=>1,(_,true)=>2}", "E3004"),
        ("array_match", "match [3_u32,4] { [a,b]=>a+b }", "E3004"),
        ("let_else_nonexit", "let Some(v)=Some(2) else {1}; v", "E2195"),
        ("refutable_let", "let Some(v)=Some(2); v", "E3010"),
        ("while_guard", "while let Some(x)=Some(1_u32) && x<2 {break;} 0", "E2000"),
        ("local_variant", "use core::option::Option::Some; Some(7).unwrap()", "E2075"),
    ):
        yield Project("reject/pattern_" + name, "fn main()->u32 {" + body + "}", error=code)
    yield Project("reject/pattern_binding_types", """
        #[derive(Copy, Drop)] enum Choice { A:u32, B:u64 }
        fn main()->u32 { match Choice::A(3) {Choice::A(_x) | Choice::B(_x) => 1} }
    """, error="E2039")
    yield Project("reject/pattern_after_move", """
        fn read(x:Option<Option<Array<u32>>>) -> u32 {
            match x {
                Some(None) => 0,
                other => { let mut a=other.unwrap().unwrap(); a.pop_front().unwrap() },
            }
        }
        fn main()->u32 { read(Some(Some(array![7]))) }
    """, error="E3001")
    for name, body, code in (
        ("hidden_arm", "match (true,false) {(true,_)=>1,(true,true)=>2,_=>0}", "E3004"),
        ("duplicate", "match Some(2_u32) { Some(_)=>1, Some(2)=>3, None=>0 }", "E3004"),
        ("unreachable_else", "if let true|false = true {1} else {0}", "E3004"),
        ("unreachable_let_else", "let x=1 else {return 2;}; x", "E3004"),
        ("missing_payload", "match Some(4_u32) { Some=>1, None=>0 }", "E2192"),
        ("after_if", "if let (x,y)=(1,2) {return x+y;} 7", "E3000"),
        ("after_return", "return 1; 2", "E3000"),
        ("after_break", "loop {break 3; continue;}", "E3000"),
    ):
        yield Project("reject/pattern_" + name, "fn main()->u32 {" + body + "}", warning=code)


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
                continue
            if case.scarb and not flags:
                check_scarb_inputs(case, args.hs, directory, source, native)
            for sierra in (reference, local):
                result = json.loads(invoke(args.oracle, "run", sierra, *flags, env=env))
                values = tuple(int(v) for v in result["values"])
                if result["status"] != "success" or values != expected:
                    raise ValueError(f"{sierra.name}: expected {expected}, got {result['status']} {values}")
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
                *macros(), *fields_and_lints(), *nopanic(), *patterns()]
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
    negatives = sum(case.expected is None for case in cases)
    print(f"native projects: {len(cases) - failed}/{len(cases)} agreed in both gas modes "
          f"({len(cases) - negatives} execution cases, {negatives} diagnostics)")
    return 1 if failed else 0


if __name__ == "__main__":
    raise SystemExit(main())
