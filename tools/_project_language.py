"""Native Cairo language fixtures shared by the project conformance runner.

Each positive case describes concrete VM results. Rejection cases can
require a particular pinned diagnostic to keep the negative test focused.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Iterator

from _common import UPSTREAM_VERSION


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
    status: str = "success"
    printed: str = ""


def traits() -> Iterator[Project]:
    numeric = "use core::num::traits::{Zero, One};\n"
    yield Project("trait/identity_values", numeric + """
        fn main()->(bool,bool,u32,felt252) {
            let z:u256 = Zero::zero();
            let one:i128 = One::one();
            (z.is_zero(), one.is_non_zero(), One::<u32>::one(), Zero::zero())
        }
    """, (1,1,1,0))
    yield Project("trait/identity_bound", """
        use core::num::traits::*;
        fn zero<T, +Zero<T>>()->T { Zero::zero() }
        fn check<T, impl I:One<T>>(x:@T)->bool { I::is_one(x) }
        fn main()->(u32,bool) { (zero::<u32>(), check(@1_u64)) }
    """, (0,1))
    yield Project("trait/identity_qualified", """
        fn test<T, +Drop<T>, +core::num::traits::Zero<T>>(x:T)->bool { x.is_non_zero() }
        fn main()->bool { test(9_u256) }
    """, (1,))
    yield Project("trait/identity_late", """
        use core::num::traits::One;
        fn main()->bool { let x = One::one(); let b = x.is_one(); let _:u32 = x; b }
    """, (1,))
    yield Project("trait/identity_bare", "fn main()->bool { 3_u32.is_zero() }", error="E0002")
    yield Project("trait/identity_argument", """
        use core::num::traits::Zero;
        fn main()->bool { Zero::is_zero(0_u128) }
    """, error="E2041")
    yield Project("trait/identity_missing_bound", """
        use core::num::traits::One;
        fn missing<T>()->T { One::one() }
        fn main()->u32 { missing::<u32>() }
    """, error="E2311")
    into = """
        #[derive(Copy, Drop)] struct Count { n:u128 }
        impl AsCount of Into<u128,Count> {
            fn into(self:u128)->Count { Count { n:self + 3 } }
        }
    """
    yield Project("trait/conversion_wide_mul", into + """
        use core::num::traits::WideMul;
        fn main()->(u128,u128,u128) {
            let value = 11_u128;
            let product = WideMul::wide_mul(9_u256, value.into());
            let custom:Count = value.into();
            (product.limb0, product.limb1, custom.n)
        }
    """, (99,0,14))
    yield Project("trait/conversion_late", into + """
        fn main()->(felt252,u128) {
            let a = 42_u128.into();
            let b = 4_u128.into();
            let custom:Count = b;
            (a, custom.n)
        }
    """, (42,7))
    yield Project("trait/conversion_wide_literals", """
        use core::num::traits::WideMul;
        fn main()->(u128,u128) {
            let a = WideMul::<u128,u128>::wide_mul(9, 11);
            let b = WideMul::wide_mul(7, 5_u128);
            (a.low,b.low)
        }
    """, (99,35))
    yield Project("trait/conversion_try", """
        #[derive(Copy, Drop)] struct Count { n:u32 }
        impl TryCount of TryInto<u32,Count> {
            fn try_into(self:u32)->Option<Count> { Some(Count { n:self + 1 }) }
        }
        fn main()->(u8,u32) {
            let a:Option<u8> = 21_u32.try_into();
            let b:Option<Count> = 22_u32.try_into();
            (a.unwrap(), b.unwrap().n)
        }
    """, (21,23))
    yield Project("trait/conversion_default", """
        #[derive(Copy, Drop)] struct Count { n:u32 }
        impl Initial of Default<Count> {
            fn default()->Count { Count { n:13 } }
        }
        fn main()->(u32,u32) {
            let mut xs:Array<u8> = Default::default();
            xs.append(9);
            let count:Count = Default::default();
            (xs.len(), count.n)
        }
    """, (1,13))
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
    module = """
        mod providers {
            pub trait Identity<T> { fn id(self:T) -> T; }
            pub impl Generic<T> of Identity<T> { fn id(self:T) -> T { self } }
        }
    """
    receiver = "fn main() -> u32 { 42_u32.id() }"
    for label, expose in [
        ("import", "use providers::Generic;"),
        ("alias", "impl Alias = providers::Generic<u32>;"),
        ("generic", "impl Alias<T> = providers::Generic<T>;"),
        ("distinct", "impl Alias = providers::Generic<felt252>;"),
        ("transitive", "impl Source = providers::Generic<u32>; impl Alias = Source;"),
    ]:
        yield Project(f"trait/open_impl_{label}", module + expose + receiver, (42,))
    yield Project("trait/open_impl_hidden", module + receiver, error="E0002")
    yield Project("trait/open_impl_static_type", module + """
        impl Alias = providers::Generic<felt252>;
        fn main()->u32 { Alias::id(42_u32) }
    """, error="E2041")
    serialize = """
        fn pack<T, +Serde<T>>(value:@T)->Array<felt252> {
            let mut data = array![];
            value.serialize(ref data);
            data
        }
    """
    yield Project("trait/serde_tuple", serialize + """
        fn main()->(u32,felt252,felt252) {
            let data = pack(@(12_u32, 31_u128));
            (data.len(), *data[0], *data[1])
        }
    """, (2, 12, 31))
    yield Project("trait/serde_no_witness", """
        #[derive(Drop)] struct Packet { n: u32 }
        fn need<T, +Serde<T>>(_value: @T) -> u32 { 1 }
        fn main()->u32 { need(@(Packet {n:9},11_u32)) }
    """, error="E2311")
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
    external = "#[allow(extern_outside_corelib)] extern fn" if UPSTREAM_VERSION == "2.22.0" else "extern fn"
    yield Project("nopanic/extern", """
        extern fn felt252_add(a:felt252,b:felt252)->felt252 nopanic;
        extern fn felt252_sub(a:felt252,b:felt252)->felt252 nopanic;
        extern fn felt252_mul(a:felt252,b:felt252)->felt252 nopanic;
        fn main()->(felt252,felt252,felt252) nopanic {
            (felt252_add(2,3), felt252_sub(8,3), felt252_mul(2,3))
        }
    """.replace("extern fn", external), (5, 5, 6))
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


def operators() -> Iterator[Project]:
    """Operator syntax, trait calls and explicit generic witnesses use the same impl."""
    score = "#[derive(Copy,Drop)] struct Score { n:u32 }\n"
    plus = "impl Plus of Add<Score> { fn add(lhs:Score,rhs:Score)->Score { Score{n:lhs.n+rhs.n+7} } }\n"
    pair = "(Score{n:2})+(Score{n:3})"
    duplicate = plus + plus.replace("Plus", "Other").replace("+7", "+9")
    kinds = (
        ("Add", "add", "+"), ("Sub", "sub", "-"), ("Mul", "mul", "*"),
        ("Div", "div", "/"), ("Rem", "rem", "%"),
        ("core::traits::BitAnd", "bitand", "&"), ("core::traits::BitOr", "bitor", "|"),
        ("core::traits::BitXor", "bitxor", "^"),
    )
    impls, uses = [], []
    for number, (trait, method, symbol) in enumerate(kinds, 1):
        impls.append(
            f"impl Op{number} of {trait}<Score> {{ fn {method}(lhs:Score,rhs:Score)->Score"
            f" {{ Score{{n:lhs.n+rhs.n+{number}}} }} }}"
        )
        uses.append(f"(a{symbol}b).n")
    yield Project("operator/binary", score + "\n".join(impls) +
                  "\nfn main()->(u32,u32,u32,u32,u32,u32,u32,u32) { "
                  "let a=Score{n:2}; let b=Score{n:3}; (" + ",".join(uses) + ") }",
                  tuple(range(6, 14)))
    yield Project("operator/unary", score + """
        impl Reverse of Neg<Score> { fn neg(a:Score)->Score { Score{n:a.n+1} } }
        impl Invert of Not<Score> { fn not(a:Score)->Score { Score{n:a.n+2} } }
        impl Flip of core::traits::BitNot<Score> { fn bitnot(a:Score)->Score { Score{n:a.n+3} } }
        fn main()->(u32,u32,u32) { let a=Score{n:3}; ((-a).n,(!a).n,(~a).n) }
    """, (4, 5, 6))
    yield Project("operator/comparisons", score + """
        impl Comparable of PartialOrd<Score> {
            fn lt(lhs:Score,rhs:Score)->bool {lhs.n>rhs.n}
            fn ge(lhs:Score,rhs:Score)->bool {lhs.n==rhs.n}
        }
        impl Equal of PartialEq<Score> {
            fn eq(lhs:@Score,rhs:@Score)->bool {*lhs.n+1==*rhs.n}
            fn ne(lhs:@Score,rhs:@Score)->bool {*lhs.n<*rhs.n}
        }
        fn main()->(bool,bool,bool,bool,bool,bool,bool,bool) {
            let a=Score{n:2}; let b=Score{n:3};
            (a<b,a<=b,a>b,a>=b,a==b,a!=b,@a!=@b,@@a==@@b)
        }
    """, (0, 0, 1, 0, 1, 1, 0, 1))
    yield Project("operator/equality_snapshot", """
        #[derive(Drop)]
        struct Entry { n:u32 }
        impl Equal of PartialEq<Entry> {
            fn eq(lhs:@Entry,rhs:@Entry)->bool {*lhs.n+1==*rhs.n}
        }
        fn main()->u32 {
            let a=Entry{n:2}; let b=Entry{n:3};
            if a==b && PartialEq::eq(@a,@b) { a.n+b.n } else { 0 }
        }
    """, (5,))
    yield Project("operator/assignment_alias", score + """
        #[derive(Copy, Drop)] struct Holder { value: Score }
        impl Inc of core::ops::AddAssign<Score,u32> {
            fn add_assign(ref self:Score,rhs:u32) {self.n+=rhs;}
        }
        fn tick(ref n:u32)->u32 {n+=5; 2}
        fn main()->(u32,u32,u32) {
            let mut h=Holder{value:Score{n:2}};
            h.value += tick(ref h.value.n);
            let mut n=2_u32;
            n += tick(ref n);
            let mut m=2_u32;
            m = m + tick(ref m);
            (h.value.n,n,m)
        }
    """, (9, 9, 4))
    impls, uses = [], []
    for number, (trait, method, symbol) in enumerate(kinds[:5], 1):
        impls.append(
            f"impl Assign{number} of core::ops::{trait}Assign<Score,u32> {{"
            f"fn {method}_assign(ref self:Score,rhs:u32) {{ self.n+=rhs+{number}; }} }}"
        )
        uses.append("s" + symbol + "=1;")
    yield Project("operator/assignment", score + "\n".join(impls) +
                  "\nfn main()->u32 {let mut s=Score{n:3}; " + "".join(uses) + " s.n}", (23,))
    yield Project("operator/generic", score + plus + """
        fn sum<T,+Add<T>>(a:T,b:T)->T {a+b}
        fn combine<T,+Add<T>>(a:T,b:T)->T {sum(a,b)}
        fn via_impl<T,impl I:Add<T>>(a:T,b:T)->T {I::add(a,b)}
        fn main()->(u32,u32,u32,u32) {
            let a=Score{n:2}; let b=Score{n:3};
            (combine(a,b).n,via_impl(a,b).n,sum(2,3),via_impl(2_u32,3))
        }
    """, (12, 12, 5, 5))
    yield Project("operator/explicit_witness", score + duplicate + """
        fn combine<T,impl I:Add<T>>(a:T,b:T)->T {a+b}
        fn call<T,impl I:Add<T>>(a:T,b:T)->T {Add::<T>::add(a,b)}
        fn main()->(u32,u32) {
            let a=Score{n:2}; let b=Score{n:3};
            (combine::<Score,Plus>(a,b).n,call::<Score,Other>(a,b).n)
        }
    """, (12, 14))
    yield Project("operator/generic_impl", """
        #[derive(Copy,Drop)] struct Wrapper<T> {value:T}
        impl Plus<T,+Add<T>> of Add<Wrapper<T>> {
            fn add(lhs:Wrapper<T>,rhs:Wrapper<T>)->Wrapper<T> {
                Wrapper{value:lhs.value+rhs.value}
            }
        }
        fn main()->u32 {(Wrapper{value:4_u32}+Wrapper{value:8_u32}).value}
    """, (12,))
    sibling = "mod ops { use super::Score; pub " + plus + " } "
    main = "fn main()->u32 {(" + pair + ").n}"
    yield Project("operator/scope", score + sibling + "use ops::Plus as Active; " + main, (12,))
    view = """
        impl Read of core::ops::IndexView<Score,u32> {
            type Target=u32;
            fn index(self:@Score,index:u32)->Self::Target { *self.n+index }
        }
    """
    mutable = """
        impl Pick of core::ops::Index<Score,u32> {
            type Target=u32;
            fn index(ref self:Score,index:u32)->u32 { self.n+=index; self.n+1 }
        }
    """
    yield Project("operator/index_view", score + view + """
        fn main()->(u32,u32,u32) {
            let entry=Score{n:2};
            (entry[4],(@entry)[3],core::ops::IndexView::index(@entry,5))
        }
    """, (6, 5, 7))
    yield Project("operator/index_mut", score + mutable + """
        #[derive(Copy, Drop)] struct Pair { a:Score, b:Score }
        fn main()->(u32,u32,u32) {
            let mut p=Pair{a:Score{n:2},b:Score{n:7}};
            let x=p.a[4];
            (x,p.a.n,p.b.n)
        }
    """, (7, 6, 7))
    old = """
        impl Inc of core::traits::AddEq<Score> {
            fn add_eq(ref self:Score,other:Score) {self.n+=other.n+1;}
        }
        fn main()->u32 {let mut s=Score{n:2};s+=Score{n:3};s.n}
    """
    yield Project("operator/legacy_assign", score + '#[feature("deprecated-op-assign-traits")]' + old, (6,))
    yield Project("operator/legacy_view", score + """
        #[feature("deprecated-index-traits")]
        impl Legacy of core::traits::IndexView<Score,u32,u32> {
            fn index(self:@Score,index:u32)->u32 {*self.n+index}
        }
        fn main()->u32 {let s=Score{n:3};s[2]}
    """, (5,))
    yield Project("operator/unsigned_not", """
        fn flip(x:u32)->u32 {~x}
        fn main()->(u8,u16,u32,u64,u128,u256) {
            (~6_u8,~6_u16,flip(6),~6_u64,~6_u128,~6_u256)
        }
    """, tuple(2**w - 7 for w in (8, 16, 32, 64, 128, 128)) + (2**128 - 1,))
    yield Project("operator/bytes31_equal", """
        fn same(a:bytes31,b:bytes31)->bool {a==b}
        fn main()->(bool,bool,bool,u8,u8) {
            let a:bytes31='hello'.try_into().unwrap();
            let b:bytes31='world'.try_into().unwrap();
            let text:ByteArray="Hello";
            (same(a,a),same(a,b),a!=b,a[0],text[0])
        }
    """, (1, 0, 1, 111, 72))
    yield Project("operator/generic_assignment", score + """
        impl Inc of core::ops::AddAssign<Score,u32> {
            fn add_assign(ref self:Score,rhs:u32) { self.n+=rhs; }
        }
        fn add<T,U,+core::ops::AddAssign<T,U>>(mut x:T,y:U)->T {x+=y; x}
        fn main()->u32 {add(Score{n:2},3_u32).n}
    """, (5,))
    yield Project("operator/inline_owner", """
        trait Identity<T> { fn id(self:T)->T; }
        impl Id<T,+Drop<T>> of Identity<T> {
            #[inline(always)]
            fn id(self:T)->T { self }
        }
        #[inline]
        fn identity<T,+Copy<T>>(x:T)->T { x }
        fn main()->u32 { identity(7_u32).id() }
    """, (7,))
    yield Project("reject/operator_legacy", score + old, warning="E2066")
    for name, src, code in (
        ("missing", main, "E2311"),
        ("duplicate", duplicate + main, "E2313"),
        ("out_of_scope", sibling + main, "E2311"),
        ("wrong_name", plus.replace("lhs", "l") + main, "E2036"),
        ("wrong_ref", plus.replace("lhs:", "ref lhs:") + main, "E2035"),
        ("wrong_type", plus.replace("rhs:Score", "rhs:u32").replace("rhs.n", "rhs")
         + "fn main()->u32{1}", "E2031"),
        ("qualifier", plus + "fn main()->u32{Add::<u32>::add(Score{n:2},Score{n:3}).n}", "E2041"),
        ("missing_bound", plus + "fn bad<T>(a:T,b:T)->T{a+b} fn main()->u32{1}", "E2311"),
        ("inferred_bound", plus + "fn bad<T>(a:T,b:T)->T{a+b} fn main()->u32{bad(Score{n:1},Score{n:2}).n}", "E2311"),
        ("assignment_needs_impl", plus + "fn main()->u32{let mut x=Score{n:1}; x+=Score{n:2}; x.n}", "E2311"),
        ("missing_target", mutable.replace("type Target=u32;", "") + "fn main()->u32{1}", "E0004"),
        ("index_both", view + mutable + "fn main()->u32{let mut s=Score{n:2};s[3]}", "E2139"),
        ("index_immutable", mutable + "fn main()->u32{let s=Score{n:2};s[3]}", "E2080"),
        ("index_snapshot", mutable + "fn main()->u32{let s=@Score{n:2};s[3]}", "E2136"),
        ("index_fixed", "fn main()->u32{let a=[1_u32,2,3];*a[1]}", "E2136"),
        ("inline_witness", "#[inline(always)] fn id<T,impl C:Copy<T>>(x:T)->T{x} fn main()->u32{id(7_u32)}", "E2143"),
        ("inline_unused", "#[inline(always)] fn id<T,+Drop<T>>(x:T)->T{x} fn main()->u32{1}", "E2143"),
        ("nopanic", "impl A of Add<Score>{fn add(lhs:Score,rhs:Score)->Score nopanic{lhs}} "
         "fn main()->Score nopanic{A::add(Score{n:1},Score{n:2})}", "E2115"),
        ("signed_bits", "fn main()->i32{2_i32 & 3_i32}", "E2311"),
        ("unsigned_negation", "fn main()->u32{let x=7_u32;-x}", "E2311"),
        ("felt_division", "fn main()->felt252{7_felt252 / 2_felt252}", "E2311"),
        ("bytes31_literal", "fn main()->bytes31{7_bytes31}", "E2008"),
    ):
        yield Project("reject/operator_" + name, score + src, error=code)


def ownership() -> Iterator[Project]:
    """Check generic declarations before any particular instantiation can supply missing traits."""
    yield Project("ownership/copy_bound", """
        fn dup<T,+Copy<T>>(x:T)->(T,T){(x,x)}
        fn swap<T>(ref x:T,ref y:T){let z=x;x=y;y=z;}
        fn main()->(u32,u32){let (mut x,mut y)=dup(10_u32); x+=1; swap(ref x,ref y); (x,y)}
    """, (10, 11))
    yield Project("ownership/borrow_and_move", """
        fn both<T>(x:T)->(@T,T){let y=@x;(y,x)}
        fn main()->(u32,u32){let (a,b)=both(array![5_u32,9]); (*a.at(0),*b.at(1))}
    """, (5, 9))
    yield Project("ownership/branch_transfer", """
        fn transfer<T>(x:T,b:bool)->T{if b{return x;}x}
        fn choose<T,+Drop<T>>(x:T,y:T,b:bool)->T{if b{x}else{y}}
        fn main()->(u32,u32){(transfer(8,true),choose(2,5,false))}
    """, (8, 5))
    yield Project("ownership/optional", """
        fn receive<T>(x:Option<T>)->Option<T>{match x{Some(v)=>Some(v),_=>None}}
        fn main()->u32{receive(Some(14_u32)).unwrap()}
    """, (14,))
    yield Project("ownership/ref_transfer", """
        fn take<T>(ref x:T,y:T)->T{let z=x;x=y;z}
        fn main()->(u32,u32){let mut x=array![7_u32];let y=take(ref x,array![3_u32]);(*x.at(0),*y.at(0))}
    """, (3, 7))
    yield Project("ownership/nopanic", """
        fn other() nopanic {}
        fn safe<T>(x:T)->T{other();x}
        fn divert<T,+PanicDestruct<T>>(x:T,b:bool)->T{if b{panic!("oops")} x}
        fn main()->u32{divert(safe(34_u32),false)}
    """, (34,))
    yield Project("ownership/copy_without_drop", """
        fn choose<T,+Copy<T>>(x:T,b:bool)->T{let y=x;if b{x}else{y}}
        fn main()->u32{choose(16_u32,true)}
    """, (16,))
    # Only metered recursion introduces a panic site. Without gas the
    # otherwise unused generic declaration is a well-typed identity here.
    yield Project("ownership/withdraw_gas", """
        fn run<T>(x:T,b:bool)->T{loop{if b{continue;}break x;}}
        fn main()->u32{3}
    """, error="E3002", unmetered=(3,))
    pair = "#[derive(Copy,Drop)] struct Pair<T>{a:T,b:T} "
    split = "fn split<T>(x:Pair<T>)->(T,T){(x.a,x.b)} "
    swap = "fn swap<T>(ref x:Pair<T>){let a=x.a;x.a=x.b;x.b=a;} "
    replace = "fn replace<T>(ref x:Pair<T>,v:T)->T{let old=x.a;x.a=v;old} "
    yield Project("ownership/fields", pair + split + swap + replace + """
        fn main()->(u32,u32,u32){
            let mut x=Pair{a:array![3_u32],b:array![7_u32]};
            swap(ref x);
            let old=replace(ref x,array![8_u32]);
            let (a,b)=split(x);
            (*old.at(0),*a.at(0),*b.at(0))
        }
    """, (7, 8, 3))
    yield Project("ownership/field_borrow", pair + """
        fn transfer<T>(x:Pair<T>)->(T,@T,T){(x.a,@x.b,x.b)}
        fn main()->(u32,u32,u32){
            let (a,b,c)=transfer(Pair{a:array![9_u32],b:array![7_u32]});
            (*a.at(0),*b.at(0),*c.at(0))
        }
    """, (9, 7, 7))
    yield Project("ownership/noncopy_struct", """
        struct Point{x:u32,y:u32}
        fn extract(p:Point,b:bool)->(u32,u32){if b{(p.x,p.y)}else{(p.y,p.x)}}
        fn main()->(u32,u32){extract(Point{x:4,y:9},false)}
    """, (9, 4))
    for label, definition, code in (
        ("copy", "fn run<T>(x:T)->(T,T){(x,x)}", "E3001"),
        ("drop", "fn run<T>(x:T){}", "E3002"),
        ("borrow", "fn run<T>(x:T)->@T{@x}", "E3002"),
        ("alias", "fn run<T>(x:T)->T{let _a=x;x}", "E3001"),
        ("branch", "fn run<T>(x:T,y:T,b:bool)->T{if b{x}else{y}}", "E3002"),
        ("ref_duplicate", "fn run<T>(ref x:T)->T{x}", "E3001"),
        ("ref_overwrite", "fn run<T>(ref x:T,y:T){x=y;}", "E3002"),
        ("unwind", "fn run<T>(x:T)->T{other();x} fn other(){}", "E3002"),
        ("panic", "fn run<T>(x:T)->T{panic!(\"oops\")}", "E3002"),
        ("normal_exit", "fn run<T,+PanicDestruct<T>>(x:T){}", "E3002"),
        ("array_copy", "fn run<T,+Copy<T>>(x:Array<T>)->(Array<T>,Array<T>){(x,x)}", "E3001"),
        ("tuple", "fn run<T>(x:(T,T))->T{let (a,_)=x;a}", "E3002"),
        ("optional", "fn run<T>(x:Option<T>)->Option<T>{match x{None=>None,_=>None}}", "E3002"),
        ("equality", "fn run<T,+PartialEq<T>>(x:T,y:T)->bool{x==y}", "E3002"),
        ("loop", "fn run<T>(x:T,b:bool)->T{while b{let _s=@x;}x}", "E3002"),
        ("field_loss", pair + "fn run<T>(x:Pair<T>)->T{x.a}", "E3002"),
        ("field_duplicate", pair + "fn run<T,+Drop<T>>(x:Pair<T>)->(T,T){(x.a,x.a)}", "E3001"),
    ):
        yield Project("reject/ownership_" + label, definition + " fn main()->u32{1}", error=code)
    yield Project("reject/ownership_instantiated", """
        fn bad<T>(x:T)->(T,T){(x,x)}
        fn main()->(u32,u32){bad(42_u32)}
    """, error="E3001")
    yield Project("reject/ownership_concrete_alias", """
        #[derive(Drop)] struct Ticket{value:u32}
        fn bad(x:Ticket)->Ticket{let _a=x;x}
        fn main()->u32{3}
    """, error="E3001")
    hold = """
        struct Item{v:u32}
        struct Pair{l:Item,r:Item}
        fn take(ref x:Item){}
        fn run(ref p:Pair){take(ref p.l);}
        fn main()->u32{3}
    """
    yield Project("reject/ownership_concrete_unwind", hold, error="E3002")
    yield Project("ownership/declared_nopanic", hold.replace("x:Item){}", "x:Item) nopanic {}"), (3,))


def closures() -> Iterator[Project]:
    yield Project("closure/typed_returns", """
        fn main()->u32{
            let f=|x|->u8{if x>0{return x+2;} 4};
            let g=|a|->u32{f(a).into()};
            g(6)+g(0)
        }
    """, (12,))
    yield Project("closure/nested_loop", """
        fn main()->u32{
            let f=|a:u32|->u32{loop{if a==2{return 3;}break;}a};
            f(2)+f(4)
        }
    """, (7,))
    yield Project("closure/scope", """
        fn main()->u32{
            let x=7_u32;
            let f=|a|{let g=|y|x+y;g(a)};
            let x=4;
            let h=f;
            h(1)+f(2)+x
        }
    """, (21,))
    yield Project("closure/snapshot", """
        fn main()->u32{
            let a=array![1_u32,2];
            let len=||a.len();
            let b=a;
            len()+len()+b.len()
        }
    """, (6,))
    yield Project("closure/once", """
        fn main()->u32{
            let a=array![1_u32,2];let f=||a;f().len()
        }
    """, (2,))
    yield Project("closure/projected", """
        struct Ticket{n:u32}
        fn main()->u32{let t=Ticket{n:3};let f=||t.n;f()+f()}
    """, (6,))
    yield Project("closure/map", """
        #[derive(Copy,Drop)] struct P{x:u32}
        fn lift(x:Option<P>)->u32{
            let inc=|x|x+1;
            let k=3;
            x.map(|p|p.x).map(inc).and_then(|x|Some(x*k)).unwrap_or_else(||20)
        }
        fn main()->(u32,u32){(lift(Some(P{x:7})),lift(None))}
    """, (24, 20))
    yield Project("closure/map_lazy", """
        fn main()->u32{Some(9_u32).unwrap_or_else(||panic!("unreachable"))}
    """, (9,))
    yield Project("closure/option", """
        fn f(mut a:Option<u32>)->(u32,u32,bool,bool,u32){
            let x=a.take();
            (x.filter(|y|*y==7).map_or(2,|y|y*3),a.unwrap_or_default(),
             x.is_some_and(|y|y>2),x.is_none_or(|y|y==4),Some(x).flatten().or_else(||Some(42)).unwrap())
        }
        fn main()->((u32,u32,bool,bool,u32),(u32,u32,bool,bool,u32)){(f(Some(7)),f(None))}
    """, (21, 0, 1, 0, 7, 2, 0, 0, 1, 42))
    yield Project("closure/result", """
        fn convert(x:Result<u32,u32>)->(u32,u32,u32,bool){
            (x.map_err(|e|e*2).unwrap_or_else(|e|e+4),
             ResultTrait::map(x,|a|a+1).map_or_else(|e|e+3,|a|a*3),
             x.and_then(|v|Ok(v+2)).or_else(|e|Result::<u32,u8>::Ok(e+1)).unwrap(),
             x.into_is_err())
        }
        fn main()->((u32,u32,u32,bool),(u32,u32,u32,bool)){(convert(Ok(7)),convert(Err(3)))}
    """, (7, 24, 9, 0, 10, 6, 4, 1))
    for name, body, code in (
        ("mutable", "let mut x=2; let f=||x; f()", "E2188"),
        ("shadow", "let mut x=2; let f=|a|a+x;x=4; f(2)+x", "E2188"),
        ("reference", "let f=|ref x:u32|x; f(3)", "E2186"),
        ("reference_arg", "let mut x=2;let f=|y|y;f(ref x)", "E2185"),
        ("named", "let f=|x:u32|x;f(x:3)", "E2121"),
        ("arity", "let f=|x:u32,x:u32|x;f(2,4)", "E2054"),
        ("inference", "let f=|x|x;let _:u8=f(3_u8);f(4_u32)", "E2311"),
        ("unused", "let _f=|x|x;3", "E2314"),
        ("name", "let _f=||unknown();3", "E0006"),
        ("unused_body", "let _f=||1_u32+2_u8;3", "E2041"),
        ("moved", "let x=array![1_u32];let f=||x;f().len()+f().len()", "E3001"),
        ("capture_time", "let x=array![1_u32];let f=||x;let a=x.len();f().len()+a", "E3001"),
        ("map_type", "Some(7_u32).map(|x:u64|x).unwrap_or(10)", "E2302"),
        ("map_name", "Some(7_u32).map(y:|x|x+2).unwrap_or(10)", "E2124"),
        ("and_then", "Some(7_u32).and_then(|x|x+1).unwrap_or(10)", "E2308"),
        ("break", "loop{let f=||{break 3;};f();break 4;}", "E2146"),
    ):
        yield Project("reject/closure_" + name, "fn main()->u32{" + body + "}", error=code)
    yield Project("reject/closure_generic", "fn f<T>(x:T)->T{let g=||x;g()} fn main()->u32{3}", error="E2138")
    yield Project("reject/closure_environment", """
        fn f<T,+Copy<T>>(x:T)->T{let g=||x;g()} fn main()->u32{3}
    """, error="E3002")


def markers() -> Iterator[Project]:
    """Explicit Copy and Drop are checked at their declared specialization."""
    wrapper = "struct Wrap<T>{value:T} "
    yield Project("marker/specialized", wrapper + """
        impl Dup of Copy<Wrap<u32>>;
        impl Discard of Drop<Wrap<u32>>;
        fn twice<T,+Copy<T>>(x:T)->(T,T){(x,x)}
        fn main()->u32{let (a,b)=twice(Wrap{value:7_u32});a.value+b.value}
    """, (14,))
    yield Project("marker/constrained", wrapper + """
        impl Dup<T,impl C:Copy<T>> of Copy<Wrap<T>>;
        impl Discard<T,+Drop<T>> of Drop<Wrap<T>>;
        #[derive(Copy,Drop)] struct Batch{data:Wrap<u32>}
        fn repeat(x:Batch)->(Batch,Batch){(x,x)}
        fn main()->u32{let (a,b)=repeat(Batch{data:Wrap{value:9}});a.data.value*b.data.value}
    """, (81,))
    yield Project("marker/enum", """
        enum Choice<X,Y>{A:X,B:Y}
        type Small=Choice<(),u32>;
        impl Free of Drop<Small>;
        fn main()->u32{let _v:Small=Choice::B(7);3}
    """, (3,))
    for name, marker, body, code in (
        ("missing_copy_bound", "impl A<T> of Copy<Wrap<T>>;", "", "E2110"),
        ("missing_drop_bound", "impl A<T> of Drop<Wrap<T>>;", "", "E2111"),
        ("array", "impl A of Copy<Wrap<Array<u32>>>;", "", "E2110"),
        ("wrong_instance", "impl A of Drop<Wrap<u32>>;", "fn bad(x:Wrap<u64>){}", "E3002"),
        ("duplicate", "impl A of Copy<Wrap<u32>>;impl B of Copy<Wrap<u32>>;",
         "fn bad(x:Wrap<u32>)->(Wrap<u32>,Wrap<u32>){(x,x)}", "E3001"),
    ):
        yield Project("reject/marker_" + name, wrapper + marker + body + " fn main()->u32{1}", error=code)


def printing() -> Iterator[Project]:
    """What a program prints, by both compilers. The runner writes it before the result."""
    yield Project("print/text", """
        fn main()->u32 { let x = 5_u32; println!("Hello, {x}!"); print!("{}", x + 1); println!(); x }
    """, (5,), edition="2025_12", printed="Hello, 5!\n6")
    yield Project("print/debug", """
        fn main()->u32 { let word:ByteArray = "it's"; println!("{:?} {word:?} {:?}", -4_i8, true); 1 }
    """, (1,), printed="-4 \"it's\" true")
    # The later use decides the type of the number.
    yield Project("print/late", """
        use core::debug::PrintTrait;
        fn main()->u8 { let x = 7; x.print(); let y:u8 = x; y }
    """, (7,), edition="2023_10", printed="7")
    values = """
        fn main()->u32 {
            7.print(); 'short'.print(); true.print(); (1 == 2).print();
            8_u8.print(); 9_u128.print(); (-3_i32).print(); 0x100000000000000000000000000000005_u256.print();
            let mut words = array!['one']; words.append('two'); words.print();
            2
        }
    """
    for edition in ("2023_01", "2023_10"):
        yield Project(f"print/values_{edition}", "use core::debug::PrintTrait;\n" + values, (2,), edition=edition,
                      printed="short")
    # A value behind snapshots prints as itself with {}, and with a mark for each snapshot with {:?}.
    for edition in ("2024_07", "2025_12"):
        yield Project(f"print/snapshot_{edition}", """
            #[derive(Drop)] struct User { name: ByteArray, age: u8 }
            #[generate_trait] impl UserImpl of UserTrait {
                fn greet(self: @User) { println!("Hi {}, {}", self.name, self.age); }
            }
            fn main()->u32 {
                User { name: "Ada", age: 36 }.greet();
                for x in array![1_u32, 2].span() { println!("{} {x} {:?}", x, x); }
                1
            }
        """, (1,), edition=edition, printed="Hi Ada, 36\n1 1 @1\n2 2 @2")
    # The type of these numbers is known only later, or never. No implementation for Array<T> or a tuple fits them.
    yield Project("print/untyped_numbers", """
        fn main()->u32 {
            let w = 3; let h = 4; let area = w * h; let free = 7; let low = 3;
            println!("{} {area} {:?} {:x} {free} {low}", w + h, w, h);
            let below: i32 = low - 5; assert(below < 0, 'sign');
            w + area
        }
    """, (15,), printed="7 12 3 4 7 3")
    yield Project("print/collections", """
        fn main()->u32 {
            let xs = array![1_u32, 2]; let none:Option<ByteArray> = None; let bad:Result<u8, felt252> = Err(3);
            println!("{:?} {:?} {:?}", xs, xs.span(), ArrayTrait::<u8>::new());
            println!("{:?} {:?} {:?}", Some(xs), none, bad);
            let text:ByteArray = "x"; let fixed:[u8; 2] = [1, 2];
            println!("{:?} {:?} {:?} {:?}", (), (1_u8,), (1_u8, -2_i32, text), fixed);
            println!("{:?} {:?} {:?}", BoxTrait::new(5_u32), 1_u8..4, 1_u8..=4);
            1
        }
    """, (1,), printed='[1, 2] [1, 2] []\nOption::Some([1, 2]) Option::None(()) Result::Err(3)\n'
                       '() (1,) (1, -2, "x") [1, 2]\n&5 1..4 1..=4')
    derived = """
        #[derive(Drop, Debug)] struct All { x: u32, p: Point, last: Option<Kind>, pair: (u8, Point), list: Array<Point> }
        #[derive(Copy, Drop, Debug)] struct Point { x: i32, y: u256 }
        #[derive(Copy, Drop, Debug)] enum Kind { One, Two: u32, Three: (u8, Point) }
        #[derive(Copy, Drop, Debug)] struct Empty {}
        fn main()->u32 {
            let p = Point { x: -4, y: 340282366920938463463374607431768211457 };
            println!("{:?}", All { x: 1, p, last: Some(Kind::Two(3)), pair: (4, p), list: array![p] });
            println!("{:?} {:?} {:?} {:?}", Kind::One, Kind::Three((1, p)), Empty {}, @p.x);
            1
        }
    """
    point = "Point { x: -4, y: 340282366920938463463374607431768211457 }"
    for edition in ("2024_07", "2025_12"):
        yield Project(f"print/derived_{edition}", derived, (1,), edition=edition, printed=(
            f"All {{ x: 1, p: {point}, last: Option::Some(Kind::Two(3)), pair: (4, {point}), list: [{point}] }}\n"
            f"Kind::One(()) Kind::Three((1, {point})) Empty {{ }} @-4"))
    yield Project("print/derived_generic", """
        #[derive(Drop, Debug)] struct Named<T> { value: T, a_member_with_a_name_that_is_longer_than_one_word: u32 }
        #[derive(Drop, Debug)] enum Either<T, U> { A: T, B: Named<U>, C }
        fn main()->u32 {
            let x:Either<u8, u16> = Either::B(Named { value: 9, a_member_with_a_name_that_is_longer_than_one_word: 2 });
            let y:Either<u8, u16> = Either::C;
            println!("{x:?} {y:?}"); 1
        }
    """, (1,), printed="Either::B(Named { value: 9, a_member_with_a_name_that_is_longer_than_one_word: 2 }) Either::C(())")
    # An implementation of the user goes before the ones of the core library, also inside another type.
    yield Project("print/own_members", """
        use core::fmt::{Debug, Display, Error, Formatter};
        #[derive(Copy, Drop)] struct Money { v: u32 }
        impl MoneyDisplay of Display<Money> {
            fn fmt(self: @Money, ref f: Formatter) -> Result<(), Error> { let v:u32 = *self.v; write!(f, "${v}") }
        }
        impl MoneyDebug of Debug<Money> {
            fn fmt(self: @Money, ref f: Formatter) -> Result<(), Error> { let v:u32 = *self.v; write!(f, "Money[{v}]") }
        }
        #[derive(Drop, Debug)] struct Bag { first: Money, all: Array<Money> }
        fn show<T, +Debug<T>, +Display<T>, +Drop<T>>(x: T) { println!("{x} {x:?}"); }
        fn main()->u32 {
            let m = Money { v: 5 };
            println!("{} {:?} {}", m, m, @m); println!("{:?}", Bag { first: m, all: array![m] });
            show(m); show(6_u8); 1
        }
    """, (1,), printed="$5 Money[5] $5\nBag { first: Money[5], all: [Money[5]] }\n$5 Money[5]\n6 6")
    yield Project("reject/debug_missing", """
        #[derive(Drop)] struct Q { x: u32 } fn main()->u32 { println!("{:?}", Q { x: 1 }); 1 }
    """, error="E2311")
    yield Project("reject/display_array", 'fn main()->u32 { println!("{}", array![1_u8]); 1 }', error="E2311")

    # A type name of another language is a mistake, and not a part of Cairo that is missing here.
    yield Project("reject/foreign_type", "fn f(x: string)->u32 { 1 } fn main()->u32 { 1 }", error="E0006")
    yield Project("reject/foreign_local", "fn main()->u32 { let x: number = 3; x }", error="E0006")


MEMBERS = """
    #[derive(Drop)] struct Outer { square: Square, point: Point, pair: (u32, Point) }
    #[derive(Drop)] struct Square { side: u64, list: Array<u32>, borrowed: @u64 }
    #[derive(Copy, Drop, PartialEq)] struct Point { x: u32, y: u32 }
    fn square() -> Square { Square { side: 5, list: array![4, 5, 6], borrowed: @9 } }
    fn outer() -> Outer { Outer { square: square(), point: Point { x: 1, y: 2 }, pair: (7, Point { x: 8, y: 9 }) } }
"""


def snapshot_members() -> Iterator[Project]:
    """A member behind a snapshot. Since edition 2025_12 it has the type that the struct declares."""
    new = "2025_12"
    kinds = """
        trait Kind<T> { fn kind(self: T) -> felt252; }
        impl Owned of Kind<u64> { fn kind(self: u64) -> felt252 { 1 } }
        impl Borrowed of Kind<@u64> { fn kind(self: @u64) -> felt252 { 2 } }
        fn main()->felt252 { let s = @square(); s.side.kind() }
    """
    yield Project("member/dispatch_2024_07", MEMBERS + kinds, (2,))
    yield Project("member/dispatch_2025_12", MEMBERS + kinds, (1,), edition=new)
    for name, source, expected in (
        ("copied", "fn f(s:@Square)->u64 { s.side * s.side } fn main()->u64 { f(@square()) }", (25,)),
        ("method", "fn f(s:@Square)->u32 { s.list.len() + (@s.list).len() + s.list.clone().len() } "
                   "fn main()->u32 { f(@square()) }", (9,)),
        ("items", "fn f(s:@Square)->u32 { let mut t = *s.list[1]; for x in @s.list { t += *x; } t } "
                  "fn main()->u32 { f(@square()) }", (20,)),
        ("nested", "fn f(s:@Outer)->u32 { let q = @s.square; q.list.len() + s.point.x + s.pair.0 } "
                   "fn main()->u32 { f(@outer()) }", (11,)),
        ("borrowed", "fn f(s:@Square)->u64 { *s.borrowed } fn main()->u64 { f(@square()) }", (9,)),
        ("twice", "fn f(p:@@Point)->u32 { p.x } fn main()->u32 { f(@@Point { x: 4, y: 5 }) }", (4,)),
        ("compared", "fn f(p:@Point)->bool { p.x == 4 && p.y != 4 } fn main()->bool { f(@Point { x: 4, y: 5 }) }", (1,)),
        ("generic", "#[derive(Drop)] struct G<T> { v: T } fn copy<T, +Copy<T>>(g:@G<T>)->T { g.v } "
                    "fn view<T>(g:@G<T>)->@T { @g.v } fn main()->u32 { let g = G { v: 4_u32 }; copy(@g) + *view(@g) }", (8,)),
        ("closure", "fn main()->u64 { let s = @square(); let g = |k: u64| s.side + k; g(3) }", (8,)),
    ):
        yield Project("member/" + name, MEMBERS + source, expected, edition=new)
    yield Project("member/two_snapshots_2024_07", MEMBERS + """
        fn f(s:@Outer)->u32 { let q = @s.square; q.list.len() } fn main()->u32 { f(@outer()) }
    """, (3,))
    for name, source, code in (
        ("moved", "fn f(s:@Square)->Array<u32> { s.list } fn main()->u32 { f(@square()).len() }", "E3003"),
        ("through", "fn f(s:@Outer)->u32 { s.square.list.len() } fn main()->u32 { f(@outer()) }", "E3003"),
        ("desnapped", "fn f(s:@Square)->u64 { *s.side } fn main()->u64 { f(@square()) }", "E2135"),
        ("uncopied", "#[derive(Drop)] struct G<T> { v: T } fn copy<T>(g:@G<T>)->T { g.v } "
                     "fn main()->u32 { copy(@G { v: 4_u32 }) }", "E3003"),
    ):
        yield Project("reject/member_" + name, MEMBERS + source, edition=new, error=code)
