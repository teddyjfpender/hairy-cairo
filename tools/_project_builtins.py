"""Source-level trait dispatch and argument checking for native intrinsics."""

from __future__ import annotations

from typing import Iterator

from _common import UPSTREAM_VERSION
from _project_language import Project


def builtins() -> Iterator[Project]:
    qm = "use core::qm31::{qm31_const,m31};"
    packed = "qm31_const::<6,3,17,30>()"
    for label, imports, expression in (
        ("alias", qm + "use core::qm31::QM31Trait as Parts;", packed + ".unpack()"),
        ("glob", "use core::qm31::*;", "QM31Trait::unpack(" + packed + ")"),
        ("full", qm, "core::qm31::QM31Trait::unpack(self:" + packed + ")"),
    ):
        yield Project("builtin/qm31_" + label, imports + "fn main()->[m31;4]{" + expression + "}",
                      (6, 3, 17, 30), indexed=label == "alias")
    yield Project("builtin/ec_alias", """
        use core::ec::EcPointTrait as Points;
        fn main()->felt252 {
            let p=Points::new_nz_from_x(1).unwrap();
            p.x()
        }
    """, (1,))
    yield Project("builtin/array_methods", """
        fn main()->(u32,u32,u32,bool) {
            let mut xs=core::array::ArrayImpl::<u32>::new();
            ArrayTrait::append(ref xs,value:7);
            ArrayTrait::<T:u32>::append(ref xs,8);
            let s=ArrayTrait::span(snapshot:@xs);
            let first=ArrayTrait::get(self:@xs,index:0).unwrap();
            (*first.unbox(), *s.at(index:1), (@(@xs)).len(), s.slice(start:0,length:1).is_empty())
        }
    """, (7, 8, 2, 0))
    yield Project("builtin/fixed_view", """
        fn main()->(u32,u32) {
            let xs=[7_u32,8,9];
            let s=ToSpanTrait::span(@xs);
            (SpanTrait::<u32>::len(s), *SpanTrait::at(s,index:2))
        }
    """, (3, 9), indexed=True)
    yield Project("builtin/normalized_receivers", """
        fn main()->(u32,u32,u32) {
            let b=core::box::BoxImpl::new(value:12_u32);
            let s=array![5_u32,6].span();
            let n=NullableTrait::new(value:9_u32);
            ((@b).unbox(), (@s).len(), NullableTrait::deref(nullable:n))
        }
    """, (12, 2, 9))
    yield Project("builtin/method_owner", """
        #[derive(Copy,Drop)]
        struct X { value:u32 }
        trait MyLen { fn len(self:X) -> u32; }
        impl XImpl of MyLen { fn len(self:X)->u32 { self.value } }
        fn main()->u32 { X {value:7}.len() + array![1,2].len() }
    """, (9,))
    for label, expression, code in (
        ("no_trait", packed + ".unpack()", "E0002"),
        ("no_qualifier", "QM31Trait::unpack(" + packed + ")", "E0006"),
        ("bare", "unpack(" + packed + ")", "E0006"),
        ("constant", "core::qm31::QM31Trait::unpack(qm31_const::<2147483647,3,17,30>())", "E2008"),
        ("arity", "core::qm31::QM31Trait::unpack(" + packed + ",7)", "E2030"),
    ):
        yield Project("reject/builtin_qm31_" + label, qm + "fn main()->[m31;4]{" + expression + "}", error=code)
    yield Project("reject/builtin_unused_trait", """
        use core::qm31::{qm31_const,m31,QM31Trait};
        fn main()->[m31;4]{ core::qm31::QM31Trait::unpack(qm31_const::<6,3,17,30>()) }
    """, warning="E2100")
    yield Project("reject/builtin_ec_trait", """
        fn main()->felt252{core::ec::EcPointTrait::new_nz_from_x(1).unwrap().x()}
    """, error="E0002")
    span_view = "fn main()->u32 {array![1_u32].span().span().len()}"
    if UPSTREAM_VERSION == "2.22.0":
        yield Project("builtin/span_view", span_view, (1,))
        yield Project("builtin/span_view_qualified", """
            fn main()->(u32,u32,u32) {
                let s=array![2_u32,3].span();
                let t=ToSpanTrait::<Span<u32>, u32>::span(@s);
                (*t.at(0), *(@s).span().at(1), s.len())
            }
        """, (2, 3, 2), indexed=True)
    else:
        yield Project("reject/builtin_span_view", span_view, error="E0002")
    for label, expression, code in (
        ("free", "let xs=array![1_u32];len(@xs)", "E0006"),
        ("owner", "let xs=array![1_u32];Array::len(@xs)", "E2086"),
        ("wrong_owner", "let xs=array![1_u32];SpanTrait::len(@xs)", "E2041"),
        ("wrong_module", "let xs=array![1_u32];core::other::ArrayTrait::len(@xs)", "E0006"),
        ("unknown_impl", "let xs:Array<u32> = ArrayImpl::new(); xs.len()", "E0006"),
        ("bad_constructor", "let xs:Array<u32> = Array::new();xs.len()", "E2086"),
        ("new_type", "let xs:Array<u32> = ArrayTrait::new::<u32>();xs.len()", "E2163"),
        ("no_snapshot", "ArrayTrait::len(array![1_u32])", "E2041"),
        ("double_snapshot", "ArrayTrait::len(@@array![1_u32])", "E2041"),
        ("wrong_type", "ArrayTrait::<u64>::len(@array![1_u32])", "E2041"),
        ("method_type", "array![1_u32].len::<u64>()", "E2163"),
        ("named_type", "ArrayTrait::<A:u32>::len(@array![1_u32])", "E2160"),
        ("label", "*array![1_u32].at(pos:0)", "E2124"),
        ("order", "*ArrayTrait::at(self:@array![1_u32],0)", "E2123"),
        ("view_name", "ArrayTrait::span(self:@array![1_u32]).len()", "E2124"),
        ("ref", "let mut xs=array![1_u32];ArrayTrait::append(xs,2);xs.len()", "E2081"),
        ("arity", "array![1_u32].len(1)", "E2030"),
        ("slice", "array![1_u32].slice(0,1).len()", "E0002"),
        ("fixed_len", "[1_u32,2].len()", "E0002"),
        ("box_payload", "BoxTrait::<u64>::unbox(BoxTrait::new(1_u32))", "E2041"),
        ("bare_default", "default()", "E0006"),
        ("static_default", "u32::default()", "E2086"),
        ("default_generic", "Default::default::<u32>()", "E2163"),
    ):
        yield Project("reject/builtin_" + label, "fn main()->u32{" + expression + "}", error=code)
    yield Project("builtin/string_context", """
        fn main()->(u32,bool,bool) {
            let mut s="ab";
            s.append_byte(99);
            let t:ByteArray="a"+"bc";
            let x="abc";
            let matches=x=="abc";
            let _:ByteArray=x;
            (s.len(),s==t,matches)
        }
    """, (3, 1, 1))
    yield Project("builtin/string_snapshot", """
        fn main()->(u32,u32,u32) {
            let x="abc";
            let y:ByteArray=x.clone();
            let z="ef";
            let mut w="a";
            w.append_word(0x6263,2);
            (y.len(),(@z).rev().len(),w.len())
        }
    """, (3, 2, 3))
    for label, source, code in (
        ("ambiguous", 'fn main()->u32 { "ab".len() }', "E2046"),
        ("late", 'fn main()->ByteArray {let x="ab";let _=x.len();x}', "E2046"),
        ("unused", 'fn main()->u32 { let _="abc"; 42 }', "E2314"),
        ("comparison", 'fn main()->bool { "a"=="b" }', "E2314"),
        ("nested", 'fn main()->bool { Some("a")==Some("b") }', "E2314"),
        ("index", 'fn main()->u8 { "abc"[1] }', "E2139"),
    ):
        yield Project("reject/builtin_string_" + label, source, error=code)
    yield Project("builtin/nullable", """
        use core::nullable::null as empty;
        fn main()->(bool,bool,u32,u32,u32) {
            let x=NullableTrait::new(4_u32);
            let y=empty::<u32>();
            let a=12_u32;
            let fallback=||a+1;
            (x.is_null(),NullableTrait::is_null(@y),(@x).deref_or(7),
             y.deref_or_else(fallback),x.deref_or_else(||panic!("not null")))
        }
    """, (0, 1, 4, 13, 4), indexed=True)
    yield Project("builtin/nullable_linear", """
        fn main()->(bool,u32,u32) {
            let x=NullableTrait::new(array![9_u32,8]);
            let y:Nullable<Array<u32>> = Default::default();
            let empty=x.is_null();
            let xs=x.deref_or(array![1_u32]);
            let ys=NullableTrait::deref_or_else(self:y,f:||array![1_u32,2,3]);
            (empty,xs.len(),ys.len())
        }
    """, (0, 2, 3))
    yield Project("builtin/dict_witness", """
        fn zero<T, impl I:Felt252DictValue<T>>()->T { I::zero_default() }
        fn check<T,+Destruct<T>>()->u32 { 77 }
        fn main()->(u32,bool,u32,u32) {
            let z:Nullable<Array<u32>> = zero();
            (zero::<u32>(),zero::<bool>(),z.deref_or(array![42]).len(),
             check::<core::dict::Felt252Dict<Nullable<u32>>>())
        }
    """, (0, 0, 1, 77))
    yield Project("builtin/dict_legacy", """
        fn main()->u32 { let mut d:Felt252Dict<u32> = Default::default(); d.insert(1,14); d.get(1) }
    """, (14,), edition="2023_10")
    for label, expression, code in (
        ("dict_name", "let mut d:Felt252Dict<u32> = Default::default();d.get(1)", "E0006"),
        ("dict_drop", "check::<core::dict::Felt252Dict<Nullable<u32>>>()", "E2311"),
        ("dict_unsigned", "let mut d:core::dict::Felt252Dict<u256> = Default::default();d.insert(1,7);3", "E0002"),
        ("dict_signed", "let mut d:core::dict::Felt252Dict<i32> = Default::default();d.insert(1,7);3", "E0002"),
        ("dict_copy", "let mut d:core::dict::Felt252Dict<Nullable<Array<u32>>> = Default::default();"
                      "let _=d.get(0);42", "E2311"),
        ("dict_default", "Felt252DictValue::<i32>::zero_default().try_into().unwrap()", "E2311"),
        ("nullable_free", "null::<u32>().deref_or(1)", "E0006"),
        ("nullable_arg", "let x=NullableTrait::new(1_u32);x.deref_or(f:2)", "E2124"),
        ("nullable_owner", "let x=NullableTrait::new(1_u32);NullableTrait::<u64>::deref_or(x,2)", "E2041"),
        ("nullable_snapshot", "let x=NullableTrait::new(1_u32);NullableTrait::deref_or(@x,2)", "E2041"),
    ):
        prefix = "fn check<T,+Drop<T>>()->u32{0}" if label == "dict_drop" else ""
        yield Project("reject/builtin_" + label, prefix + "fn main()->u32{" + expression + "}", error=code)
    yield Project("reject/builtin_nullable_ignore", """
        fn main()->u32 { let x=NullableTrait::new(3_u32); x.is_null(); 3 }
    """, warning="E2069")
    yield Project("builtin/nullable_panic", """
        fn main()->u32 { core::nullable::null::<u32>().deref() }
    """, (int.from_bytes(b"Attempted to deref null value", "big"),), status="panic")
    yield Project("builtin/dict_linear", """
        use core::dict::{Felt252Dict,Felt252DictEntryTrait};
        fn main()->(bool,u32) {
            let mut data:Felt252Dict<Nullable<Array<u32>>> = Default::default();
            data.insert(1,NullableTrait::new(array![7_u32,8,9]));
            let (entry,old)=data.entry(1);
            data=entry.finalize(Default::default());
            let (_,empty)=data.entry(1);
            (empty.is_null(),old.deref_or(array![]).len())
        }
    """, (1, 3), indexed=True)
    yield Project("builtin/ec_affine", """
        use core::ec::{EcPoint, EcPointTrait};
        fn main()->(felt252,bool,bool) {
            let p=EcPointTrait::new_nz_from_x(1).unwrap();
            let q=EcPointTrait::new(x:p.x(),y:p.y()).unwrap();
            let r:NonZero<EcPoint>=q.mul(scalar:1).try_into().unwrap();
            (r.x(), EcPointTrait::new(0,0).is_none(), EcPointTrait::new_from_x(0).is_none())
        }
    """, (1, 1, 1), indexed=True)
    yield Project("builtin/ec_sub", """
        use core::ec::{EcPoint, EcPointTrait, EcStateTrait as State};
        fn main()->felt252 {
            let p:NonZero<EcPoint>=EcPointTrait::new_from_x(1).unwrap().try_into().unwrap();
            let mut s=State::init();
            s.sub(p:p);
            State::sub(ref s,p);
            s.add(p);
            s.finalize_nz().unwrap().x()
        }
    """, (1,))
    for label, body, code in (
        ("private_neg", "s.add(-p)", "E2311"),
        ("immutable", "s.sub(p)", "E2080"),
        ("ref", "EcStateTrait::sub(s,p)", "E2081"),
        ("label", "s.sub(value:p)", "E2124"),
        ("payload", "let q:core::ec::EcPoint=p.into();s.sub(q)", "E2041"),
        ("hidden", "s.sub(p)", "E0002"),
    ):
        vis = "use core::ec::EcStateTrait;" if label != "hidden" else ""
        init = ("EcStateTrait" if vis else "core::ec::EcStateTrait") + "::init()"
        prefix = "let s=" if label == "immutable" else "let mut s="
        source = vis + "use core::ec::EcPointTrait;fn main()->felt252{let p=EcPointTrait::new_nz_from_x(1).unwrap();"
        yield Project("reject/builtin_ec_" + label, source + prefix + init + ";" + body +
                      ";s.finalize_nz().unwrap().x()}", error=code)
    for label, body, code in (
        ("zero", "q.is_zero()", "E0002"),
        ("eq", "q==q", "E2311"),
        ("scalar", "q.mul(2_u32).is_zero()", "E2041"),
        ("wrong_label", "q.mul(value:2).is_zero()", "E2124"),
        ("missing", "q.mul(2).is_zero()", "E0002"),
    ):
        prefix = "use core::ec::EcPointTrait;" if label != "missing" else ""
        receiver = "EcPointTrait" if prefix else "core::ec::EcPointTrait"
        yield Project("reject/builtin_ec_" + label, prefix + "fn main()->bool{let q=" + receiver +
                      "::new_from_x(1).unwrap();" + body + "}", error=code)
