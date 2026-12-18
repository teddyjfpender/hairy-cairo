"""Differential witnesses for aggregate equality and nested source traits."""

from __future__ import annotations

from typing import Iterator

from _project_language import Project


def nested_equality() -> Iterator[Project]:
    """Make structural equality disagree with every handwritten comparison."""
    yield Project("protocol/qualified_conversion", """
        #[derive(Copy, Drop)] struct Source { n: u32 }
        #[derive(Copy, Drop)] struct Target { n: u32 }
        impl First of Into<Source,Target> {
            fn into(self: Source) -> Target { Target { n: self.n + 9 } }
        }
        impl Other of Into<Source,u32> {
            fn into(self: Source) -> u32 { self.n * 2 }
        }
        impl Checked of TryInto<Source,u64> {
            fn try_into(self: Source) -> Option<u64> {
                if self.n == 0 { None } else { Some(self.n.into()) }
            }
        }
        fn main() -> (u32, u32, u64, bool) {
            let s=Source { n: 7 };
            let a=Into::<Source, Target>::into(s);
            let b=Into::<Source, u32>::into(s);
            let c=TryInto::<Source, u64>::try_into(s);
            let d=TryInto::<Source, u64>::try_into(Source { n: 0 });
            (a.n, b, c.unwrap(), d.is_none())
        }
    """, (16, 14, 7, 1))
    yield Project("protocol/serde_return", """
        #[derive(Drop, Serde)] struct Measurement { sample:u32 }
        fn decode<T, +Serde<T>>(ref input: Span<felt252>) -> T {
            Serde::deserialize(ref input).unwrap()
        }
        fn main()->(u32,u64) {
            let mut input = array![7,19].span();
            let first: Measurement = decode(ref input);
            (first.sample,decode(ref input))
        }
    """, (7, 19))
    yield Project("protocol/ordering", """
        use core::cmp::{min, max, minmax};
        fn step(ref n:u32)->u32 { n+=1; n }
        fn main()->(u32,u32,u32,u256,u64,bool,bool) {
            let mut n=0;
            let (x,y)=minmax(step(ref n),step(ref n));
            let a:starknet::ContractAddress=19.try_into().unwrap();
            let b:starknet::ContractAddress=0x100000000000000000000000000000007.try_into().unwrap();
            (x,y,n,min::<u256>(a:27,b:5),max(101,3),a<b,b<=a)
        }
    """, (1, 2, 2, 5, 0, 101, 1, 0), indexed=True)
    yield Project("protocol/eth_address", """
        use starknet::EthAddress;
        use core::num::traits::Zero;
        fn check(x: felt252) -> (bool, bool, felt252) {
            let address: Option<EthAddress> = x.try_into();
            let value = address.unwrap_or(Zero::zero());
            let mut output = array![];
            value.serialize(ref output);
            let mut input = output.span();
            let decoded: EthAddress = Serde::deserialize(ref input).unwrap();
            (address.is_some(), decoded == value && Zero::is_non_zero(@value), decoded.into())
        }
        fn truncate(x: u256) -> felt252 {
            let address: EthAddress = x.into();
            address.into()
        }
        fn malformed(x: felt252) -> bool {
            let mut input = array![x].span();
            let decoded: Option<EthAddress> = Serde::deserialize(ref input);
            decoded.is_none()
        }
        fn main() -> ((bool, bool, felt252), (bool, bool, felt252), (bool, bool, felt252), felt252, bool) {
            let limit = 0x10000000000000000000000000000000000000000_felt252;
            (check(0), check(limit - 1), check(limit),
             truncate(u256 { low: 23, high: 0x100000002 }), malformed(limit))
        }
    """, (1, 0, 0, 1, 1, 2**160 - 1, 0, 0, 0, 2**129 + 23, 1), indexed=True)
    yield Project("reject/eth_address_read", "fn main(x:starknet::EthAddress)->felt252 { x.address }",
                  error="E2059")
    yield Project("reject/eth_address_new", "fn main()->starknet::EthAddress { starknet::EthAddress{address:1} }",
                  error="E2059")
    yield Project("reject/eth_address_import", "fn main(x:EthAddress)->felt252 { x.into() }", error="E0006")
    yield Project("reject/eth_address_into", "fn main(x:felt252)->starknet::EthAddress { x.into() }",
                  error="E2311")
    yield Project("protocol/account_call", """
        use starknet::{ResourcesBounds, BlockInfo};
        use starknet::account::Call;
        fn main() -> (felt252, felt252, u32, felt252, u64, u128, u64, u32) {
            let to = 97_felt252.try_into().unwrap();
            let call = Call { to, selector: 43, calldata: array![17, 21].span() };
            let resource = ResourcesBounds { resource: 'L1_GAS', max_amount: 450, max_price_per_unit: 8 };
            let block = BlockInfo { block_number: 132, block_timestamp: 200, sequencer_address: to };
            let mut output = array![];
            (call, resource, block).serialize(ref output);
            let mut input = output.span();
            let decoded: (Call, ResourcesBounds, BlockInfo) = Serde::deserialize(ref input).unwrap();
            let (message, bounds, header) = decoded;
            (message.to.into(), message.selector, message.calldata.len(), *message.calldata[1],
             bounds.max_amount, bounds.max_price_per_unit, header.block_number, input.len())
        }
    """, (97, 43, 2, 21, 450, 8, 132, 0), indexed=True)
    yield Project("reject/account_call_eq", """
        use starknet::account::Call;
        fn main(x:Call, y:Call) -> bool { x == y }
    """, error="E2311")
    point = "#[derive(Copy, Drop)] struct Point { n:u32 }\n"
    shifted = point + """
        impl Shifted of PartialEq<Point> {
            fn eq(lhs:@Point, rhs:@Point)->bool { *lhs.n + 1 == *rhs.n }
        }
    """
    yield Project("nested_eq/products", shifted + """
        #[derive(Copy, Drop, PartialEq)] struct Entry<T> { point:T, tag:u32 }
        fn main()->(bool,bool,bool,bool,bool) {
            let a = Point{n:1};
            let b = Point{n:2};
            let left = Entry{point:a,tag:3};
            let right = Entry{point:b,tag:3};
            (left==right, (a,3_u32)!=(b,3_u32), [a,b]==[b,b],
             PartialEq::eq(@left,@right), (@a,7_u32)==(@b,7_u32))
        }
    """, (1, 0, 0, 1, 1))
    yield Project("nested_eq/variants", shifted + """
        #[derive(Copy, Drop, PartialEq)] enum Shape { One:Point, Origin, Skip:u32 }
        fn main()->(bool,bool,bool,bool,bool) {
            let a=Point{n:1};
            let b=Point{n:2};
            let left:Result<Point,u32> = Result::Ok(a);
            let right:Result<Point,u32> = Result::Ok(b);
            (Shape::One(a)==Shape::One(b),Shape::Origin==Shape::Origin,
             Shape::One(a)!=Shape::Skip(1), Some(a)==Some(b), left==right)
        }
    """, (1, 1, 1, 1, 1))
    yield Project("nested_eq/arrays", shifted + """
        #[derive(Drop,PartialEq)] struct Batch { values:Array<Point> }
        fn main()->(bool,bool,bool,bool,bool) {
            let a = Point{n:1};
            let b = Point{n:2};
            let c = Point{n:3};
            let left = array![a,b];
            let right = array![b,c];
            let same = left==right;
            let views = left.span()==right.span();
            let shorter = left!=array![b];
            let equal = Batch{values:left}==Batch{values:right};
            (same,views,shorter,equal,array![Some(a),None]==array![Some(b),None])
        }
    """, (1, 1, 1, 1, 1))
    yield Project("nested_eq/callback", shifted + """
        fn compare<T, +PartialEq<T>, +Drop<T>>(a:T,b:T)->bool {
            Some(array![a]) == Some(array![b])
        }
        fn main()->bool { compare(Point{n:4}, Point{n:5}) }
    """, (1,))
    yield Project("nested_eq/override", point + """
        impl Override of PartialEq<Point> {
            fn eq(lhs:@Point, rhs:@Point)->bool { *lhs.n == *rhs.n }
            fn ne(lhs:@Point, rhs:@Point)->bool { *lhs.n == *rhs.n }
        }
        fn main()->(bool,bool,bool) {
            let x=Point{n:1};
            (x!=x,Some(x)!=Some(x),array![x]!=array![x])
        }
    """, (1, 0, 0))
    yield Project("nested_eq/once", shifted + """
        fn next(ref state:u32)->(Point,u32) {
            state+=1;
            (Point{n:state}, 9)
        }
        fn main()->(bool,u32) {
            let mut state=0_u32;
            let same=next(ref state)==next(ref state);
            (same,state)
        }
    """, (1, 2))
    traps = point + """
        impl Trap of PartialEq<Point> {
            fn eq(lhs:@Point, rhs:@Point)->bool { panic(array![31]) }
        }
        #[derive(Copy,Drop,PartialEq)] struct Pair { tag:u32, item:Point }
    """
    yield Project("nested_eq/short_circuit", traps + """
        fn main()->(bool,bool,bool) {
            let x=Point{n:7};
            let left=Pair{tag:0,item:x};
            let right=Pair{tag:1,item:x};
            (left==right, Some(x)==None, array![x]==array![x,x])
        }
    """, (0, 0, 0))
    for name, expr in (
        ("field", "Pair{tag:1,item:x}==Pair{tag:1,item:x}"),
        ("array", "array![x]==array![x]"),
    ):
        source = traps + "fn main()->bool{ let x=Point{n:7}; " + expr + " }"
        yield Project(f"nested_eq/panic_{name}", source, (31,), status="panic")
    for name, expr in (
        ("option", "Some(x)==Some(y)"),
        ("tuple", "(x,3_u32)==(y,3_u32)"),
        ("array", "array![x]==array![y]"),
    ):
        source = "fn compare<T,+Drop<T>>(x:T,y:T)->bool{" + expr + "} fn main()->bool{compare(1_u32,2)}"
        yield Project(f"reject/nested_eq_{name}_bound", source, error="E2311")
    yield Project("reject/nested_eq_box", "fn main()->bool{ BoxTrait::new(1_u32)==BoxTrait::new(1_u32) }",
                  error="E2311")
    yield Project("reject/nested_eq_no_derive", shifted + """
        #[derive(Copy, Drop)] struct Plain { p:Point }
        fn main()->bool { Plain{p:Point{n:1}}==Plain{p:Point{n:2}} }
    """, error="E2311")
    yield Project("nested_eq/values", """
        fn main()->(bool,bool,bool,bool) {
            let x: NonZero<u32> = 17_u32.try_into().unwrap();
            let y: NonZero<u32> = 19_u32.try_into().unwrap();
            let a: starknet::ContractAddress = 17.try_into().unwrap();
            let b: starknet::ContractAddress = 19.try_into().unwrap();
            let c: starknet::ClassHash = 17.try_into().unwrap();
            (x==x, x!=y, a==b, Some(c)==Some(c))
        }
    """, (1, 1, 0, 1))
    yield Project("nested_eq/field_extensions", """
        use core::qm31::{QM31Trait, qm31_const};
        fn main()->(bool,bool,bool,bool) {
            let a = qm31_const::<1,2,3,4>();
            let b = qm31_const::<1,2,3,5>();
            let [x,y,_,_] = a.unpack();
            (a==a, a==b, x==y, x==x)
        }
    """, (1, 0, 0, 1))
    yield Project("reject/nested_eq_storage", """
        fn main()->bool {
            let a: starknet::StorageAddress = 17.try_into().unwrap();
            a==a
        }
    """, error="E2311")
