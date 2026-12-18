"""Differential fixtures for native ranges and iterator protocols."""

from __future__ import annotations

from typing import Iterator

from _project_language import Project


def ranges() -> Iterator[Project]:
    yield Project("range/fields", """
        use core::ops::{Range as Window, RangeInclusive};
        fn main()->(u32,u32,u32,u32) {
            let mut r = Window { start:2_u32, end:8 };
            r.start += 1;
            let s:RangeInclusive<u32> = r.start..=r.end;
            let t=RangeInclusive { end:9, ..s };
            let Window { start,end }=r;
            (start,end,t.start,t.end)
        }
    """, (3, 8, 3, 9))
    yield Project("range/snapshots", """
        use core::ops::{RangeTrait as Tests, RangeInclusiveTrait};
        fn main()->(bool,bool,bool,bool,bool,bool) {
            let a=1_u32..4;
            let b=1_u32..=4;
            (a.contains(item:@1), a.contains(@4), (@b).contains(@4),
             Tests::<u32>::contains(@a,@3), (3_u8..3).is_empty(), (3_u8..=3).is_empty())
        }
    """, (1, 0, 1, 1, 1, 0), indexed=True)
    yield Project("range/borrowed_equality", """
        #[derive(Drop,PartialEq)] struct Bound { n:u32 }
        fn main()->(bool,u32,bool,u32) {
            let a=2_u32..=4;
            let b=a.clone();
            let x=Bound{n:1};
            let y=Bound{n:1};
            (a==b,a.end,x==y,x.n+y.n)
        }
    """, (1, 4, 1, 2))
    yield Project("range/move_fields", """
        fn main()->(u32,u32) {
            let r=array![1_u32]..array![2_u32];
            let mut a=r.start;
            let mut b=r.end;
            (a.pop_front().unwrap(),b.pop_front().unwrap())
        }
    """, (1, 2))
    yield Project("range/evaluation_order", """
        fn tick(ref state:u32)->u32 { let previous=state; state+=1; previous }
        fn main()->(u32,u32,u32) {
            let mut state=1_u32;
            let mut left=0_u32;
            let mut right=0_u32;
            for x in tick(ref state)..tick(ref state) { left+=x; }
            for x in tick(ref state)..=tick(ref state) { right+=x; }
            (left,right,state)
        }
    """, (1, 7, 5))
    yield Project("range/limits", """
        fn main()->(u32,u32,u32,u32) {
            let mut a=0_u32;
            let mut b=0_u32;
            let mut c=0_u32;
            let mut d=0_u32;
            for _ in 253_u8..=255 { a+=1; }
            for _ in 123_i8..=127 { b+=1; }
            for _ in 255_u8..=255 { c+=1; continue; }
            for _ in 255_u8..255 { d+=1; }
            (a,b,c,d)
        }
    """, (3, 5, 1, 0))
    yield Project("range/outer", """
        fn until(stop:u32)->u32 {
            for x in 1_u32..=5 { if x==stop { return x; } }
            0
        }
        fn main()->(u32,u32,u32) {
            let mut n=0_u32;
            for a in 0_u32..=4 {
                if a==4 { break; }
                if a==2 { continue; }
                for b in 1_u32..=a { n+=b; }
            }
            (n,until(5),until(7))
        }
    """, (7, 5, 0))
    yield Project("range/wide", """
        fn main()->(u256,u256,u256) {
            let mut a=0_u256;
            let mut b=0_u256;
            let mut c=0_u256;
            for i in 3_u256..6 { a+=i; }
            for i in 3_u256..=6 { b+=i; }
            for i in 6_u256..3 { c+=i; }
            (a,b,c)
        }
    """, (12, 0, 18, 0, 0, 0))
    yield Project("range/projected", """
        use core::ops::RangeInclusiveIterator;
        #[derive(Drop)] struct Window { state:RangeInclusiveIterator<u8>, tag:u8 }
        fn main()->(u8,u8,u8,u8) {
            let mut w=Window{state:(254_u8..=255).into_iter(),tag:11};
            (w.state.next().unwrap(),Iterator::next(ref w.state).unwrap(),
             w.state.next().unwrap_or(3), w.tag)
        }
    """, (254, 255, 3, 11))
    for family, op, values in (("open", "..", (1, 1, 2, 9, 9)), ("inclusive", "..=", (1, 1, 2, 3, 9))):
        yield Project("range/next_" + family, """
            fn main()->(u8,u8,u8,u8,u8) {
                let mut it=IntoIterator::into_iter(1_u8$3);
                let mut other=it.clone();
                (it.next().unwrap(),other.next().unwrap(),Iterator::next(ref it).unwrap(),
                 it.next().unwrap_or(9),it.next().unwrap_or(9))
            }
        """.replace("$", op), values)
        yield Project("range/into_loop_" + family, """
            fn main()->(u32,u32) {
                let mut it=(1_u32$6).into_iter();
                let first=it.next().unwrap();
                let mut n=0_u32;
                for x in it { n+=x; }
                (first,n)
            }
        """.replace("$", op), (1, 14 if family == "open" else 20))
        yield Project("reject/range_moved_" + family, """
            fn main()->u32 {
                let r=2_u32$5;
                let mut n=0_u32;
                for x in r { n+=x; }
                for x in r { n+=x; }
                n
            }
        """.replace("$", op), error="E3001")
    for name, src, code in (
        ("missing_trait", "fn main()->bool { (1_u8..4).contains(@1) }", "E0002"),
        ("missing_borrow", "use core::ops::RangeTrait; fn main()->bool { (1_u8..4).contains(1) }", "E2315"),
        ("mismatch", "fn main()->u32 { (1_u32..=2_u8).start }", "E2041"),
        ("felt", "fn main(){ for _ in 0_felt252..4 {} }", "E2137"),
        ("untyped", "fn main(){ for _ in 0..=4 {} }", "E2311"),
        ("immutable", "fn main()->u8 { let it=(1_u8..3).into_iter(); it.next().unwrap() }", "E2080"),
        ("private_field", "fn main()->u8 { (1_u8..=3).into_iter().cur }", "E2059"),
        ("private_module", "fn main()->core::ops::range::Range<u32> { 1..3 }", "E2099"),
        ("iterator_eq", "fn main()->bool { (1_u8..3).into_iter() == (1_u8..3).into_iter() }", "E2311"),
    ):
        yield Project("reject/range_" + name, src, error=code)
