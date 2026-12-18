"""Pinned VM and source checks for mutable and lazy iteration."""

from __future__ import annotations

from typing import Iterator

from _project_language import Project


def iterators() -> Iterator[Project]:
    yield Project("iter/owned", """
        fn main()->(u32,u32,u32) {
            let mut a:core::array::ArrayIter<u32> = array![1,2,3].into_iter();
            let mut b:core::option::OptionIter<u32> = Some(7).into_iter();
            let first=Iterator::next(ref a).unwrap();
            (first,a.sum(),b.next().unwrap()+b.next().unwrap_or(5))
        }
    """, (1, 5, 12))
    yield Project("iter/views", """
        fn main()->(u32,u32,u32) {
            let xs=array![1_u32,2,3];
            let mut a:core::array::SpanIter<u32> = (@xs).into_iter();
            let mut b=a;
            let mut n=0_u32;
            for x in @[4_u32,5,6] { n+=*x; }
            (*a.next().unwrap(),*b.next().unwrap(),n+xs.len())
        }
    """, (1, 1, 18), indexed=True)
    yield Project("iter/variants", """
        fn main()->(u32,u32,u32) {
            let r:Result<u32,u8> = Result::Ok(7);
            let e:Result<u32,u8> = Result::Err(1);
            let mut n=0_u32;
            for x in Some(3_u32) {n+=x;}
            for x in r {n+=x;}
            (n,e.into_iter().count(),Option::<u32>::None.into_iter().sum())
        }
    """, (10, 0, 0))
    yield Project("iter/advance", """
        fn main()->(u32,u32,u32,u32) {
            let mut it=(1_u32..5).into_iter();
            let a=it.nth(1).unwrap();
            let b=it.advance_by(7);
            let mut empty=(5_u32..3).into_iter();
            let skipped=empty.advance_by(0);
            skipped.unwrap();
            (a,b.unwrap_err().into(),it.count(),empty.count())
        }
    """, (2, 5, 0, 0))
    yield Project("iter/argument_order", """
        fn main()->(u32,u32) {
            let mut it=(1_u32..=6).into_iter();
            let n=it.nth(it.next().unwrap()).unwrap();
            (n,it.sum())
        }
    """, (3, 15))
    yield Project("iter/short_circuit", """
        fn main()->(bool,u32,bool,u32,u32,u32) {
            let mut a=(1_u32..6).into_iter();
            let mut b=(1_u32..6).into_iter();
            let mut c=(1_u32..6).into_iter();
            (a.any(|x|x==2),a.next().unwrap(),b.all(|x|x!=2),b.next().unwrap(),
             c.find(|x|*x==2).unwrap(),c.next().unwrap())
        }
    """, (1, 3, 0, 3, 2, 3))
    yield Project("iter/fold", """
        fn main()->(u32,u32,u32) {
            let n=7_u32;
            let combine=|a:u32,x:u32|a+n+x;
            let left=array![1_u32,2,3,4].into_iter().fold(1_u32,combine);
            let right=Iterator::fold((1_u32..5).into_iter(),1_u32,|a,x|2*a+x);
            (left,right,combine(1,2))
        }
    """, (39, 42, 10))
    yield Project("iter/linear_accumulator", """
        fn main()->u32 {
            let values:Array<u32> = (1_u32..5).into_iter().fold(array![],
                |mut acc:Array<u32>,x| { acc.append(x); acc });
            values.into_iter().product()
        }
    """, (24,))
    yield Project("iter/empty", """
        fn main()->(u32,u32,bool,bool,bool) {
            let mut it=(3_u32..=1).into_iter();
            let copy=(3_u32..=1).into_iter();
            (copy.product(),it.next().unwrap_or(17),it.any(|x|x==1),it.all(|x|x==2),it.last().is_none())
        }
    """, (1, 17, 0, 1, 1))
    yield Project("iter/captured", """
        fn main()->(u32,u32) {
            let bias=array![1_u32,2,3];
            let f=|x:u32|x+bias.len();
            let mut mapped=(1_u32..=4).into_iter().map(f);
            let head=mapped.next().unwrap();
            (head,mapped.filter(|x|*x!=6).map(|x|x*3).sum()+f(0))
        }
    """, (4, 39))
    yield Project("iter/collect", """
        fn main()->(u32,u32,u32) {
            let a=(1_u32..=4).into_iter().filter(|x|*x!=2).map(|x|x+3).collect();
            let values:Array<u32> = a;
            let views=values.span().into_iter().collect::<Array<@u32>>();
            (values.len(),views.len(),values.into_iter().sum())
        }
    """, (3, 3, 17))
    yield Project("iter/pair", """
        fn main()->(u32,u32,u32) {
            let mut n=0_u32;
            for (index,x) in (1_u32..5).into_iter().enumerate(){ n+=index*x; }
            let mut k=0_u32;
            for (x,y) in array![1_u32,2,3].into_iter().zip(array![10_u32,20]){ k+=x*y; }
            (n,k,core::iter::zip(Some(4_u32),0_u32..9).count())
        }
    """, (20, 50, 1))
    yield Project("iter/chain", """
        fn main()->u32 {
            array![1_u32,2].into_iter().chain(3_u32..=6).take(4).sum()
        }
    """, (10,))
    yield Project("iter/peek", """
        use core::iter::PeekableTrait;
        fn main()->(u32,u32,u32,u32,u32) {
            let mut it=(1_u32..4).into_iter().peekable();
            (it.peek().unwrap(),PeekableTrait::peek(ref it).unwrap(),it.next().unwrap(),
             it.peek().unwrap(),it.sum())
        }
    """, (1, 1, 1, 2, 5), indexed=True)
    yield Project("iter/peek_empty", """
        use core::iter::PeekableTrait;
        fn main()->(bool,bool,bool) {
            let mut it=(3_u32..3).into_iter().peekable();
            (it.peek().is_none(),it.peek().is_none(),it.next().is_none())
        }
    """, (1, 1, 1))
    for count in (1, 2):
        yield Project("iter/lazy_" + str(count), """
            fn main()->u32 {
                (1_u32..5).into_iter().map(|x|if x==2 { panic(array![91]) } else { x })
                    .take($).sum()
            }
        """.replace("$", str(count)), (1 if count == 1 else 91,), status="success" if count == 1 else "panic")
    countdown = """
        #[derive(Drop)] struct Counter { value:u32 }
        impl Walk of core::iter::Iterator<Counter> {
            type Item=u32;
            fn next(ref self:Counter)->Option<u32> {
                if self.value==0 { return None; }
                let x=self.value;
                self.value-=1;
                Some(x)
            }
        }
    """
    yield Project("iter/source_impl", countdown + """
        #[derive(Drop)] struct Start { n:u32 }
        impl Begin of IntoIterator<Start> {
            type IntoIter=Counter;
            fn into_iter(self:Start)->Counter { Counter{value:self.n} }
        }
        fn main()->(u32,u32) {
            let mut n=0_u32;
            let start=Start{n:4};
            for x in start {n+=x;}
            let other=Start{n:4};
            (n,other.into_iter().map(|x|x+1).take(2).sum())
        }
    """, (10, 9), indexed=True)
    yield Project("iter/generic_impl", """
        #[derive(Drop)] struct Single<T>{x:Option<T>}
        impl Walk<T> of Iterator<Single<T>> {
            type Item=T;
            fn next(ref self:Single<T>)->Option<T> {
                let item=self.x;
                self.x=None;
                item
            }
        }
        fn main()->u32 { Single{x:Some(7_u32)}.sum() }
    """, (7,))
    yield Project("iter/temporaries", """
        #[derive(Drop)] struct Container {data:Array<u32>}
        fn fresh()->Container {Container{data:array![5_u32]}}
        fn main()->(u32,u32,u32,u32) {
            (fresh().data.pop_front().unwrap(),array![3_u32].pop_front().unwrap(),
             *array![4_u32].span().pop_front().unwrap(),Some(6_u32).take().unwrap())
        }
    """, (5, 3, 4, 6))
    for name, old, new, code in (
        ("return", "Item=u32", "Item=u8", "E2045"),
        ("ref", "ref self", "mut self", "E2034"),
        ("name", "self", "owner", "E2036"),
        ("type", "ref self:Counter", "ref self:Counter,k:u32", "E2029"),
    ):
        yield Project("reject/iter_impl_" + name, countdown.replace(old, new) + "fn main()->u32{1}", error=code)
    for name, src, code in (
        ("immutable", "let a=Some(3_u32).into_iter(); a.next().unwrap()", "E2080"),
        ("array_move", "let mut a=array![3_u32].into_iter();let mut b=a;a.next().unwrap()+b.next().unwrap()", "E3001"),
        ("take_move", "let a=(1_u32..4).into_iter().take(2);a.sum()+a.sum()", "E3001"),
        ("fold_arity", "Some(1_u32).into_iter().fold(1_u32,|x|x)", "E2302"),
        ("take_arg", "array![1_u32].into_iter().take(1_u8).sum()", "E2041"),
        ("zip_arg", "(1_u32..5).into_iter().zip(5_u32).count()", "E2311"),
        ("peek_trait", "(1_u32..4).into_iter().peekable().peek().unwrap()", "E0002"),
        ("untyped", "let _=Some(3_u32).into_iter().collect();7", "E2314"),
        ("ambiguous", "let xs=Some(3_u32).into_iter().collect();xs.len()", "E2046"),
        ("borrow", "let mut a=Some(3_u32).into_iter();a.find(|x|x==3).unwrap()", "E2315"),
        ("temporary", "ArrayTrait::pop_front(ref array![1_u32]).unwrap()", "E2079"),
        ("private", "let it=array![1_u32].into_iter();it.array.len()", "E2059"),
        ("unsupported", "let mut n=0_u32;for x in [1_u32,2] {n+=x;}n", "E2137"),
    ):
        yield Project("reject/iter_" + name, "fn main()->u32{" + src + "}", error=code)
    yield Project("reject/iter_discard", """
        fn main()->u32 { let mut it=(0_u32..4).into_iter(); it.next(); 7 }
    """, warning="E2064")
    yield Project("reject/iter_discard_fn", """
        #[must_use] fn check()->u32 { 1 }
        fn main()->u32 { check(); 7 }
    """, warning="E2069")
