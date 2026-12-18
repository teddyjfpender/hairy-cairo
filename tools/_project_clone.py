"""Clone implementations, owning and borrowed span conversions and appends."""

from __future__ import annotations

from typing import Iterator

from _project_language import Project


def clones() -> Iterator[Project]:
    yield Project("clone/owned_and_borrowed", """
        fn main()->(u32,u32,u32) {
            let mut xs=array![1_u32,2,3];
            let mut ys=xs.clone();
            xs.append(7);
            ys.append(8);
            (*xs.at(3),*ys.at(3),Clone::<Array<u32>>::clone(self:@ys).len())
        }
    """, (7, 8, 4))
    yield Project("clone/array_append", """
        fn main()->(u32,u32,u32) {
            let mut xs=array![1_u32,2,3];
            xs.append_span(xs.span().slice(start:1,length:2));
            ArrayTrait::append_span(ref xs,span:xs.span());
            (xs.len(),*xs.at(3),*xs.at(9))
        }
    """, (10, 2, 3))
    yield Project("clone/projected_append", """
        #[derive(Drop)]
        struct Bag { n:u32, data:Array<u32> }
        fn main()->(u32,u32,u32) {
            let mut bag=Bag{n:9,data:array![1_u32,2]};
            bag.data.append_span(bag.data.span());
            (bag.n,bag.data.len(),*bag.data.at(3))
        }
    """, (9, 4, 2))
    yield Project("clone/empty", """
        fn main()->(u32,u32) {
            let xs:Array<u32> = array![];
            let mut ys=xs.clone();
            ys.append_span(xs.span());
            (xs.len(),ys.len())
        }
    """, (0, 0))
    yield Project("clone/custom", """
        #[derive(Drop)]
        struct X { value:u32 }
        impl Custom of Clone<X> {fn clone(self:@X)->X {X{value:*self.value+1}}}
        #[derive(Clone,Drop)]
        struct Boxed<T> { nested:T }
        fn main()->(u32,u32,u32) {
            let mut xs=array![X{value:3},X{value:7}];
            xs.append_span(xs.span());
            let ys=xs.clone();
            let a=Boxed{nested:X{value:12}};
            (*xs.at(3).value,*ys.at(3).value,a.clone().nested.value)
        }
    """, (8, 9, 13), indexed=True)
    yield Project("clone/custom_generic", """
        #[derive(Drop)]
        struct X { n:u32 }
        impl XC of Clone<X> {fn clone(self:@X)->X {X{n:*self.n+1}}}
        fn copy<T,impl I:Clone<T>>(a:@T)->T { I::clone(a) }
        fn main()->(u32,u32) {
            let xs=array![X{n:5}];
            let x=X{n:13};
            (*copy(@xs).at(0).n,copy(@x).n)
        }
    """, (6, 14))
    yield Project("clone/generic", """
        fn duplicate<T,+Clone<T>>(x:@T)->T { x.clone() }
        fn cheap<T,+Copy<T>>(x:@T)->T { Clone::clone(x) }
        fn main()->(u32,u32,u32) {
            let x=(array![2_u32,4],array![1_u32,2,3]);
            let (a,b)=duplicate(@x);
            (a.len(),b.len(),cheap(@8_u32))
        }
    """, (2, 3, 8))
    yield Project("clone/enum", """
        #[derive(Drop,Clone)]
        enum Tree { Values:Array<u32>, Empty }
        fn observe(x:Tree)->u32 {
            match x { Tree::Values(v)=>v.len(), Tree::Empty=>7 }
        }
        fn main()->(u32,u32) {
            let a=Tree::Values(array![1,2,3]);
            (observe(a.clone())+observe(a),observe(Tree::Empty.clone()))
        }
    """, (6, 7))
    yield Project("clone/fixed", """
        fn main()->(u32,u32,u32) {
            let xs=[array![5_u32],array![6_u32,7]];
            let [a,b]=xs.clone();
            (a.len(),*b.at(1),xs.span().len())
        }
    """, (1, 7, 2))
    yield Project("clone/nested", """
        fn main()->(u32,u32) {
            let a=array![array![1_u32],array![2_u32,3]];
            let mut b=a.clone();
            b.append_span(a.span());
            let mut n=0_u32;
            for inner in b {n+=inner.into_iter().sum();}
            (n,a.len())
        }
    """, (12, 2))
    yield Project("clone/iterator_tail", """
        fn main()->(u32,u32,u32) {
            let mut it=array![1_u32,2,3].into_iter();
            let _=it.next();
            let mut other=it.clone();
            (other.next().unwrap(),it.next().unwrap(),other.sum())
        }
    """, (2, 2, 3))
    yield Project("clone/ranges", """
        fn main()->(u32,u32) {
            let a=array![1_u32]..=array![2_u32,3];
            let b:core::ops::Range<ByteArray> = "abc".."defghi";
            (a.clone().end.len()+a.start.len(), b.clone().start.len()+b.end.len())
        }
    """, (3, 9))
    yield Project("clone/once", """
        fn source(ref n:u32)->Array<u32> { n+=1; array![n] }
        fn main()->(u32,u32) {
            let mut n=1;
            let a=source(ref n).clone();
            (n,*a.at(0))
        }
    """, (2, 2))
    yield Project("clone/convert_span", """
        fn main()->(u32,u32,u32,u32) {
            let a=array![3,5,7];
            let s:Span<u32> = (@a).into();
            let mut b:Array<u32> = s.slice(1,2).into();
            let view:@Array<u32> = s.into();
            b.append(9);
            (*s.at(0),*b.at(0),*view.at(2),a.len())
        }
    """, (3, 5, 7, 3))
    yield Project("clone/consuming_conversion", """
        fn main()->(u32,u32,u32) {
            let a=array![2,4];
            let s:Span<u32> = a.into();
            let fixed=[6_u32,7];
            let b:Span<u32> = (@fixed).into();
            let c:Span<u32> = (@BoxTrait::new(@fixed)).into();
            (*s.at(1),*b.at(0),*c.at(1))
        }
    """, (4, 6, 7), indexed=True)

    for name, body, code in (
        ("moved", "let x=array![1_u32];let y:Span<u32>=x.into();x.len()+y.len()", "E3001"),
        ("fixed_into", "let s:Span<u32>=[2_u32,3].into();s.len()", "E2311"),
        ("wrong_view", "let s:@Array<u32>=array![3_u32].into();s.len()", "E2311"),
        ("wrong_owned", "let a:Array<u32>=(@array![3_u32]).into();a.len()", "E2311"),
        ("append_type", "let mut a=array![1_u32];a.append_span(@a);a.len()", "E2041"),
        ("append_immutable", "let a=array![1_u32];a.append_span(a.span());a.len()", "E2080"),
        ("append_ref", "let mut a=array![1_u32];ArrayTrait::append_span(a,a.span());a.len()", "E2081"),
        ("option", "Some(array![1_u32]).clone().unwrap().len()", "E0002"),
        ("bare", "clone(@array![1_u32]).len()", "E0006"),
        ("generic", "array![3_u32].clone::<u32>().len()", "E2163"),
        ("qualification", "Clone::clone(array![1_u32]).len()", "E2041"),
        ("bad_name", "Clone::clone(value:@array![1_u32]).len()", "E2124"),
    ):
        yield Project("reject/clone_" + name, "fn main()->u32{" + body.replace(">=", "> =") + "}", error=code)
    yield Project("reject/clone_derive", """
        #[derive(Drop,Clone)]
        struct X{v:Option<Array<u32>>}
        fn main()->u32{0}
    """, error="E2311")
    yield Project("reject/clone_overlapping", """
        #[derive(Drop,Copy,Clone)]
        struct X{v:u32}
        fn main()->u32{X{v:7}.clone().v}
    """, error="E2313")
    yield Project("reject/clone_missing_bound", """
        fn duplicate<T>(x:@T)->T{x.clone()}
        fn main()->u32{duplicate(@5_u32)}
    """, error="E0002")
    yield Project("reject/clone_ignored", "fn main()->u32{array![1_u32].clone();7}", warning="E2069")


def dereferences() -> Iterator[Project]:
    yield Project("deref/nested_containers", """
        fn main()->(u32,u32,u32,u32) {
            let a=BoxTrait::new(NullableTrait::new(array![3_u32,8]));
            let b=NullableTrait::new(array![5_u32]);
            let c=BoxTrait::new(array![9_u32,7]);
            let d=NullableTrait::new(Some(2_u32));
            (*a[1],b.clone().len(),*c.span().at(0),d.map(|x|x+3).unwrap())
        }
    """, (8, 1, 9, 5))
    yield Project("deref/owned_loop", """
        fn main()->(u32,u32) {
            let a=NullableTrait::new(array![1_u32,2,3]);
            let b=BoxTrait::new(array![4_u32,5]);
            let mut n=0;
            for x in a {n+=x;}
            (n,b.into_iter().sum())
        }
    """, (6, 9))
    yield Project("deref/explicit", """
        fn main()->(u32,u32,u32) {
            let a=BoxTrait::new(array![1_u32,2]);
            let b=NullableTrait::new(77_u32);
            (Deref::<Box<Array<u32>>>::deref(a).len(),core::ops::Deref::deref(b),Deref::deref(@5_u32))
        }
    """, (2, 77, 5), indexed=True)
    inner = """
        #[derive(Copy,Drop)]
        struct Inner { n:u32 }
        trait Read{fn read(self:@Inner)->u32;}
        impl Reader of Read{fn read(self:@Inner)->u32{*self.n+1}}
    """
    generic = inner + """
        #[derive(Drop)]
        struct Wrap<T>{inner:T}
        impl Reveal<T> of Deref<Wrap<T>> {
            type Target=T;
            fn deref(self:Wrap<T>)->T{self.inner}
        }
    """
    yield Project("deref/generic", generic + """
        fn main()->(u32,u32,u32) {
            let a=Wrap{inner:Inner{n:5}};
            let b=Wrap{inner:Inner{n:7}};
            let c=Wrap{inner:array![4_u32,7]};
            (a.read(),b.n,Deref::<Wrap<Array<u32>>>::deref(c).len())
        }
    """, (6, 7, 2))
    yield Project("deref/borrowed", inner + """
        #[derive(Drop)]
        struct Wrap{inner:Inner}
        impl Reveal of Deref<@Wrap> {
            type Target=@Inner;
            fn deref(self:@Wrap)->@Inner{self.inner}
        }
        fn main()->(u32,u32,u32) {
            let x=Wrap{inner:Inner{n:11}};
            (*(@x).n,(@x).read(),x.inner.n)
        }
    """, (11, 12, 11))
    yield Project("deref/user_iter", generic + """
        fn main()->(u32,u32,u32) {
            let a=Wrap{inner:array![2_u32,3]};
            let b=Wrap{inner:array![5_u32,6]};
            let c=Wrap{inner:array![7_u32,8]};
            (*a[0],b.into_iter().sum(),c.clone().len())
        }
    """, (2, 11, 2), indexed=True)
    for name, prefix, expression, error in (
        ("after", generic, "let x=Wrap{inner:Inner{n:5}};let n=x.n;n+x.inner.n", "E3001"),
        ("twice", generic, "let x=Wrap{inner:Inner{n:5}};x.read()+x.read()", "E3001"),
        ("assignment", generic, "let mut x=Wrap{inner:Inner{n:5}};x.n=2;x.n", "E2084"),
        ("view", generic, "let x=Wrap{inner:Inner{n:5}};(@x).read()", "E0002"),
        ("box_ref", "", "let mut x=BoxTrait::new(array![3_u32]);x.append(2);5", "E0002"),
        ("box_twice", "", "let x=BoxTrait::new(array![3_u32]);x.len()+x.len()", "E3001"),
        ("box_view", "", "let x=BoxTrait::new(array![3_u32]);(@x).len()", "E0002"),
    ):
        yield Project("reject/deref_" + name, prefix + "fn main()->u32{" + expression + "}", error=error)
