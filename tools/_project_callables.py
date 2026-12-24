"""Exercise closure values, sealed function traits and generic ownership."""

from __future__ import annotations

from typing import Iterator

from _project_language import Project


def callables() -> Iterator[Project]:
    identity = "fn identity<T>(x:T)->T{x}"
    apply = "fn apply<F,impl Call:core::ops::FnOnce<F,(u32,)>>(f:F,x:u32)->Call::Output {f(x)}"
    for name, body, output in (
        ("clone", "let x=4_u32;let f=|v:u32|v+x;let g=f.clone();g(5)+f(1)", 14),
        ("tuple", "let (f,g)=(|x:u32|x+1,|x:u32|x+3);f(2)+g(3)", 9),
        ("transfer", "let g=apply(|x:u32|{let a=x;|y:u32|y+a},3);apply(g,4)", 7),
        ("branch", "let f=|x:u32|x+1;let g=if true {f}else{f};g(4)", 5),
        ("moved", "let x=array![1_u32,2];let f=||x;let g=identity(f);g().len()", 2),
        ("snapshot", "let f=|x:u32|x+1;let g=identity(@f);g(2)+g(3)", 7),
        ("alias", "let f=|x:u32|x+1;apply(f,2)+apply(f,3)+f(4)", 12),
        ("captures", "let y=4_u32;apply(|x:u32|x+apply(|a:u32|a+y,3),5)", 12),
        ("instances", "apply(|x|x+1,3)+apply(|x|x+2,4)", 10),
        ("typed", "let f=|x:u32|x+1;core::ops::Fn::<_,(u32,)>::call(@f,(3,))", 4),
        ("pair", "let f=|x:u32,y:u32|x+y;core::ops::Fn::call(@f,(2,3))", 5),
        ("once", "let x=array![1_u32,2];let f=||x;core::ops::FnOnce::call(f,()).len()", 2),
        ("array", "let k=5_u32;let f=|x:u32|x+k;let xs=array![f,f];let g=*xs.at(1);g(4)", 9),
        ("option", "Option::Some(3).map(identity(|x:u32|x+2)).unwrap()", 5),
        ("result", "let r:Result<u32,u32>=Result::Err(7);let f=identity(|x:u32|x+3);r.map_err(f).unwrap_err()", 10),
    ):
        yield Project("function/" + name, identity + apply + "fn main()->u32{" + body + "}",
                      (output,), indexed=name in {"transfer", "typed"})
    yield Project("function/method", """
        use core::ops::Fn as Shared;
        fn main()->u32 {
            let a=7_u32;
            let f=|x:u32| x+a;
            f.call(args:(3,)) + f.call((2,))
        }
    """, (19,), indexed=True)
    yield Project("function/associated", """
        fn run<F,T,+Drop<F>,impl C:core::ops::Fn<F,(T,)>>(f:F,x:T)->C::Output {
            C::call(@f,(x,))
        }
        fn main()->u32 { let base=4_u32; run(|x:u32|base+x,5) }
    """, (9,))
    features = ("associated_item_constraints",)
    shared = "fn run<F,+Drop<F>,+core::ops::Fn<F,(u32,)>[Output:u32]>(f:F)->u32{f(2)+f(5)}"
    yield Project("function/constrained", shared + "fn main()->u32{let x=4_u32;run(|n|n+x)}",
                  (15,), features=features, indexed=True)
    yield Project("function/linear", """
        struct Ticket { number:u32 }
        fn redeem<F,impl C:core::ops::FnOnce<F,()>>(f:F)->C::Output { C::call(f,()) }
        fn main()->u32 { let t=Ticket{number:9};redeem(||t).number }
    """, (9,))
    for name, body, error in (
        ("clone", "let a=array![1_u32];let f=||a;let g=f.clone();g().len()", "E0002"),
        ("called_twice", "let a=array![1_u32];let f=identity(||a);f().len()+f().len()", "E3001"),
        ("borrow_move", "let a=array![1_u32];let f=||a;let g=@f;g().len()", "E2138"),
        ("tuple", "let f=|x:u32|x;core::ops::Fn::call(@f,2)", "E2311"),
        ("receiver", "let f=|x:u32|x;core::ops::Fn::call(f,(2,))", "E2041"),
        ("implicit", "let f=|x:u32|x;f.call((3,))", "E0002"),
        ("named", "let f=identity(|x:u32|x);f(x:3)", "E2121"),
        ("expression", "(|x:u32|x+1)(2)", "E2133"),
        ("adjacent", "let x=2_u32;x+3 x", "E2133"),
        ("array", "let f=|x:u32|x;let xs=array![f];xs.len()", "E2053"),
        ("unit", "let xs:Array<()>=array![];xs.len()", "E2053"),
        ("nested", "let mut xs=array![];xs.append(((),()));xs.len()", "E2053"),
    ):
        yield Project("reject/function_" + name, identity + "fn main()->u32{" + body + "}", error=error)
    for name, expression, error in (
        ("output", "|x:u32|x==3", "E2308"),
        ("inputs", "|x:u8|x.into()", "E2302"),
        ("arity", "||3", "E2302"),
        ("not_callable", "3_u32", "E2311"),
    ):
        yield Project("reject/function_" + name, shared + "fn main()->u32{run(" + expression + ")}",
                      error=error, features=features)
    yield Project("reject/function_once_twice", """
        fn run<F,+core::ops::FnOnce<F,(u32,)>[Output:u32]>(f:F)->u32 {f(1)+f(2)}
        fn main()->u32 {run(|x:u32|x)}
    """, error="E3001", features=features)
    yield Project("reject/function_missing_drop", """
        fn run<F,impl C:core::ops::Fn<F,()>>(f:F)->C::Output {f()}
        fn main()->u32 {run(||4_u32)}
    """, error="E3002")
    yield Project("reject/function_sealed", """
        use core::ops::FnOnce;
        struct Ticket {n:u32}
        impl CallTicket of FnOnce<Ticket,()> {
            type Output=u32;
            fn call(self:Ticket,args:())->u32 {let _=args;self.n}
        }
        fn main()->u32 {let f=Ticket{n:3};f()}
    """, error="E2181")
    yield Project("reject/function_unused", """
        use core::ops::{Fn,FnOnce};
        fn main()->u32 {let f=|x:u32|x;f.call((2,))}
    """, warning="E2100")
    # Without the hint about the imports, the call is still ambiguous.
    yield Project("reject/function_ambiguous", """
        #[allow(unused_imports)]
        use core::ops::{Fn,FnOnce};
        fn main()->u32 {let f=|x:u32|x;f.call((2,))}
    """, error="E2046")
