// Review counterexample base: `x` lives in an ap-based cell across the call to `bar`.
#[inline(never)]
fn foo(a: felt252) -> felt252 { a * a }
#[inline(never)]
fn bar(a: felt252) -> felt252 { a + a }

fn main() -> felt252 {
    let x = foo(3);
    let y = bar(4);
    x + y
}
