// Census: build a felt252 array, then sum it by popping the span front (no index bounds check).
#[inline(never)]
fn build(n: u32) -> Array<felt252> {
    let mut a: Array<felt252> = array![];
    let mut i: u32 = 0;
    while i != n {
        a.append(i.into());
        i += 1;
    }
    a
}

#[inline(never)]
fn sum(mut a: Span<felt252>) -> felt252 {
    let mut acc: felt252 = 0;
    while let Option::Some(v) = a.pop_front() {
        acc += *v;
    }
    acc
}

fn main() -> felt252 {
    let a = build(500);
    sum(a.span())
}
