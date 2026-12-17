// Census: a felt252-only loop (felt counter, felt accumulator). The closest modern-Cairo analogue
// of a Cairo 0 loop: no integer types, so no overflow range checks; gas and loop-as-recursion
// framing remain.
#[inline(never)]
fn sum(n: felt252) -> felt252 {
    let mut acc: felt252 = 0;
    let mut i: felt252 = 0;
    while i != n {
        acc = acc + i;
        i = i + 1;
    }
    acc
}

fn main() -> felt252 {
    sum(1000)
}
