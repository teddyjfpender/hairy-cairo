// o2fuzz seed 14
#[inline(never)]
fn h0(a: felt252, b: felt252) -> felt252 {
    a * 3 + b + 0
}
fn main(n: felt252) -> (felt252,) {
    let mut f0: felt252 = 5;
    let mut j: felt252 = n;
    while j != 0 {
        j -= 1;
        f0 = f0 + j;
        f0 = h0(f0, f0);
        f0 = f0 + j;
    }
    (f0,)
}
