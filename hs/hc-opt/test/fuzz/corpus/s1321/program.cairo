// o2fuzz seed 1321
#[inline(never)]
fn h0(a: felt252, b: felt252) -> felt252 {
    a * 2 + b + 11
}
fn main(n: felt252) -> (felt252, felt252, felt252, felt252) {
    let mut f0: felt252 = 5;
    let mut f1: felt252 = 2;
    let mut f2: felt252 = 11;
    let mut f3: felt252 = 3;
    let mut i: felt252 = 0;
    while i != n {
        f0 = f0 + 7;
        f2 = h0(f1, i);
        f0 = f0 * f0;
        if f3 == 1000003 { break; }
        i += 1;
    }
    (f0, f1, f2, f3)
}
