// o2fuzz seed 163
#[inline(never)]
fn h0(a: felt252, b: felt252) -> felt252 {
    a * 2 + b + 18446744073709551629
}
fn main(n: felt252) -> (felt252, felt252, felt252, felt252) {
    let mut f0: felt252 = 5;
    let mut f1: felt252 = 3;
    let mut f2: felt252 = 7;
    let mut f3: felt252 = 3;
    let mut i: felt252 = 0;
    loop {
        if i == n { break; }
        f1 = h0(f1, i);
        f2 = f1 - 7;
        f0 = h0(f2, f0);
        i += 1;
    }
    (f0, f1, f2, f3)
}
