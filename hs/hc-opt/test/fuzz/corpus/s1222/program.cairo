// o2fuzz seed 1222
#[inline(never)]
fn h0(a: felt252, b: felt252) -> felt252 {
    a * 3 + b + 0
}
fn main(n: felt252) -> (felt252, felt252, felt252, felt252, u32, u32) {
    let mut f0: felt252 = 7;
    let mut f1: felt252 = 18446744073709551629;
    let mut f2: felt252 = 13;
    let mut f3: felt252 = 1000003;
    let mut u0: u32 = 5;
    let mut u1: u32 = 1;
    let mut i: felt252 = 0;
    while i != n {
        f1 = f0 * 2 + f0;
        if u0 > 500 { break; }
        f0 = h0(f0, i);
        f3 = f1 - 2;
        i += 1;
    }
    (f0, f1, f2, f3, u0, u1)
}
