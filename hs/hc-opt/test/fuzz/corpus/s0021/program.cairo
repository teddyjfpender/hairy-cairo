// o2fuzz seed 21
#[inline(never)]
fn h0(a: felt252, b: felt252) -> felt252 {
    a * 3 + b + 1000003
}
fn main(n: felt252) -> (felt252, felt252, u32, u32) {
    let mut f0: felt252 = 5;
    let mut f1: felt252 = 13;
    let mut u0: u32 = 1;
    let mut u1: u32 = 100;
    let mut i: felt252 = 0;
    loop {
        if i == n { break; }
        u0 = (u0 * 3 + 7) % 65521;
        u0 = u0 / 2 + 9;
        f1 = f1 * 2 + f0;
        u0 = u0 + 100000000;
        f0 = h0(f0, i);
        i += 1;
    }
    (f0, f1, u0, u1)
}
