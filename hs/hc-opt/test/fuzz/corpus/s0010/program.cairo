// o2fuzz seed 10
#[inline(never)]
fn h0(a: felt252, b: felt252) -> felt252 {
    let mut acc = a;
    let mut k: felt252 = 0;
    while k != 1 {
        acc = acc * 3 + b + k;
        k += 1;
    }
    acc
}
fn main(n: felt252) -> (felt252, u32, u32) {
    let mut f0: felt252 = 18446744073709551629;
    let mut u0: u32 = 0;
    let mut u1: u32 = 1;
    let mut i: felt252 = 0;
    loop {
        if i == n { break; }
        f0 = h0(f0, i);
        f0 = f0 - 5;
        if i == 17 { break; }
        u1 = u1 + 100000000;
        i += 1;
    }
    (f0, u0, u1)
}
