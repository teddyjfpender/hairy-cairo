// o2fuzz seed 318
#[inline(never)]
fn h0(a: felt252, b: felt252) -> felt252 {
    a * 2 + b + 2
}
fn main(n: felt252) -> (felt252, u32, u32) {
    let mut f0: felt252 = 11;
    let mut u0: u32 = 1;
    let mut u1: u32 = 5;
    let mut i: felt252 = 0;
    loop {
        if i == n { break; }
        f0 = f0 * 2 + f0;
        f0 = f0 * 3 + f0;
        f0 = h0(f0, i);
        if f0 == 1 { break; }
        i += 1;
    }
    (f0, u0, u1)
}
