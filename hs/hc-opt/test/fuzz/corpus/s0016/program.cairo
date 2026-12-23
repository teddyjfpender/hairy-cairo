// o2fuzz seed 16
fn main(n: felt252) -> (felt252, felt252, felt252, u32, u32) {
    let mut f0: felt252 = 5;
    let mut f1: felt252 = 11;
    let mut f2: felt252 = 3;
    let mut u0: u32 = 100;
    let mut u1: u32 = 0;
    let mut i: felt252 = 0;
    loop {
        if i == n { break; }
        if f1 == 3 { break; }
        f1 = f2 * f0;
        u0 = (u0 + u0) % 1000;
        f1 = f1 + f1;
        i += 1;
    }
    (f0, f1, f2, u0, u1)
}
