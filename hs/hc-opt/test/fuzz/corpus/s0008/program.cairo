// o2fuzz seed 8
fn main(n: felt252) -> (felt252, felt252, u32) {
    let mut f0: felt252 = 2;
    let mut f1: felt252 = 3;
    let mut u0: u32 = 0;
    let mut i: felt252 = 0;
    loop {
        if i == n { break; }
        u0 = u0 + 100000000;
        i += 1;
    }
    (f0, f1, u0)
}
