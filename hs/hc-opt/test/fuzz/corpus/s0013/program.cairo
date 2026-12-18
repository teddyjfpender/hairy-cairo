// o2fuzz seed 13
fn main(n: felt252) -> (felt252, felt252, felt252, u32) {
    let mut f0: felt252 = 3;
    let mut f1: felt252 = 2;
    let mut f2: felt252 = 3;
    let mut u0: u32 = 1;
    let mut i: felt252 = 0;
    while i != n {
        u0 = u0 + 1;
        f0 = f1 - 11;
        i += 1;
    }
    (f0, f1, f2, u0)
}
