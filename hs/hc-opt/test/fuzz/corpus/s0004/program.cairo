// o2fuzz seed 4
fn main(n: felt252) -> (felt252, felt252, u32) {
    let mut f0: felt252 = 11;
    let mut f1: felt252 = 13;
    let mut u0: u32 = 1;
    let mut i: felt252 = 0;
    while i != n {
        u0 = u0 + 3;
        i += 1;
    }
    (f0, f1, u0)
}
