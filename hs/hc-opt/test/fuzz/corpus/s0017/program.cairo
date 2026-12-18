// o2fuzz seed 17
fn main(n: felt252) -> (felt252, felt252, felt252, felt252, u32) {
    let mut f0: felt252 = 5;
    let mut f1: felt252 = 2;
    let mut f2: felt252 = 1000003;
    let mut f3: felt252 = 5;
    let mut u0: u32 = 0;
    let mut j: felt252 = n;
    while j != 0 {
        j -= 1;
        u0 = (u0 + u0) % 1000;
    }
    (f0, f1, f2, f3, u0)
}
