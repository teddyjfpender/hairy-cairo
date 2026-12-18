// o2fuzz seed 9
fn main(n: felt252) -> (felt252, felt252, felt252, felt252, u32) {
    let mut f0: felt252 = 2;
    let mut f1: felt252 = 2;
    let mut f2: felt252 = 0;
    let mut f3: felt252 = 7;
    let mut u0: u32 = 100;
    let mut j: felt252 = n;
    while j != 0 {
        j -= 1;
        u0 = (u0 + u0) % 1000;
        u0 = u0 + 100000000;
        f0 = f2 - 3;
        f2 = f0 + 0;
        u0 = (u0 * 7 + 1) % 65521;
    }
    (f0, f1, f2, f3, u0)
}
