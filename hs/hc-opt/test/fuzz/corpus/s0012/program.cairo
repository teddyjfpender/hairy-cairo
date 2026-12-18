// o2fuzz seed 12
fn main(n: felt252) -> (felt252, felt252, felt252, felt252, u32) {
    let mut f0: felt252 = 2;
    let mut f1: felt252 = 11;
    let mut f2: felt252 = 0;
    let mut f3: felt252 = 7;
    let mut u0: u32 = 100;
    let mut j: felt252 = n;
    while j != 0 {
        j -= 1;
        f3 = f1 + j;
        if f1 == 1 { break; }
        f0 = 1000003 * j + f0;
    }
    (f0, f1, f2, f3, u0)
}
