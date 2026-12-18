// o2fuzz seed 0
fn main(n: felt252) -> (felt252, felt252, felt252, felt252, u32, u32) {
    let mut f0: felt252 = 5;
    let mut f1: felt252 = 1000003;
    let mut f2: felt252 = 13;
    let mut f3: felt252 = 11;
    let mut u0: u32 = 5;
    let mut u1: u32 = 100;
    let mut i: felt252 = 0;
    while i != n {
        f1 = f1 + f2;
        f0 = f2 - 1000003;
        if u1 > 50 { break; }
        i += 1;
    }
    (f0, f1, f2, f3, u0, u1)
}
