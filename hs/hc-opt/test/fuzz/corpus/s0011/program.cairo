// o2fuzz seed 11
fn main(n: felt252) -> (felt252, felt252, felt252, felt252, u32, u32) {
    let mut f0: felt252 = 1000003;
    let mut f1: felt252 = 18446744073709551629;
    let mut f2: felt252 = 3;
    let mut f3: felt252 = 2;
    let mut u0: u32 = 100;
    let mut u1: u32 = 1;
    let mut i: felt252 = 0;
    loop {
        if i == n { break; }
        f1 = f0 + f0;
        i += 1;
    }
    (f0, f1, f2, f3, u0, u1)
}
