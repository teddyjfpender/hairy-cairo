// o2fuzz seed 20
fn main(n: felt252) -> (felt252, felt252, u32) {
    let mut f0: felt252 = 7;
    let mut f1: felt252 = 18446744073709551629;
    let mut u0: u32 = 1;
    let mut i: felt252 = 0;
    while i != n {
        f0 = f0 - 7;
        i += 1;
    }
    (f0, f1, u0)
}
