// o2fuzz seed 6
fn main(n: felt252) -> (felt252, u32, u32) {
    let mut f0: felt252 = 0;
    let mut u0: u32 = 0;
    let mut u1: u32 = 1;
    let mut j: felt252 = n;
    while j != 0 {
        j -= 1;
        f0 = 5 * j + f0;
        if u1 > 60000 { break; }
        f0 = f0 * 3 + f0;
        f0 = f0 - 18446744073709551629;
        f0 = f0 * 3 + f0;
    }
    (f0, u0, u1)
}
