// o2fuzz seed 3
fn main(n: felt252) -> (felt252, felt252) {
    let mut f0: felt252 = 18446744073709551629;
    let mut f1: felt252 = 13;
    let mut j: felt252 = n;
    while j != 0 {
        j -= 1;
        f0 = f1 + 1000003;
        f1 = f1 * 3 + f0;
        f0 = 5 * j + f1;
        f1 = f0 * f1;
        if f1 == 11 { break; }
    }
    (f0, f1)
}
