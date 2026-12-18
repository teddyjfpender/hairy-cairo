// o2fuzz seed 22
fn main(n: felt252) -> (felt252, felt252) {
    let mut f0: felt252 = 18446744073709551629;
    let mut f1: felt252 = 13;
    let mut i: felt252 = 0;
    while i != n {
        f1 = f0 + f0;
        if i == 17 { break; }
        i += 1;
    }
    (f0, f1)
}
