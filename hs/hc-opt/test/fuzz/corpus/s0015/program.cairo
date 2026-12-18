// o2fuzz seed 15
fn main(n: felt252) -> (felt252, felt252) {
    let mut f0: felt252 = 2;
    let mut f1: felt252 = 3;
    let mut i: felt252 = 0;
    while i != n {
        f0 = f1 * f0;
        i += 1;
    }
    (f0, f1)
}
