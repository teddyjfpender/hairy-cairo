// o2fuzz seed 2
fn main(n: felt252) -> (felt252,) {
    let mut f0: felt252 = 7;
    let mut i: felt252 = 0;
    while i != n {
        f0 = 18446744073709551629 * i + f0;
        f0 = f0 + i;
        i += 1;
    }
    (f0,)
}
