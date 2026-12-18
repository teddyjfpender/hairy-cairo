// o2fuzz seed 19
fn h0(a: felt252, b: felt252) -> felt252 {
    a * b + 3
}
fn main(n: felt252) -> (felt252,) {
    let mut f0: felt252 = 11;
    let mut i: felt252 = 0;
    while i != n {
        if f0 == 18446744073709551629 { break; }
        f0 = h0(f0, f0);
        f0 = 11 * i + f0;
        i += 1;
    }
    (f0,)
}
