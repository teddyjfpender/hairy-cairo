// o2fuzz seed 1
fn h0(a: felt252, b: felt252) -> felt252 {
    a * 3 + b + 3
}
fn main(n: felt252) -> (felt252, felt252) {
    let mut f0: felt252 = 1;
    let mut f1: felt252 = 13;
    let mut j: felt252 = n;
    while j != 0 {
        j -= 1;
        f1 = f0 * 2 + j;
        f1 = h0(f0, j);
        f0 = h0(f1, j);
        if f0 == 2 { break; }
    }
    (f0, f1)
}
