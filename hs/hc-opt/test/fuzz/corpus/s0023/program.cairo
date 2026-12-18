// o2fuzz seed 23
fn h0(a: felt252, b: felt252) -> felt252 {
    let mut acc = a;
    let mut k: felt252 = 0;
    while k != 1 {
        acc = acc * 2 + b + k;
        k += 1;
    }
    acc
}
fn main(n: felt252) -> (felt252, felt252, felt252) {
    let mut f0: felt252 = 18446744073709551629;
    let mut f1: felt252 = 5;
    let mut f2: felt252 = 11;
    let mut i: felt252 = 0;
    while i != n {
        f0 = h0(f2, i);
        f2 = h0(f2, f2);
        f2 = f1 + 7;
        f1 = f2 - 2;
        i += 1;
    }
    (f0, f1, f2)
}
