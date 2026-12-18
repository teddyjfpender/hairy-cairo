// o2fuzz seed 110
fn main(n: felt252) -> (felt252, felt252, felt252, felt252) {
    let mut f0: felt252 = 13;
    let mut f1: felt252 = 5;
    let mut f2: felt252 = 1000003;
    let mut f3: felt252 = 1;
    let mut i: felt252 = 0;
    loop {
        if i == n { break; }
        f2 = f0 * 2 + i;
        f3 = 5 * i + f1;
        if i == 5 { break; }
        f3 = f1 + i;
        f2 = f1 + f1;
        i += 1;
    }
    (f0, f1, f2, f3)
}
