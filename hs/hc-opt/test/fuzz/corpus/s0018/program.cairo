// o2fuzz seed 18
fn main(n: felt252) -> (felt252, felt252) {
    let mut f0: felt252 = 7;
    let mut f1: felt252 = 3;
    let mut i: felt252 = 0;
    loop {
        if i == n { break; }
        if f1 == 2 { break; }
        f1 = f0 - 1;
        i += 1;
    }
    (f0, f1)
}
