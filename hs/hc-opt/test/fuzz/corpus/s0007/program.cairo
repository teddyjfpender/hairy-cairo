// o2fuzz seed 7
fn main(n: felt252) -> (felt252, felt252, felt252) {
    let mut f0: felt252 = 0;
    let mut f1: felt252 = 1;
    let mut f2: felt252 = 1000003;
    let mut i: felt252 = 0;
    loop {
        if i == n { break; }
        f0 = f2 - 0;
        i += 1;
    }
    (f0, f1, f2)
}
