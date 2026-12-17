// acc <- 3*acc + i for i in [0, 1000); return acc (felt252).
fn main() -> felt252 {
    let mut acc: felt252 = 0;
    let mut i: felt252 = 0;
    while i != 1000 {
        acc = acc * 3 + i;
        i += 1;
    }
    acc
}
