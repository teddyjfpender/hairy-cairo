// acc <- 3*acc + i for i in [0, n); return acc (felt252). n is a runtime input (1000 on the
// scoreboard). Same kernel as bench/cairo0/modern/felt_loop.cairo with the trip count opaque.
fn main(n: felt252) -> felt252 {
    let mut acc: felt252 = 0;
    let mut i: felt252 = 0;
    while i != n {
        acc = acc * 3 + i;
        i += 1;
    }
    acc
}
