fn main(n: felt252) -> (felt252, felt252) {
    let mut x: felt252 = 1;
    let mut y: felt252 = 0;
    let mut i: felt252 = 0;
    while i != n {
        x = x * 3 + i;
        y = y + x;
        i += 1;
    }
    (x, y)
}
