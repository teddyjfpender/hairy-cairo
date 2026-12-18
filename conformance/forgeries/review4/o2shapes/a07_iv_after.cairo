// n: 0,1,2,3,7,40
fn main(n: felt252) -> (felt252, felt252, felt252) {
    let mut i: felt252 = 0;
    let mut x: felt252 = 5;
    let mut y: felt252 = 1;
    while i != n {
        x = x * 3 + i;
        y = y + x;
        y = y * x;
        i += 1;
    }
    (i, x, y)
}
