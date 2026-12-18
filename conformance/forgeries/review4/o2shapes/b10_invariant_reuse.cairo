// n: 0,1,2,3,7,40
fn main(n: felt252) -> (felt252, felt252) {
    let k = n * 3 + 1;
    let mut i: felt252 = 0;
    let mut x: felt252 = 0;
    let mut y: felt252 = 0;
    while i != n {
        x = x + k;
        y = y * k + x;
        i += 1;
    }
    (x + k, y)
}
