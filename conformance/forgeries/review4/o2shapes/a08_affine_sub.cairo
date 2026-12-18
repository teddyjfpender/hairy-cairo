// n: 0,1,2,3,7,40
fn main(n: felt252) -> (felt252, felt252) {
    let mut i: felt252 = 0;
    let mut x: felt252 = 5;
    let mut z: felt252 = 2;
    while i != n {
        x = x * 3 - i;
        z = 7 * z + i;
        i += 1;
    }
    (x, z)
}
