// n: 0,1,2,3,7,40
fn find(n: felt252, target: felt252) -> (felt252, felt252) {
    let mut i: felt252 = 0;
    let mut x: felt252 = 3;
    while i != n {
        x = x * 5 + i;
        if x == target {
            return (i, 1);
        }
        i += 1;
    }
    (x, 0)
}
fn main(n: felt252) -> (felt252, felt252, felt252, felt252) {
    let (a, b) = find(n, 85);
    let (c, d) = find(n, 7);
    (a, b, c, d)
}
