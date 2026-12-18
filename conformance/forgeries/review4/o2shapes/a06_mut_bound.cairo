// n: 0,1,2,3,7,40
fn main(n: felt252) -> (felt252, felt252) {
    let mut i: felt252 = 0;
    let mut m = n * 2;
    let mut acc: felt252 = 0;
    while i != m {
        acc = acc + i;
        m -= 1;
        i += 1;
    }
    (acc, m)
}
