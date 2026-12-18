// n: 0,1,2,3,7,40
fn main(n: felt252) -> (felt252, felt252) {
    let mut j = n;
    let mut acc: felt252 = 0;
    while j != 0 {
        acc = acc * 3 + j;
        j -= 1;
        acc = acc + j;
    }
    (acc, j)
}
