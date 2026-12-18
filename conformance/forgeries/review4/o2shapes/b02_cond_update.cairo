// n: 0,1,2,3,7,40
fn main(n: felt252) -> (felt252, felt252, felt252) {
    let mut i: felt252 = 0;
    let mut a: felt252 = 1;
    let mut b: felt252 = 0;
    while i != n {
        if a == 4 {
            b = b + a * 7;
            a = 1;
        } else {
            a = a * 2;
            b = b + i;
        }
        i += 1;
    }
    (i, a, b)
}
