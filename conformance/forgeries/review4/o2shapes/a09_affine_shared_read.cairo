// n: 0,1,2,3,7,40
fn main(n: felt252) -> (felt252, felt252) {
    let mut i: felt252 = 0;
    let mut x: felt252 = 5;
    let mut s: felt252 = 0;
    while i != n {
        let old = x;
        x = x * 2 + i;
        s = s + old * 10 + x;
        i += 1;
    }
    (x, s)
}
