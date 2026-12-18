// n: 0,1,2,3,7,40
fn main(n: felt252) -> (felt252, felt252, felt252) {
    let mut i: felt252 = 0;
    let mut a: felt252 = 1;
    let mut b: felt252 = 2;
    let mut c: felt252 = 3;
    while i != n {
        let t = a;
        a = b;
        b = c;
        c = t + i;
        i += 1;
    }
    (a, b, c)
}
