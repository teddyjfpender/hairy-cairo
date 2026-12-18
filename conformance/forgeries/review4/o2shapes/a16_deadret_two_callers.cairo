// n: 0,1,2,3,7,40
fn lp(n: u32, seed: felt252) -> (felt252, felt252) {
    let mut a = seed;
    let mut b: felt252 = 1;
    for _ in 0..n {
        let t = a + b;
        a = b;
        b = t;
    }
    (a, b)
}
fn main(n: u32) -> (felt252, felt252) {
    let (x, _) = lp(n, 0);
    let (_, y) = lp(n, 5);
    (x, y)
}
