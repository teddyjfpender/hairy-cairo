// n: 0,1,2,3,7,40
#[inline(never)]
fn kernel(a: u128, b: u128) -> (u128, u128) {
    (b, (a * 3 + b) % 1000000007)
}
fn main(n: u32) -> u128 {
    let mut a: u128 = 1;
    let mut b: u128 = 1;
    for _ in 0..n {
        let (x, y) = kernel(a, b);
        a = x;
        b = y;
    }
    a * 2 + b
}
