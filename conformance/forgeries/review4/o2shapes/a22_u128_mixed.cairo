// n: 0,1,2,3,7,40,300
#[inline(never)]
fn kernel(a: u128, b: u128, i: u32) -> (u128, u128) {
    let c = (a * 3 + b + i.into()) % 1000000007;
    (b, c)
}
fn main(n: u32) -> u128 {
    let mut a: u128 = 1;
    let mut b: u128 = 1;
    for i in 0..n {
        let (x, y) = kernel(a, b, i);
        a = x;
        b = y;
    }
    a * 2 + b
}
