// n: 0,1,2,3,7,40,200
#[inline(never)]
fn kernel(x: u128, y: u128) -> u128 {
    let s = x + y;
    if s > 1000000 {
        s - 999999
    } else {
        s * 2
    }
}
fn main(n: u32) -> u128 {
    let mut x: u128 = 3;
    let mut y: u128 = 5;
    for _ in 0..n {
        let z = kernel(x, y);
        y = x;
        x = z;
    }
    x + y
}
