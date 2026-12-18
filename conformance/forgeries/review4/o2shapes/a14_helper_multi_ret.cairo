// n: 0,1,2,3,7,40
#[inline(never)]
fn step(a: u32, b: u32) -> (u32, u32) {
    ((a * 3 + b) % 1009, (b + a) % 997)
}
fn main(n: u32) -> (u32, u32) {
    let mut a: u32 = 1;
    let mut b: u32 = 2;
    for _ in 0..n {
        let (x, y) = step(a, b);
        a = y;
        b = x;
    }
    (a, b)
}
