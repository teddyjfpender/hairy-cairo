// n: 0,1,2,3,7,40
#[inline(never)]
fn sumsq(n: u32) -> u32 {
    let mut s: u32 = 0;
    for i in 0..n {
        s = s + i * i;
    }
    s
}
fn main(n: u32) -> u32 {
    sumsq(n) + sumsq(n / 2)
}
