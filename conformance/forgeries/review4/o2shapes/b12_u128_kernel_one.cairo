// n: 0,1,2,3,7,40
#[inline(never)]
fn kernel(a: u128, i: u32) -> u128 {
    (a * 3 + i.into()) % 1000000007
}
fn main(n: u32) -> u128 {
    let mut a: u128 = 1;
    for i in 0..n {
        a = kernel(a, i);
    }
    a
}
