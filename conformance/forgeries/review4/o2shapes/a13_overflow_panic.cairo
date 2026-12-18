// n: 0,1,2,30,43,44,45,100
fn main(n: u32) -> u32 {
    let mut a: u32 = 7;
    for _ in 0..n {
        a = a + 100000000;
    }
    a
}
