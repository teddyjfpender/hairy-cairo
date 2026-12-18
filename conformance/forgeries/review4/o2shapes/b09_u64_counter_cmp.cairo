// n: 0,1,2,3,7,40
fn main(n: u64) -> (u64, u64) {
    let mut i: u64 = n;
    let mut a: u64 = 0;
    while i > 0 {
        a = a + i * i;
        i = i - 1;
    }
    (i, a)
}
