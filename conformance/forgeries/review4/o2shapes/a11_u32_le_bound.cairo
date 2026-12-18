// n: 0,1,2,3,7,40,300
fn main(n: u32) -> u32 {
    let mut x: u32 = 1;
    let mut k: u32 = 0;
    while k <= n {
        x = (x * 3 + k) % 4294967291;
        k += 1;
    }
    x
}
