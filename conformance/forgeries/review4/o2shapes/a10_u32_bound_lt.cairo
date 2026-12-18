// n: 0,1,2,3,7,40,300
fn main(n: u32) -> (u32, u32) {
    let mut x: u32 = 17;
    let mut c: u32 = 0;
    let mut k: u32 = 0;
    while k < n {
        x = (x * 65537 + 23) % 12289;
        if x < 6000 {
            c = c + 1;
        }
        k += 1;
    }
    (x, c)
}
