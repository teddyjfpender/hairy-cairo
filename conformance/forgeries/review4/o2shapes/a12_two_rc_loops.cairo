// n: 0,1,2,3,7,40
fn main(n: u32) -> (u32, u32) {
    let mut a: u32 = 1;
    let mut b: u32 = 2;
    for _ in 0..n {
        a = (a * 7 + b) % 1000003;
    }
    for _ in 0..n {
        b = (b * 5 + a) % 65521;
    }
    (a, b)
}
