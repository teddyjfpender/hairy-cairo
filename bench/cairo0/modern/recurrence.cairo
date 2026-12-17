// x <- (65537 * x + 23) mod 12289, 256 times from 17 (expected 3017, as the compiler
// challenge's residue_chain test).
fn main() -> u32 {
    let mut x: u32 = 17;
    for _ in 0..256_u32 {
        x = (x * 65537 + 23) % 12289;
    }
    x
}
