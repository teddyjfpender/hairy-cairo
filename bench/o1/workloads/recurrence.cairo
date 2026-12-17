// x <- (65537 * x + 23) mod 12289, n times from 17 (n = 256 gives 3017, as the compiler
// challenge's residue_chain test). n is a runtime input; the seed 17 stays literal (the bound
// x < 12289 at the loop header follows from it and from the `% 12289`, ADR 0009 section 3 allows
// facts provable from the program text).
fn main(n: u32) -> u32 {
    let mut x: u32 = 17;
    for _ in 0..n {
        x = (x * 65537 + 23) % 12289;
    }
    x
}
