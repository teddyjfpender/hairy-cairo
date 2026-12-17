// bench/cairo0/modern/recurrence.cairo with its constants as run-time inputs (REQ-EFF-3):
// x <- (65537 * x + 23) mod 12289, n times from x0. The recurrence's coefficients stay constants.
fn main(x0: u32, n: u32) -> u32 {
    let mut x: u32 = x0;
    for _ in 0..n {
        x = (x * 65537 + 23) % 12289;
    }
    x
}
