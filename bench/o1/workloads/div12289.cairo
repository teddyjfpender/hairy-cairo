// Bounded division: (q, r) = divmod(x, 12289) for x = 16777213 * i + 12345, i in [0, n);
// return (sum of q, sum of r). n is a runtime input (256 on the scoreboard), so the u32 checks
// on x are required in every arm.
#[inline(never)]
fn reduce(x: u32) -> (u32, u32) {
    DivRem::div_rem(x, 12289)
}

fn main(n: u32) -> (u32, u32) {
    let mut sq: u32 = 0;
    let mut sr: u32 = 0;
    for i in 0..n {
        let (q, r) = reduce(16777213 * i + 12345);
        sq += q;
        sr += r;
    }
    (sq, sr)
}
