// bench/cairo0/modern/div12289.cairo with its constants as run-time inputs (REQ-EFF-3):
// (q, r) = divmod(x, 12289) for x = mul * i + add, i in [0, n); return (sum of q, sum of r).
// The divisor stays a constant: it is the algorithm, not an input.
#[inline(never)]
fn reduce(x: u32) -> (u32, u32) {
    DivRem::div_rem(x, 12289)
}

fn main(n: u32, mul: u32, add: u32) -> (u32, u32) {
    let mut sq: u32 = 0;
    let mut sr: u32 = 0;
    for i in 0..n {
        let (q, r) = reduce(mul * i + add);
        sq += q;
        sr += r;
    }
    (sq, sr)
}
