// DivRem on u32, u64 and u128 with NonZero divisors.
#[inline(never)]
fn mix(a: u32, b: u64, c: u128) -> u128 {
    let (q1, r1) = DivRem::div_rem(a, 7_u32.try_into().unwrap());
    let (q2, r2) = DivRem::div_rem(b, 1000003_u64.try_into().unwrap());
    let (q3, r3) = DivRem::div_rem(c, 0xfffffffffffffffb_u128.try_into().unwrap());
    q1.into() + r1.into() + q2.into() + r2.into() + q3 + r3
}

fn main() -> u128 {
    mix(4000000000, 0xfedcba9876543210, 0xfedcba9876543210fedcba9876543210)
}
