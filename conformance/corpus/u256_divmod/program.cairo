// u256 division with remainder, repeatedly, through DivRem.
#[inline(never)]
fn digits(mut n: u256) -> u32 {
    let ten: NonZero<u256> = 10_u256.try_into().unwrap();
    let mut sum: u32 = 0;
    while n != 0 {
        let (q, r) = DivRem::div_rem(n, ten);
        sum += r.try_into().unwrap();
        n = q;
    }
    sum
}

fn main() -> u32 {
    digits(0xfedcba9876543210fedcba9876543210fedcba9876543210)
}
