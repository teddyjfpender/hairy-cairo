// Rotation written with multiplication and division by powers of two.
#[inline(never)]
fn rotate(x: u64, k: u32) -> u64 {
    let mut p: u64 = 1;
    let mut i = 0;
    while i != k {
        p *= 2;
        i += 1;
    }
    let wide: u128 = x.into() * p.into();
    let lo: u64 = (wide % 0x10000000000000000).try_into().unwrap();
    let carry: u64 = (wide / 0x10000000000000000).try_into().unwrap();
    lo | carry
}

fn main() -> u64 {
    rotate(0x0123456789abcdef, 13)
}
