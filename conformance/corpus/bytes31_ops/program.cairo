// bytes31 construction from a felt252 and byte access.
#[inline(never)]
fn checksum(b: bytes31) -> u32 {
    let mut total: u32 = 0;
    let mut i: usize = 0;
    while i != 31 {
        let byte: u8 = b.at(i);
        total += byte.into();
        i += 1;
    }
    total
}

fn main() -> u32 {
    let b: bytes31 = 0x0102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f_felt252
        .try_into()
        .unwrap();
    checksum(b)
}
