// SHA-256 of 16 blocks (256 u32 words) through the sha256_process_block syscall.
#[inline(never)]
fn digest(n: u32) -> u32 {
    let mut words: Array<u32> = array![];
    let mut i = 0;
    while i != n {
        words.append(i * 0x00f0f0f1 + 7);
        i += 1;
    }
    let [a, b, c, d, e, f, g, h] = core::sha256::compute_sha256_u32_array(words, 0, 0);
    a ^ b ^ c ^ d ^ e ^ f ^ g ^ h
}

fn main() -> u32 {
    digest(256)
}
