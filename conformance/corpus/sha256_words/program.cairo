// SHA-256 over a u32 word array (sha256_process_block syscall).
#[inline(never)]
fn digest(n: u32) -> [u32; 8] {
    let mut words: Array<u32> = array![];
    let mut i = 0;
    while i != n {
        words.append(i * 0x01010101);
        i += 1;
    }
    core::sha256::compute_sha256_u32_array(words, 0, 0)
}

fn main() -> u32 {
    let [a, b, _, _, _, _, _, h] = digest(20);
    a ^ b ^ h
}
