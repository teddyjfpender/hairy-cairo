// SHA-512 over a short byte array (the sha512 block syscall, served by the oracle runner).
#[inline(never)]
fn digest(n: u8) -> u64 {
    let mut ba: ByteArray = "hairy-cairo";
    ba.append_byte(n);
    let out = core::sha512::compute_sha512_byte_array(@ba);
    let [a, b, _, _, _, _, _, h] = out;
    a ^ b ^ h
}

fn main() -> u64 {
    digest(1) ^ digest(2)
}
