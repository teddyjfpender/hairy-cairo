use core::blake::{blake2s_compress, blake2s_finalize};

#[inline(never)]
fn blocks(seed: u32) -> u32 {
    let initial = BoxTrait::new([seed, 2, 3, 4, 5, 6, 7, 8]);
    let input = BoxTrait::new([seed; 16]);
    let middle = blake2s_compress(initial, 64, input);
    let output = blake2s_finalize(middle, 128, input);
    let [a, _, _, _, _, _, _, b] = output.unbox();
    a ^ b
}

fn main() -> u32 {
    blocks(42)
}
