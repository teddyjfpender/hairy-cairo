// cairo-compiler-challenge workloads/hash.cairo: a BLAKE2s chain (`blake2s_finalize` of the
// previous digest), `rounds` a run-time input; the digest is returned as eight words.
use core::blake::blake2s_finalize;

pub fn hash_chain(mut words: [u32; 8], rounds: u32) -> [u32; 8] {
    let iv = BoxTrait::new([
        0x6b08e647, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
    ]);
    for _ in 0..rounds {
        let [a, b, c, d, e, f, g, h] = words;
        let block = BoxTrait::new([a, b, c, d, e, f, g, h, 0, 0, 0, 0, 0, 0, 0, 0]);
        words = blake2s_finalize(iv, 32, block).unbox();
    }
    words
}

fn main(rounds: u32) -> (u32, u32, u32, u32, u32, u32, u32, u32) {
    let [a, b, c, d, e, f, g, h] = hash_chain([0; 8], rounds);
    (a, b, c, d, e, f, g, h)
}
