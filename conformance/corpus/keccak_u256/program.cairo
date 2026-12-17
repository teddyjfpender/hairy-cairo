// Keccak-256 over u256 words (keccak syscall, served by the oracle's Starknet context).
#[inline(never)]
fn digest(n: u256) -> u256 {
    core::keccak::keccak_u256s_be_inputs(array![n, n + 1, n * 2].span())
}

fn main() -> u256 {
    digest(0x1234567890abcdef)
}
