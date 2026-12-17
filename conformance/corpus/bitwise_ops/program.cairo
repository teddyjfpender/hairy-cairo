// The Bitwise builtin through u128 and, or, xor.
#[inline(never)]
fn mix(a: u128, b: u128) -> u128 {
    (a & b) ^ (a | b) ^ 0x12345
}

fn main() -> u128 {
    mix(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 0x0ff00ff00ff00ff00ff00ff00ff00ff0)
}
