// u256 bitwise and, or and xor (bitwise builtin on both limbs).
#[inline(never)]
fn mix(a: u256, b: u256, rounds: u32) -> u256 {
    let mut x = a;
    let mut i = 0;
    while i != rounds {
        x = (x ^ b) | (x & 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00);
        i += 1;
    }
    x
}

fn main() -> u256 {
    mix(0x123456789abcdef0123456789abcdef0123456789abcdef, 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 9)
}
