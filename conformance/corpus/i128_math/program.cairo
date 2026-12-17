// Signed 128-bit arithmetic with mixed signs.
#[inline(never)]
fn poly(x: i128) -> i128 {
    3 * x * x - 17 * x + 5
}

fn main() -> i128 {
    poly(-1234567890123) - poly(987654321)
}
