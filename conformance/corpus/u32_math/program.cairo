// u32 checked arithmetic, division and remainder.
#[inline(never)]
fn mix(a: u32, b: u32) -> u32 {
    let s = a - b;
    let q = s / 1000;
    let r = s % 1000;
    q + r * 3
}

fn main() -> u32 {
    mix(4_000_000_000, 123_456)
}
