#[inline(never)]
fn score(a: u16, b: u16, c: u8, d: u8) -> u16 {
    if c == d { (a + b) - 1 } else { (a - b) + 1 }
}

fn main() -> (u16, u16) {
    (score(60000, 210, 7, 7), score(712, 59, 0, 255))
}
