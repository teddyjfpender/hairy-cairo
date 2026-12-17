// Signed 8-bit arithmetic: subtraction, negation, comparison and division.
#[inline(never)]
fn mix(a: i8, b: i8) -> i8 {
    let c = a - b;
    if c < 0 { -c / 2 } else { c * 2 }
}

fn main() -> i8 {
    mix(-40, 23) + mix(15, -9)
}
