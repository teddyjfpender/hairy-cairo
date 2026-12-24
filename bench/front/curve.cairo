trait Curve<T> { fn at(self: @T, x: u128, unused: u128) -> u128; }
#[derive(Copy, Drop)]
struct Line { a: u128, b: u128 }
impl LineCurve of Curve<Line> {
    #[inline(never)]
    fn at(self: @Line, x: u128, unused: u128) -> u128 { *self.a * x + *self.b }
}
fn step(line: Line, x: u128, limit: u128) -> u128 {
    if line.at(x, limit) % 1000 < limit % 1000 {
        (line.at(x, limit) % 1000) * 3 + x / 7
    } else {
        (limit % 1000) * 3 + x / 7
    }
}
fn sum(line: Line, n: u32, limit: u128) -> u128 {
    let mut total = 0;
    let mut i: u32 = 0;
    while i != n {
        let x: u128 = i.into();
        total += step(line, x, limit) + (x * x) % 97;
        if (x * x) % 97 > 48 { total += limit % 1000; }
        i += 1;
    }
    total
}
fn main(n: u32, a: u128, b: u128) -> u128 { sum(Line { a, b }, n, 123456) }
