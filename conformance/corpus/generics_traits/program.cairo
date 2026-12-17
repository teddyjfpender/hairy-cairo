// Generic functions over trait implementations, monomorphised twice.
trait Shape<T> {
    fn area(self: @T) -> u64;
}

#[derive(Drop)]
struct Rect {
    w: u64,
    h: u64,
}

#[derive(Drop)]
struct Square {
    side: u64,
}

impl RectShape of Shape<Rect> {
    fn area(self: @Rect) -> u64 {
        *self.w * *self.h
    }
}

impl SquareShape of Shape<Square> {
    fn area(self: @Square) -> u64 {
        *self.side * *self.side
    }
}

#[inline(never)]
fn total<T, impl S: Shape<T>, impl D: Drop<T>>(items: Array<T>) -> u64 {
    let mut sum = 0;
    for item in items {
        sum += S::area(@item);
    }
    sum
}

fn main() -> u64 {
    total(array![Rect { w: 3, h: 4 }, Rect { w: 5, h: 6 }]) + total(array![Square { side: 7 }])
}
