// A user enum with payloads, matched behind a call boundary.
#[derive(Drop, Copy)]
enum Shape {
    Square: u32,
    Rect: (u32, u32),
    Empty,
}

#[inline(never)]
fn area(s: Shape) -> u32 {
    match s {
        Shape::Square(side) => side * side,
        Shape::Rect((w, h)) => w * h,
        Shape::Empty => 0,
    }
}

fn main() -> u32 {
    area(Shape::Square(7)) + area(Shape::Rect((3, 5))) + area(Shape::Empty)
}
