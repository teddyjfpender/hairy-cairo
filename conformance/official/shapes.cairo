// A trait with two implementations, chosen by the type.
trait Shape<T> {
    fn area(self: @T) -> u64;
    fn name() -> ByteArray;
}

#[derive(Drop)]
struct Square {
    side: u64,
}

#[derive(Drop)]
struct Rectangle {
    width: u64,
    height: u64,
}

impl SquareShape of Shape<Square> {
    fn area(self: @Square) -> u64 {
        *self.side * *self.side
    }
    fn name() -> ByteArray {
        "square"
    }
}

impl RectangleShape of Shape<Rectangle> {
    fn area(self: @Rectangle) -> u64 {
        *self.width * *self.height
    }
    fn name() -> ByteArray {
        "rectangle"
    }
}

fn describe<T, impl TShape: Shape<T>, +Drop<T>>(shape: T) -> u64 {
    let area = shape.area();
    println!("a {} of {}", TShape::name(), area);
    area
}

fn main() -> u64 {
    describe(Square { side: 3 }) + describe(Rectangle { width: 2, height: 5 })
}
