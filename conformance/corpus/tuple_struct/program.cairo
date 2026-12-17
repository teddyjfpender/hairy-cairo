// Structs, tuples, destructuring and derived traits over i64.
#[derive(Copy, Drop, PartialEq)]
struct Point {
    x: i64,
    y: i64,
}

#[inline(never)]
fn manhattan(a: Point, b: Point) -> (i64, bool) {
    let dx = if a.x > b.x { a.x - b.x } else { b.x - a.x };
    let dy = if a.y > b.y { a.y - b.y } else { b.y - a.y };
    (dx + dy, a == b)
}

fn main() -> i64 {
    let (d, same) = manhattan(Point { x: -3, y: 7 }, Point { x: 10, y: -2 });
    if same { 0 } else { d }
}
