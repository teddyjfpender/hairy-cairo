// Structs, signed integers, Option and early return with `?`.
#[derive(Drop, Copy)]
struct Point {
    x: i64,
    y: i64,
}

#[inline(never)]
fn manhattan(p: Point) -> Option<u64> {
    let dx: u64 = if p.x < 0 {
        (-p.x).try_into()?
    } else {
        p.x.try_into()?
    };
    let dy: u64 = if p.y < 0 {
        (-p.y).try_into()?
    } else {
        p.y.try_into()?
    };
    Option::Some(dx + dy)
}

fn main() -> u64 {
    manhattan(Point { x: -17, y: 25 }).unwrap_or(0) + manhattan(Point { x: 3, y: -4 }).unwrap_or(0)
}
