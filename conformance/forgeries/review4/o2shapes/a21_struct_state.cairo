// n: 0,1,2,3,7,40
#[derive(Drop, Copy)]
struct P { x: felt252, y: felt252 }
fn main(n: u32) -> (felt252, felt252) {
    let mut p = P { x: 1, y: 2 };
    for _ in 0..n {
        p = P { x: p.y * 3, y: p.x + p.y };
    }
    (p.x, p.y)
}
