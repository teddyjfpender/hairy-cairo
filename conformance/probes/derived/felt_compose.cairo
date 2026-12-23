#[inline(never)]
fn square(z: felt252) -> felt252 { z * z }
#[inline(never)]
fn compose(x: felt252, y: felt252) -> felt252 {
    let t = x - y;
    if t == 0 { square(y) + 17 } else { square(t) * x - y }
}
fn main() -> felt252 {
    compose(5, 3) + compose(4, 4)
}
