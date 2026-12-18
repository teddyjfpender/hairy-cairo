#[inline(never)]
fn mix(a: bool, b: bool) -> (felt252, felt252, felt252) {
    ((a & b).into(), (a | b).into(), (a ^ b).into())
}

fn main() -> ((felt252, felt252, felt252), (felt252, felt252, felt252)) {
    (mix(false, true), mix(true, true))
}
