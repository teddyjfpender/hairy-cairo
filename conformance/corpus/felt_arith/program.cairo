// felt252 arithmetic: add, sub, mul and field division by a non-zero element.
// `#[inline(never)]` keeps the arithmetic out of reach of constant folding.
#[inline(never)]
fn mix(a: felt252, b: felt252) -> felt252 {
    let c = a * b + a - b;
    let d = felt252_div(c, 7_felt252.try_into().unwrap());
    d * 7 - c + d
}

fn main() -> felt252 {
    mix(1234567, 89)
}
