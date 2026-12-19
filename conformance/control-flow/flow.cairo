#[inline(never)]
fn choose(x: felt252, y: felt252) -> felt252 {
    let picked = if x == 0 { y + 1 } else { y * 2 };
    picked + 7
}

fn main(x: felt252, y: felt252) -> felt252 {
    let a = choose(x, y);
    let b = choose(y, a);
    a + b
}
