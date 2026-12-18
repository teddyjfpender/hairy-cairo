#[inline(never)]
fn sum(start: i16, end: i16) -> felt252 {
    let mut total: felt252 = 0;
    for i in start..end {
        total += i.into();
    }
    total
}

fn main() -> (felt252, felt252) {
    (sum(-13, 8), sum(127, -32768))
}
