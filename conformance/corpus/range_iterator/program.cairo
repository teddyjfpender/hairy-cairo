#[inline(never)]
fn squares(start: u32, end: u32) -> felt252 {
    let mut sum = 0;
    for i in start..end {
        let x: felt252 = i.into();
        sum += x * x;
    }
    sum
}

fn main() -> (felt252, felt252, felt252) {
    (squares(2, 13), squares(10, 10), squares(20, 4))
}
