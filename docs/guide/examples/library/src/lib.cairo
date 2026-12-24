/// The sum of the squares of 1 to `count`.
fn main(count: felt252) -> felt252 {
    let mut total = 0;
    let mut i = 0;
    while i != count {
        i += 1;
        total += i * i;
    }
    total
}
