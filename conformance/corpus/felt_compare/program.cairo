// felt252 comparisons through u256, zero checks and a branchy search.
#[inline(never)]
fn count_below(values: Span<felt252>, bound: felt252) -> u32 {
    let bound: u256 = bound.into();
    let mut n = 0;
    for v in values {
        let x: u256 = (*v).into();
        if *v != 0 && x < bound {
            n += 1;
        }
    }
    n
}

fn main() -> u32 {
    count_below(array![0, 5, -1, 17, 1000000, 3].span(), 1000)
}
