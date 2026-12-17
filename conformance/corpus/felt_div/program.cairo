// felt252 field division: multiplicative inverses accumulated in a loop.
#[inline(never)]
fn quotients(n: felt252) -> felt252 {
    let mut acc: felt252 = 1;
    let mut i: felt252 = 1;
    while i != n {
        let d: NonZero<felt252> = i.try_into().unwrap();
        acc = acc + core::felt252_div(acc * 7, d);
        i += 1;
    }
    acc
}

fn main() -> felt252 {
    quotients(12)
}
