// Conversions between integer types and felt252: into, try_into and failed narrowing.
#[inline(never)]
fn narrow(x: u128) -> (Option<u8>, Option<u32>, Option<u64>, felt252) {
    (x.try_into(), x.try_into(), x.try_into(), x.into())
}

fn main() -> felt252 {
    let (a, b, c, d) = narrow(0xfedcba98);
    let a: felt252 = a.unwrap_or(1).into();
    let b: felt252 = b.unwrap_or(2).into();
    let c: felt252 = c.unwrap_or(3).into();
    a + b + c + d
}
