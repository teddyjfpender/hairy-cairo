#[allow(extern_outside_corelib)]
extern fn unsafe_panic() -> core::never nopanic;

#[inline(never)]
fn expect_nonzero(x: felt252) -> felt252 {
    if x == 0 { unsafe_panic() } else { x }
}

fn main() -> felt252 {
    expect_nonzero(13)
}
