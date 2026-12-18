use core::pedersen::pedersen;
use core::testing::{get_available_gas, get_unspent_gas};

#[inline(never)]
fn measure(x: felt252) -> (u128, u128, felt252) {
    let available = get_available_gas();
    let unspent = get_unspent_gas();
    let digest = pedersen(pedersen(x, 2), 11);
    (available, unspent, digest)
}

fn main() -> (u128, u128, felt252) {
    measure(7)
}
