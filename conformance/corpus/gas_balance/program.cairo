use core::testing::{get_available_gas, get_unspent_gas};

fn main() -> (u128, u128) {
    (get_available_gas(), get_unspent_gas())
}
