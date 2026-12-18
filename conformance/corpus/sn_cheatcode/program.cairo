// Starknet testing cheatcodes (the oracle runner serves them), observed through the getters.
use starknet::testing::{set_block_number, set_block_timestamp, set_caller_address};

#[inline(never)]
fn setup(n: u64) {
    set_block_number(n);
    set_block_timestamp(n * 10);
    set_caller_address(0x42.try_into().unwrap());
}

fn main() -> felt252 {
    setup(9);
    let info = starknet::get_execution_info();
    let block = info.block_info.unbox();
    block.block_number.into() + block.block_timestamp.into() + info.caller_address.into()
}
