// Execution info getters (v1, v2, v3) and the block hash syscall.
use starknet::SyscallResultTrait;
use starknet::syscalls::{
    get_block_hash_syscall, get_execution_info_syscall, get_execution_info_v2_syscall,
    get_execution_info_v3_syscall,
};

#[inline(never)]
fn info_v1() -> felt252 {
    let info = get_execution_info_syscall().unwrap_syscall().unbox();
    let block = info.block_info.unbox();
    let tx = info.tx_info.unbox();
    block.block_number.into() + tx.version + info.entry_point_selector
}

#[inline(never)]
fn info_v2() -> felt252 {
    let info = get_execution_info_v2_syscall().unwrap_syscall().unbox();
    let tx = info.tx_info.unbox();
    tx.nonce + tx.chain_id + info.caller_address.into()
}

#[inline(never)]
fn info_v3() -> felt252 {
    let info = starknet::get_execution_info();
    let _ = get_execution_info_v3_syscall();
    info.block_info.unbox().block_timestamp.into() + info.contract_address.into()
}

#[inline(never)]
fn block_hash(n: u64) -> felt252 {
    match get_block_hash_syscall(n) {
        Result::Ok(h) => h,
        Result::Err(reason) => *reason.at(0),
    }
}

fn main() -> felt252 {
    info_v1() + info_v2() + info_v3() + block_hash(3)
}
