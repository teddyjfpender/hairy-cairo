// Events and L2 -> L1 messages.
use starknet::SyscallResultTrait;
use starknet::syscalls::{emit_event_syscall, send_message_to_l1_syscall};

// Precomputed with upstream starknet_keccak because the oracle runs without the selector! plugin.
const TRANSFER_SELECTOR: felt252 = 0x99cd8bde557814842a3121e8ddfd433a539b8c9f14bf31ebf108d12e6196e9;

#[inline(never)]
fn emit(n: felt252) {
    let keys = array![TRANSFER_SELECTOR, n];
    let data = array![n * 2, n * 3, n * 4];
    emit_event_syscall(keys.span(), data.span()).unwrap_syscall();
}

#[inline(never)]
fn message(to: felt252, n: felt252) {
    send_message_to_l1_syscall(to, array![n, n + 1].span()).unwrap_syscall();
}

fn main() -> felt252 {
    emit(5);
    emit(6);
    message(0x1234, 7);
    11
}
