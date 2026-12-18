// Events and L2 -> L1 messages.
use starknet::SyscallResultTrait;
use starknet::syscalls::{emit_event_syscall, send_message_to_l1_syscall};

#[inline(never)]
fn emit(n: felt252) {
    let keys = array![selector!("Transfer"), n];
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
