// Starknet storage syscalls on derived addresses (served by the oracle runner's Starknet state).
use starknet::storage_access::{
    storage_address_from_base, storage_address_from_base_and_offset, storage_base_address_const,
    storage_base_address_from_felt252,
};
use starknet::syscalls::{storage_read_syscall, storage_write_syscall};
use starknet::{StorageAddress, SyscallResultTrait};

#[inline(never)]
fn bump(key: felt252, offset: u8, delta: felt252) -> felt252 {
    let base = storage_base_address_from_felt252(key);
    let addr = storage_address_from_base_and_offset(base, offset);
    let v = storage_read_syscall(0, addr).unwrap_syscall();
    storage_write_syscall(0, addr, v + delta).unwrap_syscall();
    storage_read_syscall(0, addr).unwrap_syscall()
}

#[inline(never)]
fn fixed_slot(v: felt252) -> felt252 {
    let addr = storage_address_from_base(storage_base_address_const::<0x5eed>());
    storage_write_syscall(0, addr, v).unwrap_syscall();
    storage_read_syscall(0, addr).unwrap_syscall()
}

#[inline(never)]
fn checked_slot(raw: felt252) -> felt252 {
    let addr: Option<StorageAddress> = raw.try_into();
    match addr {
        Option::Some(a) => {
            storage_write_syscall(0, a, raw * 3).unwrap_syscall();
            storage_read_syscall(0, a).unwrap_syscall()
        },
        Option::None => 0,
    }
}

fn main() -> felt252 {
    let a = bump(0x1234, 1, 5);
    let b = bump(0x1234, 1, 7);
    // A key above the storage base bound: reduced into range.
    let c = bump(-1, 0, 11);
    let d = fixed_slot(a + b);
    let e = checked_slot(0x777);
    let f = checked_slot(-2);
    a + b + c + d + e + f
}
