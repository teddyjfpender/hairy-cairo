//! The wrapper of the constructor of counter.cairo, written by hand. tools/check_contract_source.py changes it.

use starknet::SyscallResultTrait;
use starknet::storage_access::{storage_address_from_base, storage_base_address_const};
use starknet::syscalls::storage_write_syscall;

fn main(mut data: Span<felt252>) -> Span<felt252> {
    core::option::OptionTraitImpl::expect(core::gas::withdraw_gas(), 'Out of gas');
    let first = core::option::OptionTraitImpl::expect(
        core::serde::Serde::<u128>::deserialize(ref data), 'Failed to deserialize param #1',
    );
    assert(core::array::SpanTrait::is_empty(data), 'Input too long for arguments');
    storage_write_syscall(
        0,
        storage_address_from_base(
            storage_base_address_const::<649993509146972293838288981402274910793583003811772567354247883272793108032>(),
        ),
        first.into(),
    )
        .unwrap_syscall();
    let mut arr = core::array::ArrayTrait::new();
    core::array::ArrayTrait::span(@arr)
}
