//! Test data of `hc gas`. `tools/gen_gas_fixture.py` runs the tests of this package.

const ROUNDS: u32 = 5;

#[starknet::interface]
pub trait ITill<T> {
    fn pay(ref self: T, amount: u128);
    fn fee(self: @T, amount: u128) -> u128;
    fn hash(self: @T, words: Span<u64>) -> u256;
    fn relay(ref self: T, to: starknet::ContractAddress, amount: u128);
    fn repeat(self: @T, value: felt252) -> felt252;
    fn count(self: @T, keys: Span<felt252>) -> u32;
}

#[starknet::contract]
mod Till {
    use core::dict::Felt252Dict;
    use starknet::ContractAddress;
    use starknet::storage::{StoragePointerReadAccess, StoragePointerWriteAccess};
    use super::{ITillDispatcher, ITillDispatcherTrait};

    #[storage]
    struct Storage {
        total: u128,
    }

    #[event]
    #[derive(Drop, starknet::Event)]
    enum Event {
        Paid: Paid,
    }

    #[derive(Drop, starknet::Event)]
    struct Paid {
        #[key]
        amount: u128,
    }

    #[abi(embed_v0)]
    impl TillImpl of super::ITill<ContractState> {
        fn pay(ref self: ContractState, amount: u128) {
            // The name of a variable is no edit.
            let total = self.total.read() + amount;
            self.total.write(total);
            assert(self.total.read() >= amount, 'wrong total');
            self.emit(Paid { amount });
        }

        fn fee(self: @ContractState, amount: u128) -> u128 {
            if amount < 100 {
                1
            } else {
                let whole = amount * 3 / 1000;
                whole * 7 / 9 + whole / 11 + 1
            }
        }

        fn hash(self: @ContractState, words: Span<u64>) -> u256 {
            starknet::syscalls::keccak_syscall(words).unwrap()
        }

        fn relay(ref self: ContractState, to: ContractAddress, amount: u128) {
            ITillDispatcher { contract_address: to }.pay(amount);
        }

        fn repeat(self: @ContractState, value: felt252) -> felt252 {
            let mut out = value;
            for _ in 0..super::ROUNDS {
                out = core::pedersen::pedersen(out, value);
            }
            out
        }

        fn count(self: @ContractState, keys: Span<felt252>) -> u32 {
            let mut seen: Felt252Dict<u32> = Default::default();
            let mut most = 0;
            for key in keys {
                let times = seen.get(*key) + 1;
                seen.insert(*key, times);
                most = core::cmp::max(most, times);
            }
            most
        }
    }
}
