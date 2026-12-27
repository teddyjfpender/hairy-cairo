//! A counter with two storage cells, for tools/check_contract_source.py.

#[starknet::interface]
trait ICounter<T> {
    fn add(ref self: T, amount: u128);
    fn take(ref self: T, amount: u128) -> u128;
    fn close(ref self: T, last: felt252);
    fn total(self: @T) -> u128;
    fn last(self: @T) -> felt252;
}

#[starknet::contract]
mod counter {
    use starknet::storage::{StoragePointerReadAccess, StoragePointerWriteAccess};

    #[storage]
    struct Storage {
        total: u128,
        last: felt252,
    }

    #[constructor]
    fn constructor(ref self: ContractState, first: u128) {
        self.total.write(first);
    }

    #[abi(embed_v0)]
    impl Counter of super::ICounter<ContractState> {
        fn add(ref self: ContractState, amount: u128) {
            let total = self.total.read();
            self.total.write(total + amount);
        }

        fn take(ref self: ContractState, amount: u128) -> u128 {
            let total = self.total.read();
            let rest = total - amount;
            self.total.write(rest);
            self.last.write(amount.into());
            rest
        }

        fn close(ref self: ContractState, last: felt252) {
            if self.total.read() == 0 {
                self.last.write(last);
            }
        }

        fn total(self: @ContractState) -> u128 {
            self.total.read()
        }

        fn last(self: @ContractState) -> felt252 {
            self.last.read()
        }
    }
}
