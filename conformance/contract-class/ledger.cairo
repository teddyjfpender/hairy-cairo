//! A small contract with storage, events and execution information, and without hashing.

#[starknet::interface]
trait ILedger<T> {
    fn total(self: @T) -> felt252;
    fn add(ref self: T, amount: felt252) -> felt252;
    fn who(self: @T) -> felt252;
}

#[starknet::contract]
mod ledger {
    use starknet::get_caller_address;
    use starknet::storage::{StoragePointerReadAccess, StoragePointerWriteAccess};

    #[storage]
    struct Storage {
        total: felt252,
    }

    #[event]
    #[derive(Drop, starknet::Event)]
    enum Event {
        Added: Added,
    }

    #[derive(Drop, starknet::Event)]
    struct Added {
        #[key]
        by: felt252,
        amount: felt252,
    }

    #[constructor]
    fn constructor(ref self: ContractState, first: felt252) {
        self.total.write(first);
    }

    #[abi(embed_v0)]
    impl Ledger of super::ILedger<ContractState> {
        fn total(self: @ContractState) -> felt252 {
            self.total.read()
        }

        fn add(ref self: ContractState, amount: felt252) -> felt252 {
            let sum = self.total.read() + amount;
            self.total.write(sum);
            self.emit(Added { by: get_caller_address().into(), amount });
            sum
        }

        fn who(self: @ContractState) -> felt252 {
            get_caller_address().into()
        }
    }
}
