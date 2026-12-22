//! Balances by address: storage maps, hashes, bit operations, and gas with builtin prices. `digest` and
//! `mask` read the last result of a builtin, because the testing VM cuts a segment after the last cell read.

#[starknet::interface]
trait IBalances<T> {
    fn balance_of(self: @T, account: starknet::ContractAddress) -> u256;
    fn transfer(ref self: T, recipient: starknet::ContractAddress, amount: u256) -> bool;
    fn digest(self: @T, a: felt252, b: felt252) -> (felt252, felt252, felt252, felt252);
    fn mask(self: @T, a: u128, b: u128) -> (felt252, felt252, felt252);
}

#[starknet::contract]
mod balances {
    use core::pedersen::pedersen;
    use core::poseidon::hades_permutation;
    use starknet::storage::{Map, StoragePathEntry, StoragePointerReadAccess, StoragePointerWriteAccess};
    use starknet::{ContractAddress, get_caller_address};

    #[storage]
    struct Storage {
        balances: Map<ContractAddress, u256>,
    }

    #[event]
    #[derive(Drop, starknet::Event)]
    enum Event {
        Moved: Moved,
        Never: Never,
    }

    // As in a component without events. No value of the event type has this variant.
    #[derive(Drop, starknet::Event)]
    enum Never {}

    #[derive(Drop, starknet::Event)]
    struct Moved {
        #[key]
        from: ContractAddress,
        #[key]
        to: ContractAddress,
        amount: u256,
    }

    #[constructor]
    fn constructor(ref self: ContractState, supply: u256, owner: ContractAddress) {
        self.balances.entry(owner).write(supply);
    }

    #[abi(embed_v0)]
    impl Balances of super::IBalances<ContractState> {
        fn balance_of(self: @ContractState, account: ContractAddress) -> u256 {
            self.balances.entry(account).read()
        }

        fn transfer(ref self: ContractState, recipient: ContractAddress, amount: u256) -> bool {
            let from = get_caller_address();
            let old = self.balances.entry(from).read();
            assert(old >= amount, 'balance too small');
            self.balances.entry(from).write(old - amount);
            self.balances.entry(recipient).write(self.balances.entry(recipient).read() + amount);
            self.emit(Moved { from, to: recipient, amount });
            true
        }

        fn digest(self: @ContractState, a: felt252, b: felt252) -> (felt252, felt252, felt252, felt252) {
            let (x, y, z) = hades_permutation(a, b, 2);
            (pedersen(a, b), x, y, z)
        }

        fn mask(self: @ContractState, a: u128, b: u128) -> (felt252, felt252, felt252) {
            ((a & b).into(), (a ^ b).into(), (a | b).into())
        }
    }
}
