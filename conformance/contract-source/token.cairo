//! A token with maps, events, a caller and helper functions, for tools/check_contract_source.py.

use starknet::ContractAddress;

#[starknet::interface]
trait IToken<T> {
    fn balance(self: @T, who: ContractAddress) -> u256;
    fn allowed(self: @T, owner: ContractAddress, spender: ContractAddress) -> u256;
    fn noted(self: @T, who: ContractAddress, slot: u8) -> u128;
    fn send(ref self: T, to: ContractAddress, amount: u256);
    fn send_from(ref self: T, from: ContractAddress, to: ContractAddress, amount: u256);
    fn allow(ref self: T, spender: ContractAddress, amount: u256);
    fn note(ref self: T, slot: u8, text: u128);
}

#[starknet::contract]
mod token {
    use core::num::traits::Zero;
    use starknet::storage::{
        Map, StorageMapReadAccess, StorageMapWriteAccess, StoragePathEntry, StoragePointerReadAccess,
        StoragePointerWriteAccess,
    };
    use starknet::{ContractAddress, get_caller_address};

    #[storage]
    struct Storage {
        owner: ContractAddress,
        balances: Map<ContractAddress, u256>,
        allowances: Map<(ContractAddress, ContractAddress), u256>,
        notes: Map<ContractAddress, Map<u8, u128>>,
    }

    #[event]
    #[derive(Drop, starknet::Event)]
    enum Event {
        Sent: Sent,
        Allowed: Allowed,
    }

    #[derive(Drop, starknet::Event)]
    struct Sent {
        #[key]
        from: ContractAddress,
        #[key]
        to: ContractAddress,
        amount: u256,
    }

    #[derive(Drop, starknet::Event)]
    struct Allowed {
        #[key]
        owner: ContractAddress,
        spender: ContractAddress,
        amount: u256,
    }

    #[constructor]
    fn constructor(ref self: ContractState, owner: ContractAddress, supply: u256) {
        assert(!owner.is_zero(), 'no owner');
        self.owner.write(owner);
        self.balances.write(owner, supply);
        self.emit(Sent { from: Zero::zero(), to: owner, amount: supply });
    }

    #[abi(embed_v0)]
    impl Token of super::IToken<ContractState> {
        fn balance(self: @ContractState, who: ContractAddress) -> u256 {
            self.balances.read(who)
        }

        fn allowed(self: @ContractState, owner: ContractAddress, spender: ContractAddress) -> u256 {
            self.allowances.read((owner, spender))
        }

        fn noted(self: @ContractState, who: ContractAddress, slot: u8) -> u128 {
            self.notes.entry(who).entry(slot).read()
        }

        fn send(ref self: ContractState, to: ContractAddress, amount: u256) {
            let caller = get_caller_address();
            self.move(caller, to, amount);
        }

        fn send_from(ref self: ContractState, from: ContractAddress, to: ContractAddress, amount: u256) {
            let caller = get_caller_address();
            self.spend(from, caller, amount);
            self.move(from, to, amount);
        }

        fn allow(ref self: ContractState, spender: ContractAddress, amount: u256) {
            let caller = get_caller_address();
            self.set_allowance(caller, spender, amount);
        }

        fn note(ref self: ContractState, slot: u8, text: u128) {
            let caller = get_caller_address();
            self.notes.entry(caller).entry(slot).write(text);
        }
    }

    #[generate_trait]
    impl Inner of InnerTrait {
        fn move(ref self: ContractState, from: ContractAddress, to: ContractAddress, amount: u256) {
            assert(!to.is_zero(), 'to nobody');
            self.balances.write(from, self.balances.read(from) - amount);
            self.balances.write(to, self.balances.read(to) + amount);
            self.emit(Sent { from, to, amount });
        }

        fn spend(ref self: ContractState, owner: ContractAddress, spender: ContractAddress, amount: u256) {
            let left = self.allowances.read((owner, spender));
            if left.high != 0xffffffffffffffffffffffffffffffff_u128 {
                self.set_allowance(owner, spender, left - amount);
            }
        }

        fn set_allowance(ref self: ContractState, owner: ContractAddress, spender: ContractAddress, amount: u256) {
            self.allowances.write((owner, spender), amount);
            self.emit(Allowed { owner, spender, amount });
        }
    }
}
