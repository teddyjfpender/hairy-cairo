//! Test data of `hc advise`. `tools/gen_advice_fixture.py` runs the tests of this package.
//! A function with the name `good_...` has one place to improve. In a function with the name
//! `trap_...` the same change would be wrong, so no edit may appear for it.

use starknet::ContractAddress;

#[starknet::interface]
pub trait IShop<T> {
    fn good_read(ref self: T, amount: u128) -> u128;
    fn good_written(ref self: T, amount: u128) -> u128;
    fn good_address(ref self: T, user: ContractAddress, amount: u128);
    fn good_nested_address(ref self: T, user: ContractAddress, amount: u128);
    fn good_info(self: @T, user: ContractAddress) -> bool;
    fn good_infos(self: @T) -> (ContractAddress, u64);
    fn good_call(self: @T, amount: u128) -> u128;
    fn good_loop(self: @T, count: u32) -> u128;
    fn good_order(ref self: T, id: u32, amount: u128) -> u128;
    fn good_branch(self: @T, amount: u256) -> u256;
    fn good_division(self: @T, amount: u128) -> u128;
    fn good_product(self: @T, amount: u128, days: u32, rate: u64) -> u256;
    fn good_clone(self: @T, words: Array<felt252>) -> u32;
    fn trap_outside(ref self: T, other: ContractAddress) -> u128;
    fn trap_other_key(ref self: T, one: ContractAddress, two: ContractAddress) -> u128;
    fn trap_hidden_write(ref self: T) -> u128;
    fn trap_macro(ref self: T) -> u128;
    fn trap_branch_read(ref self: T, amount: u128) -> u128;
    fn trap_new_key(ref self: T, users: Span<ContractAddress>) -> u128;
    fn trap_shadow(self: @T, user: ContractAddress, other: ContractAddress) -> u128;
    fn trap_loop_write(ref self: T, count: u32) -> u128;
    fn trap_loop_call(ref self: T, other: ContractAddress, count: u32) -> u128;
    fn trap_call(ref self: T, amount: u128) -> u128;
    fn trap_store(ref self: T) -> u128;
    fn trap_text(ref self: T) -> u32;
    fn trap_member(ref self: T, id: u32) -> bool;
    fn trap_clone(self: @T, words: Array<felt252>) -> u32;
    fn trap_branch(self: @T, amount: u256) -> u256;
    fn trap_product(self: @T, amount: u256, days: u32) -> u256;
    fn trap_neighbours(self: @T) -> u64;
    fn trap_two_functions(self: @T, user: ContractAddress) -> u128;
    fn poke(ref self: T);
}

#[starknet::contract]
mod Shop {
    use starknet::storage::{
        Map, StorageMapReadAccess, StorageMapWriteAccess, StoragePathEntry,
        StoragePointerReadAccess, StoragePointerWriteAccess,
    };
    use starknet::{ContractAddress, get_block_timestamp, get_caller_address, get_contract_address};
    use super::{IShopDispatcher, IShopDispatcherTrait};

    #[storage]
    struct Storage {
        total: u128,
        fee: u128,
        name: ByteArray,
        balances: Map<ContractAddress, u128>,
        limits: Map<ContractAddress, Map<u8, u128>>,
        orders: Map<u32, Order>,
        flags: Map<u32, Flags>,
        opens_at: u64,
        closes_at: u64,
    }

    #[derive(Copy, Drop, starknet::Store)]
    struct Order {
        amount: u128,
        made_at: u64,
        kind: u8,
        open: bool,
        owner: ContractAddress,
    }

    /// One line reads a member alone, so these members must keep their slots.
    #[derive(Copy, Drop, starknet::Store)]
    struct Flags {
        level: u64,
        frozen: bool,
    }

    #[abi(embed_v0)]
    impl ShopImpl of super::IShop<ContractState> {
        fn good_read(ref self: ContractState, amount: u128) -> u128 {
            assert(self.total.read() + amount < 1000000, 'too much');
            let left = 1000000 - self.total.read();
            left - amount
        }

        fn good_written(ref self: ContractState, amount: u128) -> u128 {
            self.total.write(amount * 2);
            self.total.read()
        }

        fn good_address(ref self: ContractState, user: ContractAddress, amount: u128) {
            self.balances.write(user, self.balances.read(user) + amount);
        }

        fn good_nested_address(ref self: ContractState, user: ContractAddress, amount: u128) {
            let old = self.limits.entry(user).entry(3).read();
            self.limits.entry(user).entry(3).write(old + amount);
        }

        fn good_info(self: @ContractState, user: ContractAddress) -> bool {
            assert(get_caller_address() != user, 'not you');
            get_caller_address() == get_contract_address()
        }

        fn good_infos(self: @ContractState) -> (ContractAddress, u64) {
            let caller = get_caller_address();
            (caller, get_block_timestamp())
        }

        fn good_call(self: @ContractState, amount: u128) -> u128 {
            let first = amount * self.rate();
            first + self.rate()
        }

        fn good_loop(self: @ContractState, count: u32) -> u128 {
            let mut sum = 0;
            for i in 0..count {
                sum += self.fee.read() * i.into();
            }
            sum
        }

        fn good_order(ref self: ContractState, id: u32, amount: u128) -> u128 {
            let owner = get_caller_address();
            let order = Order { amount, made_at: 77, kind: 5, open: true, owner };
            self.orders.entry(id).write(order);
            let other = self.orders.entry(id + 1).read();
            assert(!other.open && other.kind == 0, 'not empty');
            other.amount + other.made_at.into()
        }

        fn good_branch(self: @ContractState, amount: u256) -> u256 {
            if amount == 0 {
                0
            } else {
                amount * amount / 77 + amount * 7 / 1000
            }
        }

        fn good_division(self: @ContractState, amount: u128) -> u128 {
            let whole = amount / 1000;
            let rest = amount % 1000;
            whole + rest
        }

        fn good_product(self: @ContractState, amount: u128, days: u32, rate: u64) -> u256 {
            let interest: u256 = amount.into() * days.into() / 365;
            let points: u256 = days.into() * rate.into();
            interest + points
        }

        fn good_clone(self: @ContractState, words: Array<felt252>) -> u32 {
            count(words.clone())
        }

        fn trap_outside(ref self: ContractState, other: ContractAddress) -> u128 {
            let before = self.total.read();
            IShopDispatcher { contract_address: other }.poke();
            before + self.total.read()
        }

        fn trap_other_key(
            ref self: ContractState, one: ContractAddress, two: ContractAddress,
        ) -> u128 {
            let before = self.balances.read(one);
            self.balances.write(two, before + 1);
            before + self.balances.read(one)
        }

        fn trap_hidden_write(ref self: ContractState) -> u128 {
            let before = self.total.read();
            self.outer_bump();
            before + self.total.read()
        }

        fn trap_macro(ref self: ContractState) -> u128 {
            let before = self.total.read();
            assert!(self.bump() == 0, "not zero");
            before + self.total.read()
        }

        fn trap_branch_read(ref self: ContractState, amount: u128) -> u128 {
            let mut sum = 0;
            if amount > 5 {
                sum = self.total.read();
            }
            sum + self.total.read()
        }

        fn trap_new_key(ref self: ContractState, mut users: Span<ContractAddress>) -> u128 {
            let mut user = *users.pop_front().unwrap();
            let before = self.balances.read(user);
            user = *users.pop_front().unwrap();
            before + self.balances.read(user)
        }

        fn trap_shadow(
            self: @ContractState, user: ContractAddress, other: ContractAddress,
        ) -> u128 {
            let before = self.balances.read(user);
            let user = other;
            before + self.balances.read(user)
        }

        fn trap_loop_write(ref self: ContractState, count: u32) -> u128 {
            let mut sum = 0;
            for _ in 0..count {
                sum += self.fee.read();
                self.fee.write(sum);
            }
            sum
        }

        fn trap_loop_call(ref self: ContractState, other: ContractAddress, count: u32) -> u128 {
            let mut sum = 0;
            for _ in 0..count {
                sum += self.total.read();
                IShopDispatcher { contract_address: other }.poke();
            }
            sum
        }

        fn trap_call(ref self: ContractState, amount: u128) -> u128 {
            let first = amount * self.rate();
            self.fee.write(9);
            first + self.rate()
        }

        fn trap_store(ref self: ContractState) -> u128 {
            let before = self.total.read();
            raw_write(selector!("total"), 41);
            before + self.total.read()
        }

        fn trap_text(ref self: ContractState) -> u32 {
            let one = self.name.read();
            let two = self.name.read();
            one.len() + two.len()
        }

        fn trap_member(ref self: ContractState, id: u32) -> bool {
            self.flags.entry(id).write(Flags { level: 3, frozen: true });
            self.flags.entry(id).frozen.read()
        }

        fn trap_clone(self: @ContractState, words: Array<felt252>) -> u32 {
            count(words.clone()) + words.len()
        }

        fn trap_branch(self: @ContractState, amount: u256) -> u256 {
            if amount == 0 {
                amount * 5 / 78 + amount * 7 / 1001
            } else {
                amount * amount / 77 + amount * 7 / 1000
            }
        }

        fn trap_product(self: @ContractState, amount: u256, days: u32) -> u256 {
            let interest: u256 = amount.into() * days.into() / 365;
            interest
        }

        fn trap_neighbours(self: @ContractState) -> u64 {
            self.closes_at.read() - self.opens_at.read()
        }

        fn trap_two_functions(self: @ContractState, user: ContractAddress) -> u128 {
            self.balances.read(user) + self.half(user)
        }

        fn poke(ref self: ContractState) {
            self.bump();
        }
    }

    #[generate_trait]
    impl Internal of InternalTrait {
        fn rate(self: @ContractState) -> u128 {
            self.fee.read() + 1
        }

        fn bump(ref self: ContractState) -> u128 {
            self.total.write(self.total.read() + 1);
            0
        }

        fn half(self: @ContractState, account: ContractAddress) -> u128 {
            let entry = self.balances.entry(account);
            entry.read() / 2
        }

        fn outer_bump(ref self: ContractState) {
            self.bump();
        }
    }

    fn count(words: Array<felt252>) -> u32 {
        let mut count = 0;
        for word in words {
            if word != 0 {
                count += 1;
            }
        }
        count
    }

    fn raw_write(name: felt252, value: felt252) {
        let address = name.try_into().unwrap();
        starknet::syscalls::storage_write_syscall(0, address, value).unwrap();
    }
}
