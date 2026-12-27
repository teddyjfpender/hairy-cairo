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
    fn good_both_ways(self: @T, amount: u128) -> u128;
    fn good_nested_ways(self: @T, amount: u128) -> u128;
    fn good_two_reads(self: @T) -> u128;
    fn good_core(self: @T, amount: u256) -> u256;
    fn good_after_condition(self: @T, amount: u128) -> u128;
    fn trap_ways(ref self: T, amount: u128) -> u128;
    fn trap_early_end(ref self: T, amount: u128) -> u128;
    fn trap_packed(ref self: T, value: u128) -> u128;
    fn trap_raw_read(ref self: T) -> u128;
    fn good_member(ref self: T) -> bool;
    fn good_direct_member(self: @T, id: u32) -> u64;
    fn trap_whole(self: @T) -> u64;
    fn new_pool(ref self: T, id: u32, debt: felt252);
    fn whole_pool(self: @T, id: u32) -> (felt252, felt252, u64);
    fn good_changed(ref self: T, id: u32, now: u64) -> felt252;
    fn good_assigned(ref self: T, id: u32, amount: felt252) -> felt252;
    fn good_rest(ref self: T, id: u32);
    fn good_two_names(self: @T, id: u32, now: u64) -> felt252;
    fn trap_changed(ref self: T, id: u32);
    fn trap_moved(ref self: T, id: u32);
    fn trap_late_value(ref self: T, id: u32);
    fn wide_values(ref self: T, amount: u256) -> u256;
    fn small_values(ref self: T, amount: u128) -> u128;
    fn poke(ref self: T);
    fn trap_event(ref self: T, amount: u128) -> u128;
    fn trap_message(self: @T, amount: u128) -> u128;
    fn trap_stored_dispatcher(ref self: T) -> u128;
    fn trap_loop_key(self: @T, n: u32) -> u128;
    fn trap_loop_branch(self: @T, n: u32, step: u32) -> u128;
    fn trap_new_name(self: @T, amount: u128, more: u128) -> u128;
    fn trap_box(ref self: T, id: u32) -> bool;
    fn good_two_divisions(self: @T, one: u128, two: u128) -> u128;
    fn trap_new_operand(self: @T, amount: u128) -> u128;
    fn trap_operand_between(self: @T, amount: u128) -> u128;
    fn trap_new_state(ref self: T) -> u128;
    fn trap_closure(ref self: T, other: ContractAddress) -> u128;
    fn trap_pointer(ref self: T, id: u32) -> bool;
}

/// A price without its last digit. A value that is read can differ from the one that was written.
#[derive(Copy, Drop)]
struct Price {
    value: u128,
}

impl PricePacking of starknet::storage_access::StorePacking<Price, u128> {
    fn pack(value: Price) -> u128 {
        value.value / 10
    }

    fn unpack(value: u128) -> Price {
        Price { value: value * 10 }
    }
}

#[starknet::contract]
mod Shop {
    use starknet::storage::{
        Map, StorageMapReadAccess, StorageMapWriteAccess, StoragePathEntry,
        StoragePointerReadAccess, StoragePointerWriteAccess,
    };
    use starknet::{ContractAddress, get_block_timestamp, get_caller_address, get_contract_address};
    use core::num::traits::WideMul;
    use super::{IShopDispatcher, IShopDispatcherTrait, Price};

    #[storage]
    struct Storage {
        total: u128,
        fee: u128,
        name: ByteArray,
        balances: Map<ContractAddress, u128>,
        limits: Map<ContractAddress, Map<u8, u128>>,
        orders: Map<u32, Order>,
        flags: Map<u32, Flags>,
        state: Flags,
        pools: Map<u32, Pool>,
        opens_at: u64,
        closes_at: u64,
        price: Price,
        wide_sum: u256,
        wide_shares: Map<ContractAddress, u256>,
        small_sum: u128,
        small_shares: Map<ContractAddress, u128>,
        peer: IShopDispatcher,
        prices: Map<u32, u128>,
        boxes: Map<u32, Parcel>,
        side: Side,
        locks: Map<u32, Lock>,
    }

    /// It has a member with the name of a variable of the contract.
    #[starknet::storage_node]
    struct Side {
        total: u128,
    }

    #[event]
    #[derive(Drop, starknet::Event)]
    enum Event {
        Paid: Paid,
    }

    #[derive(Drop, starknet::Event)]
    struct Paid {
        amount: u128,
    }

    #[constructor]
    fn constructor(ref self: ContractState) {
        self.peer.write(IShopDispatcher { contract_address: get_contract_address() });
    }

    #[derive(Copy, Drop, starknet::Store)]
    struct Order {
        amount: u128,
        made_at: u64,
        kind: u8,
        open: bool,
        owner: ContractAddress,
    }

    /// One line writes a member alone, through a variable that holds the path.
    #[derive(Copy, Drop, starknet::Store)]
    struct Parcel {
        weight: u64,
        sealed: bool,
    }

    /// One line reads a member alone, so these members must keep their slots.
    #[derive(Copy, Drop, starknet::Store)]
    struct Flags {
        level: u64,
        frozen: bool,
    }

    #[derive(Copy, Drop, starknet::Store)]
    struct Pool {
        cash: felt252,
        debt: felt252,
        owner: ContractAddress,
        guard: ContractAddress,
        updated: u64,
    }

    /// As `Flags`, but the line reads through a variable that holds the path.
    #[derive(Copy, Drop, starknet::Store)]
    struct Lock {
        until: u64,
        closed: bool,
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

        fn good_both_ways(self: @ContractState, amount: u128) -> u128 {
            let part = if amount > 5 {
                self.total.read() / 2
            } else {
                self.fee.read() + self.total.read()
            };
            part + self.total.read()
        }

        fn good_nested_ways(self: @ContractState, amount: u128) -> u128 {
            let part = match amount {
                0 => self.total.read(),
                _ => if amount > 5 {
                    let half = self.total.read() / 2;
                    half + self.total.read()
                } else {
                    self.total.read() + 1
                },
            };
            part + self.total.read()
        }

        fn good_two_reads(self: @ContractState) -> u128 {
            let sum = self.total.read() + self.fee.read();
            sum + self.total.read() * self.fee.read()
        }

        fn good_core(self: @ContractState, amount: u256) -> u256 {
            let total: u256 = self.total.read().into();
            let (share, _) = core::integer::u512_safe_div_rem_by_u256(amount.wide_mul(total), 7);
            share.try_into().unwrap() + self.total.read().into()
        }

        fn good_after_condition(self: @ContractState, amount: u128) -> u128 {
            let large = amount > 5 && self.total.read() > 3;
            let first = self.total.read();
            if large {
                return first;
            }
            first + self.total.read()
        }

        fn trap_ways(ref self: ContractState, amount: u128) -> u128 {
            let part = if amount > 5 {
                self.bump();
                self.total.read()
            } else {
                self.total.read() + 1
            };
            part + self.total.read()
        }

        fn trap_early_end(ref self: ContractState, amount: u128) -> u128 {
            let part = if amount > 5 {
                self.total.read()
            } else {
                return amount;
            };
            part + self.total.read()
        }

        fn trap_packed(ref self: ContractState, value: u128) -> u128 {
            self.price.write(Price { value });
            let first = self.price.read().value;
            first + self.price.read().value
        }

        fn trap_raw_read(ref self: ContractState) -> u128 {
            let before = raw_total();
            self.total.write(9);
            before + raw_total()
        }

        // The answer is the value from before the write.
        fn good_member(ref self: ContractState) -> bool {
            let flags = self.state.read();
            self.state.write(Flags { level: 6, frozen: true });
            flags.frozen
        }

        fn good_direct_member(self: @ContractState, id: u32) -> u64 {
            self.flags.read(id).level
        }

        // The function gives the whole struct away, so it needs all members.
        fn trap_whole(self: @ContractState) -> u64 {
            let flags = self.state.read();
            if flags.frozen {
                level(flags)
            } else {
                0
            }
        }

        fn new_pool(ref self: ContractState, id: u32, debt: felt252) {
            let owner = get_caller_address();
            self.pools.write(id, Pool { cash: 100, debt, owner, guard: owner, updated: 1 });
        }

        fn whole_pool(self: @ContractState, id: u32) -> (felt252, felt252, u64) {
            parts(self.pools.read(id))
        }

        // Only two members change, and a call that ends early needs one.
        fn good_changed(ref self: ContractState, id: u32, now: u64) -> felt252 {
            let pool = self.pools.read(id);
            if pool.updated == now {
                return 0;
            }
            let interest = pool.debt * 3;
            self.pools.write(id, Pool { debt: pool.debt + interest, updated: now, ..pool });
            interest
        }

        fn good_assigned(ref self: ContractState, id: u32, amount: felt252) -> felt252 {
            let mut pool = self.pools.read(id);
            pool.cash += amount;
            pool.updated = 7;
            self.pools.write(id, pool);
            pool.cash
        }

        fn good_rest(ref self: ContractState, id: u32) {
            self.pools.write(id, Pool { updated: 5, ..self.pools.read(id) });
        }

        // Two variables have one name, each in its block.
        fn good_two_names(self: @ContractState, id: u32, now: u64) -> felt252 {
            let mut sum = 0;
            if now > 0 {
                let pool = self.pools.read(id);
                sum += pool.cash;
            }
            if now > 1 {
                let pool = self.pools.read(id + 1);
                sum += pool.debt;
            }
            sum
        }

        // The call changes a member that the write then sets back.
        fn trap_changed(ref self: ContractState, id: u32) {
            let pool = self.pools.read(id);
            self.drain(id);
            self.pools.write(id, Pool { updated: 9, ..pool });
        }

        // The write goes to another key than the read.
        fn trap_moved(ref self: ContractState, id: u32) {
            let mut at = id;
            let pool = self.pools.read(at);
            at += 1;
            self.pools.write(at, Pool { updated: 9, ..pool });
        }

        // The second value must be the one from before the first write.
        fn trap_late_value(ref self: ContractState, id: u32) {
            let pool = self.pools.read(id);
            self.pools.write(id, Pool { debt: 1, cash: self.debt_of(id), ..pool });
        }

        // The next two differ only in the types, so the gas between them is what a `u128` saves.
        fn wide_values(ref self: ContractState, amount: u256) -> u256 {
            let user = get_caller_address();
            self.wide_shares.write(user, self.wide_shares.read(user) + amount);
            self.wide_sum.write(self.wide_sum.read() + amount);
            amount
        }

        fn small_values(ref self: ContractState, amount: u128) -> u128 {
            let user = get_caller_address();
            self.small_shares.write(user, self.small_shares.read(user) + amount);
            self.small_sum.write(self.small_sum.read() + amount);
            amount
        }

        fn poke(ref self: ContractState) {
            self.bump();
        }

        fn trap_event(ref self: ContractState, amount: u128) -> u128 {
            let first = self.pay(amount);
            first + self.pay(amount)
        }

        fn trap_message(self: @ContractState, amount: u128) -> u128 {
            let first = self.pay_on_l1(amount);
            first + self.pay_on_l1(amount)
        }

        // The call goes through the state, but not to a function of this contract.
        fn trap_stored_dispatcher(ref self: ContractState) -> u128 {
            let before = self.total.read();
            self.peer.read().poke();
            before + self.total.read()
        }

        // Before the loop, the key would panic for a loop that never runs.
        fn trap_loop_key(self: @ContractState, n: u32) -> u128 {
            let mut sum = 0;
            for _ in 0..n {
                sum += self.prices.entry(n - 1).read();
            }
            sum
        }

        fn trap_loop_branch(self: @ContractState, n: u32, step: u32) -> u128 {
            let mut sum = 0;
            for _ in 0..n {
                if step != 0 {
                    sum += self.prices.entry(n / step).read();
                }
            }
            sum
        }

        // The second division is about another variable with the same name.
        fn trap_new_name(self: @ContractState, amount: u128, more: u128) -> u128 {
            let whole = amount / 1000;
            let amount = amount + more;
            let rest = amount % 1000;
            whole + rest
        }

        fn trap_box(ref self: ContractState, id: u32) -> bool {
            self.boxes.entry(id).write(Parcel { weight: 3, sealed: false });
            let item = self.boxes.entry(id);
            item.sealed.write(true);
            self.boxes.entry(id).read().sealed
        }

        // Both remainders come after both quotients, so the new variables need four names.
        fn good_two_divisions(self: @ContractState, one: u128, two: u128) -> u128 {
            let whole_one = one / 1000;
            let whole_two = two / 1000;
            let rest_one = one % 1000;
            let rest_two = two % 1000;
            whole_one * 1000000 + whole_two * 10000 + rest_one * 10 + rest_two
        }

        fn trap_new_operand(self: @ContractState, amount: u128) -> u128 {
            let amount = amount / 100;
            let tens = amount % 100;
            tens
        }

        fn trap_operand_between(self: @ContractState, amount: u128) -> u128 {
            let whole = amount / 100;
            let (amount, _) = (whole + 7, whole);
            let rest = amount % 100;
            rest
        }

        fn trap_new_state(ref self: ContractState) -> u128 {
            self.total.write(5);
            self.side.total.write(80);
            sum_of_totals(@self)
        }

        fn trap_closure(ref self: ContractState, other: ContractAddress) -> u128 {
            let shop = IShopDispatcher { contract_address: other };
            let double = |number: u128| {
                shop.poke();
                number * 2
            };
            let before = self.total.read();
            before + double(1) + self.total.read()
        }

        fn trap_pointer(ref self: ContractState, id: u32) -> bool {
            self.locks.entry(id).write(Lock { until: 3, closed: true });
            let lock = self.locks.entry(id);
            lock.closed.read()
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

        fn drain(ref self: ContractState, id: u32) {
            self.pools.entry(id).cash.write(1);
        }

        fn debt_of(self: @ContractState, id: u32) -> felt252 {
            self.pools.entry(id).debt.read()
        }

        fn outer_bump(ref self: ContractState) {
            self.bump();
        }

        // Two payments of one amount are two events, or two messages.
        fn pay(ref self: ContractState, amount: u128) -> u128 {
            self.emit(Paid { amount });
            self.fee.read() + amount
        }

        fn pay_on_l1(self: @ContractState, amount: u128) -> u128 {
            let words = array![amount.into()];
            starknet::syscalls::send_message_to_l1_syscall(1, words.span()).unwrap();
            self.fee.read() + amount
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

    fn parts(pool: Pool) -> (felt252, felt252, u64) {
        assert(pool.owner == pool.guard, 'another owner');
        (pool.cash, pool.debt, pool.updated)
    }

    fn level(flags: Flags) -> u64 {
        flags.level
    }

    /// `trap_closure` has a variable with this name.
    fn double(number: u128) -> u128 {
        number * 2
    }

    fn sum_of_totals(state: @ContractState) -> u128 {
        let before = state.total.read();
        let state = state.side;
        double(before) + state.total.read()
    }

    fn raw_total() -> u128 {
        let address = selector!("total").try_into().unwrap();
        starknet::syscalls::storage_read_syscall(0, address).unwrap().try_into().unwrap()
    }

    fn raw_write(name: felt252, value: felt252) {
        let address = name.try_into().unwrap();
        starknet::syscalls::storage_write_syscall(0, address, value).unwrap();
    }
}
