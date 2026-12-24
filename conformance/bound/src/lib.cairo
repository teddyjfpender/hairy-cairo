//! Test data of `hc bound`. `tools/gen_bound_fixture.py` builds and runs this package.
//! In a function with the name `fixed_...` the limit follows from the program. A function with the
//! name `open_...` depends on its input, so the report must name a parameter for it.

use starknet::{ClassHash, ContractAddress};

#[starknet::interface]
pub trait ILimits<T> {
    fn fixed_read(self: @T) -> u128;
    fn fixed_branch(ref self: T, amount: u128) -> u128;
    fn fixed_range(self: @T, value: felt252) -> felt252;
    fn fixed_while(ref self: T, amount: u128);
    fn fixed_down(self: @T, value: u64) -> u64;
    fn fixed_break(self: @T, wanted: u32) -> u32;
    fn fixed_nested(self: @T, value: u128) -> u128;
    fn fixed_span(ref self: T, value: u128);
    fn fixed_event(ref self: T, amount: u256);
    fn fixed_events(ref self: T, amount: u128);
    fn fixed_choice(ref self: T, amount: u128, high: bool);
    fn fixed_keccak(self: @T, word: u64) -> u256;
    fn fixed_sha(self: @T, word: u32) -> u32;
    fn fixed_curve(self: @T, scalar: u256) -> bool;
    fn fixed_power(self: @T, base: u128) -> u128;
    fn fixed_pair(self: @T, key: felt252) -> u128;
    fn fixed_message(ref self: T, value: felt252);
    fn fixed_signed(self: @T, value: i32) -> i32;
    fn fixed_casts(ref self: T);
    fn open_count(ref self: T, count: u32);
    fn open_nested(self: @T, rows: u32) -> u32;
    fn open_words(self: @T, words: Span<felt252>) -> felt252;
    fn open_event(ref self: T, words: Span<felt252>);
    fn open_keccak(self: @T, words: Span<u64>) -> u256;
    fn open_power(self: @T, base: u128, exponent: u32) -> u128;
    fn open_text(ref self: T, text: ByteArray) -> u32;
    fn open_call(ref self: T, to: ContractAddress, amount: u256);
    fn open_calls(ref self: T, to: ContractAddress, count: u32);
    fn open_library(ref self: T, class: ClassHash, value: felt252) -> felt252;
    fn open_deploy(ref self: T, class: ClassHash, salt: felt252) -> ContractAddress;
}

/// The composed gas ledger does not accept a loop that carries a dictionary, so `hc bound` proves
/// nothing about this contract.
#[starknet::interface]
pub trait ICounts<T> {
    fn fixed_dict(self: @T, key: felt252) -> u128;
    fn open_dict(self: @T, keys: Span<felt252>) -> u128;
}

const ROUNDS: u32 = 7;

#[starknet::contract]
mod Limits {
    use core::dict::Felt252Dict;
    #[feature("bounded-int-utils")]
    use core::internal::bounded_int::{downcast, upcast};
    use core::sha256::compute_sha256_u32_array;
    use starknet::secp256_trait::{Secp256PointTrait, Secp256Trait};
    use starknet::secp256k1::Secp256k1Point;
    use starknet::storage::{
        Map, StorageMapReadAccess, StorageMapWriteAccess, StoragePointerReadAccess,
        StoragePointerWriteAccess,
    };
    use starknet::syscalls::{deploy_syscall, keccak_syscall, send_message_to_l1_syscall};
    use starknet::{ClassHash, ContractAddress, SyscallResultTrait};
    use super::{ILimitsDispatcher, ILimitsDispatcherTrait, ILimitsLibraryDispatcher, ROUNDS};

    #[storage]
    struct Storage {
        total: u128,
        limit: u256,
        slots: Map<u32, u128>,
        text: ByteArray,
    }

    #[event]
    #[derive(Drop, starknet::Event)]
    enum Event {
        Small: Small,
        Large: Large,
        List: List,
    }

    #[derive(Drop, starknet::Event)]
    struct Small {
        #[key]
        amount: u128,
    }

    #[derive(Drop, starknet::Event)]
    struct Large {
        #[key]
        first: u256,
        #[key]
        second: u256,
        third: u256,
        fourth: (u8, u16, felt252),
    }

    #[derive(Drop, starknet::Event)]
    struct List {
        words: Span<felt252>,
    }

    #[constructor]
    fn constructor(ref self: ContractState, start: u128) {
        self.total.write(start);
    }

    fn power(base: u128, exponent: u32) -> u128 {
        if exponent == 0 {
            return 1;
        }
        (base % 1000) * (power(base, exponent - 1) % 1000)
    }

    #[abi(embed_v0)]
    impl LimitsImpl of super::ILimits<ContractState> {
        fn fixed_read(self: @ContractState) -> u128 {
            self.total.read()
        }

        fn fixed_branch(ref self: ContractState, amount: u128) -> u128 {
            if amount < 100 {
                amount
            } else if amount < 1000 {
                self.total.write(amount);
                amount * 3
            } else {
                assert!(amount < 100000, "the amount {} is too large", amount);
                self.limit.write(self.limit.read() + amount.into());
                1
            }
        }

        fn fixed_range(self: @ContractState, value: felt252) -> felt252 {
            let mut out = value;
            for _ in 0..ROUNDS {
                out = core::pedersen::pedersen(out, value);
            }
            out
        }

        fn fixed_while(ref self: ContractState, amount: u128) {
            let mut i = 0;
            while i != 12_u32 {
                self.slots.write(i, amount);
                i += 1;
            }
        }

        fn fixed_down(self: @ContractState, value: u64) -> u64 {
            let mut left: u8 = 30;
            let mut out = value;
            while left > 3 {
                out = out / 2 + 1;
                left -= 2;
            }
            out
        }

        fn fixed_break(self: @ContractState, wanted: u32) -> u32 {
            let mut i = 0;
            loop {
                if i >= 20_u32 || self.slots.read(i) == wanted.into() {
                    break i;
                }
                i += 1;
            }
        }

        fn fixed_nested(self: @ContractState, value: u128) -> u128 {
            let mut out = value;
            for i in 0..5_u8 {
                for j in 0..i {
                    if out > 1000 {
                        out = out / (j.into() + 2);
                    }
                }
                out += 1;
            }
            out
        }

        fn fixed_span(ref self: ContractState, value: u128) {
            for slot in array![3_u32, 5, 8, 13].span() {
                self.slots.write(*slot, value);
            }
            let fixed = [21_u32, 34];
            for slot in fixed.span() {
                self.slots.write(*slot, value);
            }
        }

        fn fixed_event(ref self: ContractState, amount: u256) {
            self.emit(Large { first: amount, second: amount, third: amount, fourth: (1, 2, 3) });
        }

        fn fixed_events(ref self: ContractState, amount: u128) {
            for i in 0..4_u8 {
                self.emit(Small { amount: amount / (i.into() + 1) });
            }
        }

        fn fixed_choice(ref self: ContractState, amount: u128, high: bool) {
            if high {
                let amount = amount.into();
                self.emit(Large { first: amount, second: 1, third: 2, fourth: (1, 2, 3) });
            } else {
                self.emit(Small { amount });
            }
        }

        fn fixed_keccak(self: @ContractState, word: u64) -> u256 {
            let mut words = array![];
            for _ in 0..34_u32 {
                words.append(word);
            }
            keccak_syscall(words.span()).unwrap_syscall()
        }

        fn fixed_sha(self: @ContractState, word: u32) -> u32 {
            let [first, _, _, _, _, _, _, _] = compute_sha256_u32_array(array![word, 1, 2], 0, 0);
            first
        }

        fn fixed_curve(self: @ContractState, scalar: u256) -> bool {
            let point = Secp256Trait::<Secp256k1Point>::get_generator_point();
            point.mul(scalar).is_ok()
        }

        fn fixed_power(self: @ContractState, base: u128) -> u128 {
            power(base, 9)
        }

        fn fixed_pair(self: @ContractState, key: felt252) -> u128 {
            let mut dict: Felt252Dict<u128> = Default::default();
            dict.insert(key, 5);
            dict.insert(key + 1, 7);
            dict.get(key)
        }

        fn fixed_message(ref self: ContractState, value: felt252) {
            send_message_to_l1_syscall(1, array![value, value, 3].span()).unwrap_syscall();
        }

        fn fixed_signed(self: @ContractState, value: i32) -> i32 {
            let mut i: i32 = -3;
            let mut out: i32 = 0;
            while i != 4 {
                if value > i {
                    out += i;
                }
                i += 1;
            }
            out
        }

        /// A negative number is a large felt: the first cast must fail, and the second must not.
        fn fixed_casts(ref self: ContractState) {
            let mut i: i8 = 1;
            while i != 4 {
                let felt: felt252 = upcast(1 - i);
                let small: Option<u32> = felt.try_into();
                if small.is_none() {
                    self.slots.write(1, 7);
                }
                let back: Option<i8> = downcast(felt);
                if back.is_some() {
                    self.slots.write(2, 9);
                }
                i += 1;
            }
        }

        fn open_count(ref self: ContractState, count: u32) {
            for i in 0..count {
                self.slots.write(i, i.into() + 1);
            }
        }

        fn open_nested(self: @ContractState, rows: u32) -> u32 {
            let mut out = 0;
            for i in 0..rows {
                for j in 0..3_u32 {
                    out = (out + i * j) % 1000;
                }
            }
            out
        }

        fn open_words(self: @ContractState, words: Span<felt252>) -> felt252 {
            core::poseidon::poseidon_hash_span(words)
        }

        fn open_event(ref self: ContractState, words: Span<felt252>) {
            self.emit(List { words });
        }

        fn open_keccak(self: @ContractState, words: Span<u64>) -> u256 {
            match keccak_syscall(words) {
                Ok(hash) => hash,
                Err(_) => 0,
            }
        }

        fn open_power(self: @ContractState, base: u128, exponent: u32) -> u128 {
            power(base, exponent)
        }

        fn open_text(ref self: ContractState, text: ByteArray) -> u32 {
            self.text.write(text);
            self.text.read().len()
        }

        fn open_call(ref self: ContractState, to: ContractAddress, amount: u256) {
            ILimitsDispatcher { contract_address: to }.fixed_event(amount);
        }

        fn open_calls(ref self: ContractState, to: ContractAddress, count: u32) {
            for i in 0..count {
                ILimitsDispatcher { contract_address: to }.fixed_events(i.into());
            }
        }

        fn open_library(ref self: ContractState, class: ClassHash, value: felt252) -> felt252 {
            ILimitsLibraryDispatcher { class_hash: class }.fixed_range(value)
        }

        fn open_deploy(
            ref self: ContractState, class: ClassHash, salt: felt252,
        ) -> ContractAddress {
            let (address, _) = deploy_syscall(class, salt, array![5].span(), false)
                .unwrap_syscall();
            address
        }
    }
}

#[starknet::contract]
mod Counts {
    use core::dict::Felt252Dict;

    #[storage]
    struct Storage {}

    #[abi(embed_v0)]
    impl CountsImpl of super::ICounts<ContractState> {
        fn fixed_dict(self: @ContractState, key: felt252) -> u128 {
            let mut dict: Felt252Dict<u128> = Default::default();
            for i in 0..6_u8 {
                dict.insert(key * i.into(), i.into());
            }
            dict.get(key)
        }

        fn open_dict(self: @ContractState, keys: Span<felt252>) -> u128 {
            let mut dict: Felt252Dict<u128> = Default::default();
            for key in keys {
                dict.insert(*key, dict.get(*key) + 1);
            }
            dict.get(1)
        }
    }
}
