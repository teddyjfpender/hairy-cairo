//! A branch gives a type to a number in front of it, so the sum is one of `u8` and always overflows.
#[starknet::interface]
trait IK<T> {
    fn f(ref self: T, x: u8) -> felt252;
}

#[starknet::contract]
mod k {
    use starknet::storage::{StoragePointerReadAccess, StoragePointerWriteAccess};

    #[storage]
    struct Storage {
        a: bool,
        b: u8,
        w: felt252,
    }

    #[abi(embed_v0)]
    impl K of super::IK<ContractState> {
        fn f(ref self: ContractState, x: u8) -> felt252 {
            let y = if x == 1 { 200 } else { 100 };
            let _z = if self.a.read() { y } else { self.b.read() };
            let w = y + 200;
            if w == 44 { 1 } else { 2 }
        }
    }
}
