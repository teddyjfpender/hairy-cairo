//! The number has the type of the other branch, so the sum is one of `u8` and can overflow.
#[starknet::interface]
trait IK<T> {
    fn f(ref self: T) -> felt252;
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
        fn f(ref self: ContractState) -> felt252 {
            let x = if self.a.read() { self.b.read() } else { 200 };
            let y = x + 100;
            if y == 44 { 1 } else { 2 }
        }
    }
}
