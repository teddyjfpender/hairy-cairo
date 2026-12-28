//! The number has the type of the other branch, so the difference is one of `u8` and can overflow.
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
            let fee = if self.a.read() { self.b.read() } else { 3 };
            let left = fee - 5;
            self.w.write(1);
            if left == 0 { 1 } else { 2 }
        }
    }
}
