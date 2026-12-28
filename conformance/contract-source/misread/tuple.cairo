//! A variable inside a tuple is read when the tuple is used. So this writes 5 and not 1.
#[starknet::interface]
trait IK<T> {
    fn f(ref self: T, x: u128) -> felt252;
}

#[starknet::contract]
mod k {
    use starknet::storage::{StoragePointerReadAccess, StoragePointerWriteAccess};

    #[storage]
    struct Storage {
        v: u128,
        w: u128,
    }

    #[abi(embed_v0)]
    impl K of super::IK<ContractState> {
        fn f(ref self: ContractState, x: u128) -> felt252 {
            let mut a: u128 = 1;
            let (p, _q) = (a, { a = 5; self.v.read() });
            self.w.write(p);
            0
        }
    }
}
