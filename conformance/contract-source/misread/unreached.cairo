//! The last write gives `x` its type, although no run gets there. So the sum is one of `u8` and always overflows.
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
            let x = 200;
            let y = x + 100;
            self.w.write(if y == 44 { 1 } else { 2 });
            { return 7; }
            self.b.write(x);
            3
        }
    }
}
