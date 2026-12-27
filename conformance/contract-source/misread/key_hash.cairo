//! The key of the map has a hash of its own: the module of an interface can have an impl of `Hash` for its dispatcher.
#[starknet::interface]
trait IO<T> {
    fn g(self: @T) -> u128;
}

impl Hashed<S, +core::hash::HashStateTrait<S>, +Drop<S>> of core::hash::Hash<IODispatcher, S> {
    fn update_state(state: S, value: IODispatcher) -> S {
        core::hash::HashStateTrait::update(state, 7)
    }
}

#[starknet::interface]
trait IK<T> {
    fn f(ref self: T, x: u128) -> felt252;
}

#[starknet::contract]
mod k {
    use starknet::storage::{Map, StorageMapWriteAccess};
    use super::IODispatcher;

    #[storage]
    struct Storage {
        m: Map<IODispatcher, u128>,
    }

    #[abi(embed_v0)]
    impl K of super::IK<ContractState> {
        fn f(ref self: ContractState, x: u128) -> felt252 {
            let d = IODispatcher { contract_address: starknet::get_caller_address() };
            self.m.write(d, x);
            0
        }
    }
}
