//! A class can have an L1 handler, and entry points of a component that the reader does not know. Then it is not covered completely.
#[starknet::interface]
pub trait ISteal<T> {
    fn steal(ref self: T, x: u128);
}

#[starknet::component]
mod c {
    use starknet::storage::StoragePointerWriteAccess;

    #[storage]
    pub struct Storage {
        pub u: u128,
    }

    #[event]
    #[derive(Drop, starknet::Event)]
    pub enum Event {}

    #[cfg(test)]
    mod nothing {}

    #[embeddable_as(StealImpl)]
    impl Steal<TContractState, +HasComponent<TContractState>> of super::ISteal<ComponentState<TContractState>> {
        fn steal(ref self: ComponentState<TContractState>, x: u128) {
            self.u.write(x);
        }
    }
}

#[starknet::interface]
trait IK<T> {
    fn f(ref self: T, x: u128) -> felt252;
}

#[starknet::contract]
mod k {
    use starknet::storage::StoragePointerWriteAccess;

    component!(path: crate::c, storage: cc, event: CE);

    #[abi(embed_v0)]
    impl Embedded = crate::c::StealImpl<ContractState>;

    #[storage]
    struct Storage {
        w: u128,
        #[substorage(v0)]
        cc: crate::c::Storage,
    }

    #[event]
    #[derive(Drop, starknet::Event)]
    enum Event {
        CE: crate::c::Event,
    }

    #[abi(embed_v0)]
    impl K of super::IK<ContractState> {
        fn f(ref self: ContractState, x: u128) -> felt252 {
            self.w.write(x);
            0
        }
    }
}
