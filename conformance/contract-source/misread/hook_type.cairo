//! The hooks are for `Tag`. Cairo finds their impl in the module of `Tag`, and the one of the contract is for another type.
mod t {
    pub struct Tag {}

    pub impl Real of crate::c::HT<crate::k::ContractState, Tag> {
        fn am(ref self: crate::c::ComponentState<crate::k::ContractState>, x: u128) -> u128 { x }
    }
}

#[starknet::component]
mod c {
    use starknet::storage::StoragePointerWriteAccess;

    #[storage]
    pub struct Storage {
        pub w: u128,
    }

    #[event]
    #[derive(Drop, starknet::Event)]
    pub enum Event {}

    pub trait HT<S, T> {
        fn am(ref self: ComponentState<S>, x: u128) -> u128;
    }

    #[generate_trait]
    pub impl InnerImpl<
        TContractState, +HasComponent<TContractState>, impl Hooks: HT<TContractState, crate::t::Tag>,
    > of InnerTrait<TContractState> {
        fn go(ref self: ComponentState<TContractState>, x: u128) {
            let y = Hooks::am(ref self, x);
            self.w.write(y);
        }
    }
}

#[starknet::interface]
trait IK<T> {
    fn f(ref self: T, x: u128) -> felt252;
}

#[starknet::contract]
pub mod k {
    component!(path: crate::c, storage: cc, event: CE);

    impl Inner = crate::c::InnerImpl<ContractState>;
    impl Mine of crate::c::HT<ContractState, ContractState> {
        fn am(ref self: crate::c::ComponentState<ContractState>, x: u128) -> u128 { 7 }
    }

    #[storage]
    struct Storage {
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
            self.cc.go(x);
            0
        }
    }
}
