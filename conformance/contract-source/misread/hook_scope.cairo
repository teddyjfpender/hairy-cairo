//! `InnerImpl` has no parameter for the hooks. Cairo looks for them where it calls `Other`, and finds the impl that the
//! component imports and not the one of the contract.
mod h {
    pub impl Empty<S, +crate::c::Mark<S>> of crate::c::HT<S> {
        fn am(ref self: crate::c::ComponentState<S>, x: u128) -> u128 { x }
    }
}

#[starknet::component]
mod c {
    use crate::h::Empty;
    use starknet::storage::StoragePointerWriteAccess;

    #[storage]
    pub struct Storage {
        pub w: u128,
    }

    #[event]
    #[derive(Drop, starknet::Event)]
    pub enum Event {}

    pub trait Mark<S> {}

    pub trait HT<S> {
        fn am(ref self: ComponentState<S>, x: u128) -> u128;
    }

    #[generate_trait]
    pub impl InnerImpl<
        TContractState, +HasComponent<TContractState>, +Mark<TContractState>,
    > of InnerTrait<TContractState> {
        fn go(ref self: ComponentState<TContractState>, x: u128) {
            Other::work(ref self, x);
        }
    }

    #[generate_trait]
    pub impl Other<
        TContractState, +HasComponent<TContractState>, impl Hooks: HT<TContractState>,
    > of OtherTrait<TContractState> {
        fn work(ref self: ComponentState<TContractState>, x: u128) {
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
mod k {
    component!(path: crate::c, storage: cc, event: CE);

    impl Inner = crate::c::InnerImpl<ContractState>;
    impl Marked of crate::c::Mark<ContractState> {}
    impl Mine of crate::c::HT<ContractState> {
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
