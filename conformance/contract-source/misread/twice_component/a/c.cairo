use super::p;

#[starknet::interface]
pub trait IK<T> {
    fn f(ref self: T, x: u8) -> u8;
}

#[starknet::contract]
mod k {
    use super::p::store;

    component!(path: store, storage: s, event: E);
    impl Inner = store::Inner<ContractState>;

    #[event]
    #[derive(Drop, starknet::Event)]
    enum Event {
        E: store::Event,
    }

    #[storage]
    struct Storage {
        #[substorage(v0)]
        s: store::Storage,
    }

    #[abi(embed_v0)]
    impl K of super::IK<ContractState> {
        fn f(ref self: ContractState, x: u8) -> u8 {
            self.s.go(x);
            x
        }
    }
}
