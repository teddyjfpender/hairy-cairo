#[starknet::interface]
pub trait IK<T> {
    fn f(ref self: T, x: u8) -> u8;
}

#[starknet::contract]
mod k {

    #[storage]
    struct Storage {}

    #[abi(embed_v0)]
    impl K of super::IK<ContractState> {
        fn f(ref self: ContractState, x: u8) -> u8 {
            1
        }
    }
}
