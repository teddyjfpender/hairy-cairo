//! The result of a bit operation as a number. The bound holds because of the rule for the segment, which
//! speaks about finished runs only. Typing has to hold before that, so the class is refused.

#[starknet::interface]
trait IMask<T> {
    fn mask(self: @T, a: u128, b: u128) -> (u128, u128);
}

#[starknet::contract]
mod wide_mask {
    #[storage]
    struct Storage {}

    #[abi(embed_v0)]
    impl Mask of super::IMask<ContractState> {
        fn mask(self: @ContractState, a: u128, b: u128) -> (u128, u128) {
            (a & b, a | b)
        }
    }
}
