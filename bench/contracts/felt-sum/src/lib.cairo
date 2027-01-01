#[starknet::contract]
mod Sum {
    #[storage]
    struct Storage {}
    #[external(v0)]
    fn sum(self: @ContractState, xs: Span<felt252>) -> felt252 {
        let mut total: felt252 = 0;
        for x in xs {
            total += *x;
        }
        total
    }
}
