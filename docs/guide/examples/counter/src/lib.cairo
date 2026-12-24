#[starknet::interface]
trait ICounter<T> {
    fn get(self: @T) -> u128;
    fn increase(ref self: T, amount: u128);
}

#[starknet::contract]
mod Counter {
    use starknet::storage::{StoragePointerReadAccess, StoragePointerWriteAccess};

    #[storage]
    struct Storage {
        value: u128,
    }

    #[abi(embed_v0)]
    impl Counter of super::ICounter<ContractState> {
        fn get(self: @ContractState) -> u128 {
            self.value.read()
        }

        fn increase(ref self: ContractState, amount: u128) {
            assert(amount != 0, 'amount is zero');
            self.value.write(self.value.read() + amount);
        }
    }
}
