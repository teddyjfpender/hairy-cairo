#[starknet::interface]
trait IVault<T> {
    fn share(self: @T, amount: u256) -> u256;
    fn deposit(ref self: T, amount: u256);
}

#[starknet::contract]
mod Vault {
    use starknet::storage::{
        Map, StorageMapReadAccess, StorageMapWriteAccess, StoragePointerReadAccess, StoragePointerWriteAccess,
    };
    use starknet::{ContractAddress, get_caller_address};

    #[storage]
    struct Storage {
        balances: Map<ContractAddress, u256>,
        total: u256,
    }

    #[abi(embed_v0)]
    impl Vault of super::IVault<ContractState> {
        /// The fee is 25 of 10000 parts.
        fn share(self: @ContractState, amount: u256) -> u256 {
            amount - amount * 25 / 10000
        }

        fn deposit(ref self: ContractState, amount: u256) {
            let caller = get_caller_address();
            self.balances.write(caller, self.balances.read(caller) + amount);
            self.total.write(self.total.read() + amount);
        }
    }
}
