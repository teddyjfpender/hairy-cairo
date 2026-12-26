// A local vault pays through a bound asset. A failed transfer is caught.
// A separate check lets us exercise a parent panic after successful payment.
#[starknet::interface]
trait IVault<T> {
    fn pay(ref self: T, asset: starknet::ContractAddress, amount: u128, accept: bool) -> bool;
    fn attempts(self: @T) -> u128;
}

#[starknet::contract]
mod Vault {
    use starknet::storage::{StoragePointerReadAccess, StoragePointerWriteAccess};
    use starknet::syscalls::call_contract_syscall;

    #[storage]
    struct Storage {
        attempts: u128,
    }

    #[abi(embed_v0)]
    impl VaultImpl of super::IVault<ContractState> {
        fn pay(ref self: ContractState, asset: starknet::ContractAddress, amount: u128, accept: bool) -> bool {
            self.attempts.write(self.attempts.read() + 1);
            let args = array![amount.into()];
            match call_contract_syscall(asset, selector!("transfer_from"), args.span()) {
                Result::Err(_) => false,
                Result::Ok(_) => {
                    assert(accept, 'vault rejected');
                    true
                },
            }
        }

        fn attempts(self: @ContractState) -> u128 {
            self.attempts.read()
        }
    }
}
