// A single owner, designated spender and recipient. The event and two
// tentative writes precede the allowance check to exercise rollback.
#[starknet::interface]
trait IPayment<T> {
    fn transfer_from(ref self: T, amount: u128);
    fn balances(self: @T) -> (u128, u128, u128);
}

#[starknet::contract]
mod Payment {
    use starknet::storage::{StoragePointerReadAccess, StoragePointerWriteAccess};
    use starknet::{ContractAddress, get_caller_address};

    #[storage]
    struct Storage {
        payer: u128,
        recipient: u128,
        remaining: u128,
        spender: ContractAddress,
    }

    #[event]
    #[derive(Drop, starknet::Event)]
    enum Event {
        PaymentSent: PaymentSent,
    }

    #[derive(Drop, starknet::Event)]
    struct PaymentSent {
        amount: u128,
    }

    #[constructor]
    fn constructor(ref self: ContractState, spender: ContractAddress, balance: u128, grant: u128) {
        self.spender.write(spender);
        self.payer.write(balance);
        self.remaining.write(grant);
    }

    #[abi(embed_v0)]
    impl Rules of super::IPayment<ContractState> {
        fn transfer_from(ref self: ContractState, amount: u128) {
            assert(get_caller_address() == self.spender.read(), 'wrong spender');
            let allowed = self.remaining.read();
            self.payer.write(self.payer.read() - amount);
            self.recipient.write(self.recipient.read() + amount);
            self.emit(PaymentSent { amount });
            assert(amount <= allowed, 'allowance');
            let debit = if amount <= allowed { amount } else { allowed };
            self.remaining.write(allowed - debit);
        }

        fn balances(self: @ContractState) -> (u128, u128, u128) {
            (self.payer.read(), self.recipient.read(), self.remaining.read())
        }
    }
}
