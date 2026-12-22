//! Withdraws gas after a system call. Nothing bounds the counter that the host returns, so the class
//! theorem does not cover this contract and the check says so.

#[starknet::contract]
mod loop_after_call {
    use starknet::storage::StoragePointerWriteAccess;

    #[storage]
    struct Storage {
        last: felt252,
    }

    #[external(v0)]
    fn fill(ref self: ContractState, n: felt252) {
        let mut i = n;
        while i != 0 {
            self.last.write(i);
            i -= 1;
        }
    }
}
