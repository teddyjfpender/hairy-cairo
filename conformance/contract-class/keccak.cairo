//! Uses a system call that the host of docs/spec/24-starknet-host.md does not model.

#[starknet::contract]
mod keccak {
    #[storage]
    struct Storage {}

    #[external(v0)]
    fn hash(self: @ContractState) -> u128 {
        let words: Array<u64> = array![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17];
        match starknet::syscalls::keccak_syscall(words.span()) {
            Result::Ok(h) => h.low,
            Result::Err(_) => 0,
        }
    }
}
