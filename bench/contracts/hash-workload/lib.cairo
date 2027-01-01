mod address;
mod shake;
#[starknet::contract]
mod Hashes {
    use starknet::SyscallResultTrait;
    #[storage]
    struct Storage {}

    #[external(v0)]
    fn repeated(self: @ContractState, data: Span<u64>, count: u32) -> felt252 {
        let mut total: felt252 = 0;
        for _i in 0..count {
            let h = starknet::syscalls::keccak_syscall(data).unwrap_syscall();
            total += h.low.into();
        }
        total
    }

    #[external(v0)]
    fn domain(self: @ContractState) -> u256 {
        core::keccak::compute_keccak_byte_array(@"account-v1")
    }

    #[external(v0)]
    fn changing(self: @ContractState, mut data: Span<u64>) -> felt252 {
        let mut total: felt252 = 0;
        while data.len() >= 17 {
            let h = starknet::syscalls::keccak_syscall(data).unwrap_syscall();
            total += h.low.into();
            data = data.slice(17, data.len() - 17);
        }
        total
    }

    #[external(v0)]
    fn padded(self: @ContractState, data: Span<u8>) -> Array<u8> {
        super::shake::shake256(data, 32)
    }

    #[external(v0)]
    fn address_bytes(self: @ContractState, layer: u32, tree: u64) -> Array<u8> {
        let a = super::address::Adrs { layer, tree, kind: 2, word1: 3, word2: 4, word3: 5 };
        let mut out = array![];
        super::address::append_address(ref out, @a);
        out
    }

    #[external(v0)]
    fn combined(self: @ContractState, seed: Span<u8>, data: Span<u8>) -> Array<u8> {
        let a = super::address::Adrs { layer: 1, tree: 2, kind: 3, word1: 4, word2: 5, word3: 6 };
        super::address::thash(seed, @a, data)
    }
}
