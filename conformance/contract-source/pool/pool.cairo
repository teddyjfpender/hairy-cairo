//! A contract that is made of components of another package, for tools/check_contract_source.py.

#[starknet::contract]
mod pool {
    use core::num::traits::Zero;
    use parts::{GateComponent, PurseComponent};
    use starknet::storage::StoragePointerReadAccess;
    use starknet::{ClassHash, ContractAddress, SyscallResultTrait};

    component!(path: PurseComponent, storage: purse, event: PurseEvent);
    component!(path: GateComponent, storage: gate, event: GateEvent);

    #[abi(embed_v0)]
    impl Purse = PurseComponent::PurseMixinImpl<ContractState>;
    impl PurseInner = PurseComponent::InnerImpl<ContractState>;
    impl GateInner = GateComponent::InnerImpl<ContractState>;

    #[storage]
    struct Storage {
        #[substorage(v0)]
        purse: PurseComponent::Storage,
        #[substorage(v0)]
        gate: GateComponent::Storage,
    }

    #[event]
    #[derive(Drop, starknet::Event)]
    enum Event {
        #[flat]
        PurseEvent: PurseComponent::Event,
        GateEvent: GateComponent::Event,
    }

    impl Config of PurseComponent::Config {
        const UNIT: u8 = 6;
    }

    impl Hooks of PurseComponent::HooksTrait<ContractState> {
        fn before(ref self: PurseComponent::ComponentState<ContractState>, to: ContractAddress, amount: u256) {
            assert(!to.is_zero(), 'to nobody');
            assert(amount <= self.limit.read(), 'over the limit');
        }
    }

    #[constructor]
    fn constructor(ref self: ContractState, keeper: ContractAddress, limit: u256) {
        self.gate.open(keeper);
        self.purse.start(limit);
    }

    #[abi(per_item)]
    #[generate_trait]
    impl Own of OwnTrait {
        #[external(v0)]
        fn fill(ref self: ContractState, to: ContractAddress, amount: u256) {
            self.gate.check();
            self.purse.add(to, amount);
        }

        #[external(v0)]
        fn hand_over(ref self: ContractState, keeper: ContractAddress) {
            self.gate.check();
            self.gate.open(keeper);
        }

        #[external(v0)]
        fn swap(ref self: ContractState, class: ClassHash) {
            assert(class.is_non_zero(), 'no class');
            starknet::syscalls::replace_class_syscall(class).unwrap_syscall();
        }
    }
}
